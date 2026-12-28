module
public import LatticeInitialSegments.RoomDispatch

/-! What a grant supplies. Every eligible choice has actual published
images throughout the chain, coverage at each growing frame and the
promise needed for the next call. No totality of a parent is assumed. -/
@[expose] public section
namespace LIS.Full.Splitting.Cover
open Guess Dialogue Machine
set_option synthInstance.maxSize 4096

variable {p : Policy} {hp : Computable₂ p} {t u : ℕ} {f : Chain} {o : Node}
  {i : ℕ} {r : Route} {src : Query.Source} {k : Stage o} {x a : Word}

def observations (hp : Computable₂ p) (r : Route) (src : Query.Source) :=
  evidence src ((publication hp).parent r).rows

/-- The writer belongs to this node at entry. The publication test
gives safety on every history. Coverage concerns the current word, whereas
no conflict is required on the entire cone above the writer's root. -/
structure Local (hp : Computable₂ p) (t : ℕ) (i : ℕ) (r : Route) (src : Query.Source)
    (k : Stage o) (x : Word) : Prop where
  base : (Switch.space o).Legal src.2
  legal : (Switch.space o).Legal x
  checked : Checked p
  node : owner p t i = o
  len : x.length < ((publication hp).rows i t).length
  covered : Covered (table o) (observations hp r src) k ((publication hp).rows i t) x
  promise : Respects (table o) (read ((publication hp).rows i t) []) k (observations hp r src)

theorem Local.issued (h : Local hp t i r src k x) : i < (run p t).1.1.length := by
  by_contra bad
  have nil : (publication hp).rows i t = [] :=
    (reachable p t).safe.unused _ (le_of_not_gt bad)
  exact Nat.not_lt_zero _ (nil ▸ h.len : x.length < ([] : List Rows).length)

theorem Local.all (h : Local hp t i r src k x) :
    ∀ s, Good (table o) ((publication hp).rows i s) :=
  h.checked.all hp h.issued h.node

theorem Local.current (h : Local hp t i r src k x) :
    Respects (table o) (read ((publication hp).rows i t) x) k (observations hp r src) := by
  have pre := ((h.all t).order (Nat.zero_lt_of_lt h.len) h.len
    ((Switch.space o).zero_mem 0) h.legal).mpr List.nil_prefix
  exact fun _ _ ha hb pa pb => h.promise ha hb (pre.trans pa) (pre.trans pb)

theorem Local.later (h : Local hp t i r src k x) (le : t ≤ u) : Local hp u i r src k x := by
  have pre := (publication hp).rows_prefix i le
  refine ⟨h.base,h.legal,h.checked,(owner_stable h.issued le).trans h.node,
    lt_of_lt_of_le h.len pre.length_le,?_,?_⟩
  · intro j hj
    obtain ⟨s,H,sx,sj,jH,rec⟩ := h.covered j hj
    exact ⟨s,H,sx,sj,jH,rec.extend pre⟩
  · rw [← read_prefix pre [] (Nat.zero_lt_of_lt h.len)]
    exact h.promise

inductive Ready (hp : Computable₂ p) (t : ℕ) : Chain → Node → Word → Prop where
  | root {x : Word} (legal : (Switch.space []).Legal x) : Ready hp t [] [] x
  | switch {z : Switch.Edge} {a x : Word} {f : Chain}
      (base : (Switch.space z.1).Legal a) (legal : (Switch.space (child z)).Legal x)
      (older : Ready hp t f z.1 (Switch.image (z,a) x)) :
      Ready hp t (edge z a :: f) (child z) x
  | cone {o : Node} {a x : Word} {f : Chain}
      (base : (Switch.space o).Legal a) (legal : (Switch.space o).Legal x)
      (older : Ready hp t f o (a ++ x)) : Ready hp t (restrict o a :: f) o x
  | grow {o : Node} {k : Stage o} {i : ℕ} {r : Route} {src : Query.Source} {x : Word} {f : Chain}
      (here : Local hp t i r src k x)
      (older : Ready hp t f o (src.2 ++ read ((publication hp).rows i t) x)) :
      Ready hp t (writer o i r src (num k) :: f) o x

theorem Ready.legal (h : Ready hp t f o x) : (Switch.space o).Legal x := by
  cases h with
  | root h | switch _ h | cone _ h => exact h
  | grow h => exact h.legal

theorem Ready.later (h : Ready hp t f o x) (le : t ≤ u) : Ready hp u f o x := by
  induction h with
  | root h => exact .root h
  | switch b h _ ih => exact .switch b h ih
  | cone b h _ ih => exact .cone b h ih
  | grow h _ ih =>
    refine .grow (h.later le) ?_
    rwa [← read_prefix ((publication hp).rows_prefix _ le) _ h.len]

def Grant (hp : Computable₂ p) (t : ℕ) (f : Chain) (o : Node) (x : Word) (n : ℕ) :=
  Room (table o) x n (Ready hp t f o)

variable {n : ℕ}

theorem Grant.later (g : Grant hp t f o x n) (le : t ≤ u) : Grant hp u f o x n :=
  fun _ hy xy b => (g hy xy b).later le

theorem Grant.switch {z : Switch.Edge} (ha : (Switch.space z.1).Legal a)
    (hx : (Switch.space (child z)).Legal x)
    (g : Grant hp t f z.1 (Switch.image (z,a) x) (Switch.demand (z,a) n)) :
    Grant hp t (edge z a :: f) (child z) x n :=
  fun _ hy xy b => .switch ha hy (Switch.room ha hx g hy xy b)

theorem Grant.prepend (ha : (Switch.space o).Legal a)
    (g : Grant hp t f o (a ++ x) (a.length + n)) :
    Room (table o) x n (fun w => Ready hp t f o (a ++ w)) := by
  intro y hy xy b
  apply g ((Full.cone (table o) a ha).legal hy) ((List.prefix_append_right_inj a).mpr xy)
  rw [cone_node,List.length_append]
  exact Nat.add_le_add_left b _

theorem Grant.cone (ha : (Switch.space o).Legal a)
    (g : Grant hp t f o (a ++ x) (a.length + n)) :
    Grant hp t (restrict o a :: f) o x n :=
  fun _ hy xy b => .cone ha hy (g.prepend ha hy xy b)

/-- The caller can choose a word only now, after the full older grant.
The old coverage below x and the record at the new height fit together. -/
theorem Local.grant (h : Local hp t i r src k x) {rows : List Rows}
    (ok : Batch (table o) ((publication hp).rows i t) x
      (max ((publication hp).rows i t).length n) k (observations hp r src) rows)
    (le : t ≤ u) (written : (publication hp).rows i u = rows)
    (g : Grant hp u f o (src.2 ++ read ((publication hp).rows i t) x)
      (src.2.length + demand rows (max ((publication hp).rows i t).length n))) :
    Grant hp u (writer o i r src (num k) :: f) o x n := by
  intro w hw xw b
  obtain ⟨len,cov,legal,pre,bound⟩ := ok.grant h.len h.legal h.covered hw xw
    (b.trans (le_max_right _ _))
  have localW : Local hp u i r src k w := by
    refine ⟨h.base,hw,h.checked,(h.later le).node,?_,?_,?_⟩
    · rwa [written]
    · rwa [written]
    · exact (h.later le).promise
  refine .grow localW ?_
  rw [written]
  exact g.prepend h.base legal pre bound

end LIS.Full.Splitting.Cover
