module
public import LatticeInitialSegments.Restart
public import LatticeInitialSegments.Numbering

/-! The positive answers can be checked on a single finite snapshot.
There is no need to compute a total parent or to query any future stage.
The tests are uniform in the number of the functional. -/
@[expose] public section
namespace LIS.Full.Query
open FiniteUse
variable {L : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  {d : ℕ} (P : Code.Presentation L d)

/-- Suffix, numerical answer, and the published prefix on which it was seen. -/
abbrev Answer := Word × ℕ × Word
/-- The accumulated base of fixed copies is used only when evaluating the
parent. The delay is measured from the local stem, even after restarts. -/
abbrev Source := ℕ × Word
abbrev Convergence := Source × Cut × ℕ
abbrev Splitting (L : Type) := Source × Word × L
abbrev Pair := ℕ × Answer × Answer

def atPrefix (l : List Rows) (e : Source) (s : Word) (z : ℕ) (a : Answer) :=
  a.2.2 <+: e.2 ++ (s ++ a.1) ∧ a.2.2.length < l.length ∧
    (numbered e.1).eval (z,read l a.2.2) = some a.2.1

def convergence (q : Convergence) (l : List Rows) (a : Answer) :=
  Tail P q.2.1.1.length q.2.1.2 a.1 ∧ atPrefix l q.1 q.2.1.1 q.2.2 a

def splitting (q : Splitting L) (l : List Rows) (a : Pair) :=
  Tail P q.2.1.length 2 a.2.1.1 ∧ Tail P q.2.1.length 2 a.2.2.1 ∧
    P.unionTable.project q.2.2 a.2.1.1 = P.unionTable.project q.2.2 a.2.2.1 ∧
    a.2.1.2.1 ≠ a.2.2.2.1 ∧ atPrefix l q.1 q.2.1 a.1 a.2.1 ∧
    atPrefix l q.1 q.2.1 a.1 a.2.2

variable {P} {l r : List Rows} {e : Source} {z : ℕ} {s : Word} {a : Answer} {log : ℕ → List Rows}

theorem atPrefix.extend (h : atPrefix l e s z a) (p : l <+: r) : atPrefix r e s z a := by
  refine ⟨h.1,h.2.1.trans_le p.length_le,?_⟩
  rw [← read_prefix p _ h.2.1]
  exact h.2.2

theorem atPrefix.seen (h : atPrefix l e s z a) {t : ℕ} (p : l <+: log t) :
    ((observed log (numbered e.1)).above e.2).holds (s ++ a.1) z a.2.1 :=
  ⟨(t,a.2.2),h.extend p⟩

def Found {Q W : Type} (test : Q → List Rows → W → Prop) (log : ℕ → List Rows) (q : Q) :=
  ∃ t l w, l <+: log t ∧ test q l w

theorem convergence_iff (q : Convergence) :
    Found (convergence P) log q ↔ ∃ u v, Tail P q.2.1.1.length q.2.1.2 u ∧
      ((observed log (numbered q.1.1)).above q.1.2).holds (q.2.1.1 ++ u) q.2.2 v := by
  constructor
  · rintro ⟨t,l,a,p,h,f⟩
    exact ⟨_,_,h,f.seen p⟩
  · rintro ⟨u,v,h,⟨t,x⟩,f⟩
    exact ⟨t,log t,(u,v,x),List.prefix_refl _,h,f⟩

/-- The two witnesses may have been published at different stages. -/
theorem splitting_iff (inc : ∀ ⦃s t⦄, s ≤ t → log s <+: log t) (q : Splitting L) :
    Found (splitting P) log q ↔ ¬ Silent P ((observed log (numbered q.1.1)).above q.1.2) q.2.1 2 q.2.2 := by
  constructor
  · rintro ⟨t,l,a,p,u,v,eq,ne,f,g⟩ no
    exact no u v eq ⟨_,_,_,f.seen p,g.seen p,ne⟩
  · intro yes
    unfold Silent at yes
    push Not at yes
    obtain ⟨u,v,hu,hv,eq,z,i,j,⟨⟨t,x⟩,f⟩,⟨⟨t',y⟩,g⟩,ne⟩ := yes
    have ax : atPrefix (log t) q.1 q.2.1 z (u,i,x) := f
    have ay : atPrefix (log t') q.1 q.2.1 z (v,j,y) := g
    exact ⟨max t t',_,(z,(u,i,x),v,j,y),List.prefix_refl _,hu,hv,eq,ne,
      ax.extend (inc (le_max_left _ _)),ay.extend (inc (le_max_right _ _))⟩

variable (P)

theorem tail_check : Checks (@id ℕ) (fun _ (x : Cut × Word) =>
    Tail P x.1.1.length x.1.2 x.2) := by
  have h : Checks (@id ℕ) (fun _ (x : Cut × Word) =>
      (P.tailSpace Schedule.standard x.1).Legal x.2) :=
    Checks.mem.comp (.fixed (((tailLevels P Schedule.standard).comp (Computable.fst.pair
      (Computable.list_length.comp .snd))).pair .snd))
  simp only [Space.legal_iff] at h
  exact h

theorem prefix_check : Checks (@id ℕ) (fun _ (x : List Rows × Source × Word × ℕ × Answer) =>
    atPrefix x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  have x : Uniform (@id ℕ) (fun _ => @id (List Rows × Source × Word × ℕ × Answer)) := .input
  have a := x.right.right.right.right
  have u := a.right.right
  have len := Uniform.apply₁ Computable.list_length u
  have v := Uniform.apply₂ Computable.list_append x.right.left.right
    (Uniform.apply₂ Computable.list_append x.right.right.left a.left)
  have pre := Checks.eq u (Uniform.apply₂ Primrec.list_take.to_comp len v)
  have b := Checks.lt len (Uniform.apply₁ Computable.list_length x.left)
  have w := Uniform.apply₂ read_pr.to_comp x.left u
  have value := Uniform.apply₁ numbered_pr.to_comp
    (x.right.left.left.pair (x.right.right.right.left.pair w))
  have eq := Checks.eq value (Uniform.apply₁ Primrec.option_some.to_comp a.right.left)
  simp only [atPrefix,List.prefix_iff_eq_take]
  exact pre.conj (b.conj eq)

theorem convergence_check : Checks (@id ℕ) (fun _ (x : Convergence × List Rows × Answer) =>
    convergence P x.1 x.2.1 x.2.2) := by
  have x : Uniform (@id ℕ) (fun _ => @id (Convergence × List Rows × Answer)) := .input
  have q := x.left
  have a := x.right.right
  exact ((tail_check P).comp (q.right.left.pair a.left)).conj
    (prefix_check.comp (x.right.left.pair (q.left.pair
      (q.right.left.left.pair (q.right.right.pair a)))))

theorem splitting_check [Primcodable L] :
    Checks (@id ℕ) (fun _ (x : Splitting L × List Rows × Pair) =>
      splitting P x.1 x.2.1 x.2.2) := by
  have x : Uniform (@id ℕ) (fun _ => @id (Splitting L × List Rows × Pair)) := .input
  have q := x.left
  have r := q.right.left.pair (Uniform.constant 2)
  have s := x.right.right.right.left
  have t := x.right.right.right.right
  have z := x.right.right.left
  have proj := Uniform.fixed (ix := @id ℕ) (allProjects P)
  have same := Checks.eq (proj.comp (q.right.right.pair s.left))
    (proj.comp (q.right.right.pair t.left))
  have diff := (Checks.eq s.right.left t.right.left).neg
  have f := prefix_check.comp (x.right.left.pair
    (q.left.pair (q.right.left.pair (z.pair s))))
  have g := prefix_check.comp (x.right.left.pair
    (q.left.pair (q.right.left.pair (z.pair t))))
  exact ((tail_check P).comp (r.pair s.left)).conj (((tail_check P).comp (r.pair t.left)).conj
    (same.conj (diff.conj (f.conj g))))

end LIS.Full.Query
