module
public import LatticeInitialSegments.Suspension
public import LatticeInitialSegments.LocalComputation
public import LatticeInitialSegments.Transfer

/-! Recover an ordinary recursive tree from the log of a surviving layer.
The search is over real stages. All published rows, including those from
discarded histories, participate in the same map. -/
@[expose] public section
namespace LIS.Full

variable {L M : Type} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]

/-- Index the level by length, then look up the input word in that level. -/
def read (l : List Rows) (x : Word) := lookup x (l.getD x.length [])

theorem read_pr : Primrec₂ read :=
  lookup_pr.comp .snd ((Primrec.list_getD []).comp .fst (.comp .list_length .snd))

theorem read_prefix {l l' : List Rows} (p : l <+: l') (x : Word) (b : x.length < l.length) :
    read l x = read l' x := by
  have c := lt_of_lt_of_le b p.length_le
  simp only [read,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem b,
    List.getElem?_eq_getElem c,Option.getD_some,p.getElem b]

/-- The usual tree laws, restricted to the currently published levels. -/
structure GoodRows (S : Space L) (D : Space M) (φ : Map M L) (l : List Rows) : Prop where
  legal : ∀ ⦃n x⦄, n < l.length → x ∈ S.level n → D.Legal (read l x)
  order : ∀ ⦃m n x y⦄, m < l.length → n < l.length → x ∈ S.level m → y ∈ S.level n →
    (read l x <+: read l y ↔ x <+: y)
  lengths : ∀ ⦃n x y⦄, n < l.length → x ∈ S.level n → y ∈ S.level n →
    (read l x).length = (read l y).length
  transfer : ∀ k ⦃n x y⦄, n < l.length → x ∈ S.level n → y ∈ S.level n →
    (D.tab.project k (read l x) = D.tab.project k (read l y) ↔
      S.tab.project (φ.toFun k) x = S.tab.project (φ.toFun k) y)

/-- The monitor may read a single identifier or an entire composite.
Only the finite rows supplied at each stage have to be computable. -/
structure RowLog where
  rows : ℕ → List Rows
  inc : ∀ ⦃s t⦄, s ≤ t → rows s <+: rows t
  effective : Computable rows

structure Publication where
  state : ℕ → State Rows
  start : state 0 = State.start
  step : ∀ t, Step (state t) (state (t+1))
  effective : Computable₂ (fun t i => (state t).log i)

namespace Publication
variable (p : Publication)

def rows (i t : ℕ) := (p.state t).log i

theorem steps {s t : ℕ} (le : s ≤ t) :
    Relation.ReflTransGen Step (p.state s) (p.state t) := by
  induction t,le using Nat.le_induction with
  | base => exact .refl
  | succ t _ ih => exact ih.tail (p.step t)

theorem rows_prefix (i : ℕ) {s t : ℕ} (le : s ≤ t) : p.rows i s <+: p.rows i t := by
  have r : (p.state s).Reachable := by
    unfold State.Reachable
    rw [← p.start]
    exact p.steps (Nat.zero_le _)
  exact r.prefix (p.steps le) i

def stream (i : ℕ) : RowLog where
  rows := p.rows i
  inc := fun _ _ le => p.rows_prefix i le
  effective := p.effective.comp .id (.const i)

end Publication

namespace RowLog
variable (p : RowLog)

def Unbounded := ∀ n, ∃ t, n < (p.rows t).length

/-- Any stage containing the requested row gives the same answer. -/
def Reads {S : Space L} {D : Space M} {φ : Map M L} (F : Tree S D φ) :=
  ∀ (t : ℕ) (x : Word), x.length < (p.rows t).length → F.node x = read (p.rows t) x

variable {p} {S : Space L} {D : Space M} {φ : Map M L}

theorem tree (u : p.Unbounded) (good : ∀ t, GoodRows S D φ (p.rows t)) :
    ∃ F : Tree S D φ, p.Reads F := by
  have c := p.effective
  obtain ⟨stage,cs,found⟩ := Checks.search (ix := @id ℕ)
    (R := fun _ n t => n < (p.rows t).length)
    (Checks.lt Uniform.input.left (.fixed (Computable.list_length.comp (c.comp .snd))))
    (fun _ => u)
  let f := fun x : Word => read (p.rows (stage 0 x.length)) x
  have cf : Computable f :=
    read_pr.to_comp.comp (c.comp ((cs.compute 0).comp Computable.list_length)) .id
  have eq (t : ℕ) (x : Word) (h : x.length < (p.rows t).length) :
      f x = read (p.rows t) x := by
    rcases le_total (stage 0 x.length) t with le|le
    · exact read_prefix (p.inc le) x (found 0 _)
    · exact (read_prefix (p.inc le) x h).symm
  have val (t : ℕ) {n x} (h : n < (p.rows t).length) (hx : x ∈ S.level n) :
      f x = read (p.rows t) x := eq t x (by rwa [S.length_of_mem hx])
  refine ⟨⟨f,cf,?_,?_,?_,?_⟩,eq⟩
  · intro n x hx
    obtain ⟨t,h⟩ := u n
    rw [val t h hx]
    exact (good t).legal h hx
  · intro m n x y hx hy
    obtain ⟨t,h⟩ := u (max m n)
    obtain ⟨a,b⟩ := max_lt_iff.mp h
    rw [val t a hx,val t b hy]
    exact (good t).order a b hx hy
  · intro n x y hx hy
    obtain ⟨t,h⟩ := u n
    rw [val t h hx,val t h hy]
    exact (good t).lengths h hx hy
  · intro k n x y hx hy
    obtain ⟨t,h⟩ := u n
    rw [val t h hx,val t h hy]
    exact (good t).transfer k h hx hy

end RowLog

namespace Publication
variable (p : Publication)

def Unbounded (i : ℕ) := ∀ n, ∃ t, n < (p.rows i t).length

def Reads {S : Space L} {D : Space M} {φ : Map M L} (i : ℕ) (F : Tree S D φ) :=
  ∀ (t : ℕ) (x : Word), x.length < (p.rows i t).length → F.node x = read (p.rows i t) x

variable {p} {i : ℕ} {S : Space L} {D : Space M} {φ : Map M L}

theorem tree (u : p.Unbounded i) (good : ∀ t, GoodRows S D φ (p.rows i t)) :
    ∃ F : Tree S D φ, p.Reads i F :=
  RowLog.tree (p := p.stream i) u good

open scoped Computability
variable {A : Space L} {P : Tree A D φ} {k : L} {Ψ : Functional} {Z : RealSeq}

/-- A record may have been checked at any real stage, possibly in a later
discarded history. Only its finite table and its physical conflicts matter. -/
def Records (p : Publication) (i : ℕ) (S : Space L) (P : Tree A D φ)
    (Ψ : Functional) (k : L) (Z : RealSeq) :=
  ∀ j, ∃ t s H, s <+: initial Z j ∧ j < H ∧ H < (p.rows i t).length ∧
    ∀ ⦃x y⦄, x ∈ S.level H → y ∈ S.level H → s <+: x → s <+: y →
      S.tab.project k x ≠ S.tab.project k y →
      P.Conflict Ψ (read (p.rows i t) x) (read (p.rows i t) y)

theorem Records.unbounded (a : p.Records i S P Ψ k Z) : p.Unbounded i := by
  intro n
  obtain ⟨t,_,_,_,l,b,_⟩ := a n
  exact ⟨t,lt_trans l b⟩

theorem Records.covered (a : p.Records i S P Ψ k Z)
    {F : Tree S A (Map.ident L)} (r : p.Reads i F) :
    (P.comp F).OftenCovered Ψ k Z := by
  intro n
  refine ⟨n+1,Nat.lt_succ_self _,?_⟩
  intro j hj
  rw [initial_length] at hj
  obtain ⟨t,s,H,e,b,l,c⟩ := a j
  have len : s.length ≤ j := by simpa using e.length_le
  refine ⟨s,H,e.trans (initial_prefix Z hj.le),len,b,lt_of_le_of_lt len b,?_⟩
  intro x y hx hy sx sy ne
  change P.Conflict Ψ (F.node x) (F.node y)
  rw [r t x (by rwa [S.length_of_mem hx]),r t y (by rwa [S.length_of_mem hy])]
  exact c hx hy sx sy ne

/-- Recover the surviving layer from real-stage publications and identify
the degree of any total output with a projection in the parent product.
No oracle for the permanent history, or totality on other paths, is used. -/
theorem capture (good : ∀ t, GoodRows S A (Map.ident L) (p.rows i t))
    (a : p.Records i S P Ψ k Z) (hz : S.Path Z)
    {t₀ : ℕ} (root : 0 < (p.rows i t₀).length)
    (ns : ∀ ⦃n : ℕ⦄ ⦃x y : Word⦄, x ∈ A.level n → y ∈ A.level n →
      read (p.rows i t₀) [] <+: x → read (p.rows i t₀) [] <+: y →
      A.tab.project k x = A.tab.project k y → ¬ P.Conflict Ψ x y) :
    ∃ F : Tree S A (Map.ident L), p.Reads i F ∧
      ∀ Y, Ψ.Computes (P.image (F.image Z)) Y →
        oracle Y ≡ᵀ oracle (A.tab.proj k (F.image Z)) := by
  obtain ⟨F,r⟩ := tree a.unbounded good
  refine ⟨F,r,fun Y hy => ?_⟩
  rw [← r t₀ [] root] at ns
  rw [← P.comp_image F hz] at hy
  have dec := Tree.local_computation (Tree.noConflict_comp P F ns) (a.covered r) hz hy
  exact TuringEquivalent.trans _ _ _ dec (F.projection_equiv k hz).symm

end Publication
end LIS.Full
