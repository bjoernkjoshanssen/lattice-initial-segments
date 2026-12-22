module
public import LatticeInitialSegments.ProgramSearch

/-! A certificate for (S) consists of a schedule, a factor tree, and
either a divergence coordinate or a splitting label. All tests refer to
finite words. No quantifier over paths occurs in the certificate. -/
@[expose] public section
namespace LIS.Guess.Split
open Encodable
open scoped Classical

abbrev Task := AvoidanceSearch.Task
abbrev Input := Node × AvoidanceSearch.Description
def input (i : Task) : Input := (i.E.o,i.ix)

abbrev Answer := Bool × ℕ × Word
abbrev Challenge := ℕ × Word × Word × Word
abbrev Job := TotalProgram.Job Task Answer
abbrev desc := TotalProgram.desc (A := Answer) input

noncomputable def safe (o : Node) (x : Word) : Word := if Small o x then x else []

theorem safe_small (o : Node) (x : Word) : Small o (safe o x) := by
  unfold safe
  split
  · assumption
  · simp [Small]

noncomputable def label (o : Node) (x : Word) : Stage o := Stage.ofWord o _ (safe_small o x)

theorem label_rep {o : Node} (a : Stage o) : label o a.rep = a := by
  have e : safe o a.rep = a.rep := ite_eq_left a.small
  exact Subtype.ext ((congrArg (sig o) e).trans a.property.choose_spec.2)

noncomputable def πw (o : Node) (k x : Word) := (table o).unionTable.project (label o k) x

def conflict (Ψ : Functional) (u v : Word) :=
  ∃ y, Ψ.eval (y,u) ≠ none ∧ Ψ.eval (y,v) ≠ none ∧ Ψ.eval (y,u) ≠ Ψ.eval (y,v)

def laws (i : Task) (S : Space (Stage i.E.o)) (q : Word → Word) (a : Answer)
    (n : ℕ) (x y j : Word) :=
  let o := i.E.o
  let Ψ := i.Ψ
  let u := i.E.tree.node (q x)
  let v := i.E.tree.node (q y)
  S.Legal x →
    i.E.src.Legal (q x) ∧
    (a.1 = false → Ψ.eval (a.2.1,u) = none) ∧
    (a.1 = true → n < x.length → Ψ.eval (n,u) ≠ none) ∧
    (S.Legal y →
      ((q x <+: q y) ↔ x <+: y) ∧
      (x.length = y.length →
        (q x).length = (q y).length ∧
        (πw o j (q x) = πw o j (q y) ↔ πw o j x = πw o j y) ∧
        (a.1 = true → (πw o a.2.2 x = πw o a.2.2 y ↔ ¬ conflict Ψ u v))))

def stage (u : TotalProgram) (n : ℕ) := (u.run n).unpair.1
def node (u : TotalProgram) (x : Word) : Word := unpack (u.run (encode x)).unpair.2

theorem stage_comp (u : TotalProgram) : Computable (stage u) :=
  Code.size_pr.to_comp.comp ((Uniform.fromIndex (ix := TotalProgram.code)
    Computable.id TotalProgram.correct).compute u)

theorem node_comp (u : TotalProgram) : Computable (node u) :=
  unpack_pr.to_comp.comp (Code.bits_pr.to_comp.comp (((Uniform.fromIndex
    (ix := TotalProgram.code) Computable.id TotalProgram.correct).compute u).comp Computable.encode))

noncomputable def src (i : Job) :=
  (table i.1.E.o).space (stage i.2.1) (stage_comp i.2.1)

def test (i : Job) (z : Challenge × ℕ) :=
  let n := z.1.1
  stage i.2.1 n ≤ stage i.2.1 (n+1) ∧ n ≤ stage i.2.1 z.2 ∧
    laws i.1 (src i) (node i.2.1) i.2.2 n z.1.2.1 z.1.2.2.1 z.1.2.2.2

def Ready (i : Job) := ∀ b, ∃ m, test i (b,m)

theorem ready_iff (i : Job) : Ready i ↔
    Monotone (stage i.2.1) ∧ (∀ n, ∃ m, n ≤ stage i.2.1 m) ∧
    ∀ n x y j, laws i.1 (src i) (node i.2.1) i.2.2 n x y j := by
  constructor
  · intro h
    exact ⟨monotone_nat_of_le_succ fun n => (h (n,[],[],[])).choose_spec.1,
      fun n => ⟨_,(h (n,[],[],[])).choose_spec.2.1⟩,
      fun n x y j => (h (n,x,y,j)).choose_spec.2.2⟩
  · rintro ⟨h,c,g⟩ ⟨n,x,y,j⟩
    obtain ⟨m,l⟩ := c n
    exact ⟨m,h (Nat.le_succ _),l,g n x y j⟩

end LIS.Guess.Split
