module
public import LatticeInitialSegments.LabelCompiler

/-! Recover the factor tree from the two composites. The preimage search
only needs the level and node programs of the two conditions. -/
@[expose] public section
namespace LIS.Guess.Factor

abbrev Input := (Program × Program) × Program × Program

structure Task where
  A : Condition
  E : Condition
  refines : A.Refines E
  ix : Input
  oldLevels : Index ix.1.1 A.src.level
  oldNodes : Index ix.1.2 A.tree.node
  levels : Index ix.2.1 E.src.level
  nodes : Index ix.2.2 E.tree.node

def Match (i : Task) (x y : Word) :=
  i.E.src.Legal x → i.A.src.Legal y ∧ i.E.tree.node x = i.A.tree.node y

theorem checkMatch : Checks Task.ix (fun i (z : Word × Word) => Match i z.1 z.2) := by
  have a : Uniform Task.ix (fun i => i.A.src.level) := .fromIndex (.comp .fst .fst) Task.oldLevels
  have b : Uniform Task.ix (fun i => i.A.tree.node) := .fromIndex (.comp .snd .fst) Task.oldNodes
  have c : Uniform Task.ix (fun i => i.E.src.level) := .fromIndex (.comp .fst .snd) Task.levels
  have d : Uniform Task.ix (fun i => i.E.tree.node) := .fromIndex (.comp .snd .snd) Task.nodes
  have x : Uniform Task.ix (fun _ => @Prod.fst Word Word) := .fixed .fst
  have y : Uniform Task.ix (fun _ => @Prod.snd Word Word) := .fixed .snd
  exact (Checks.member x (c.comp (Uniform.apply₁ Computable.list_length x))).imp
    ((Checks.member y (a.comp (Uniform.apply₁ Computable.list_length y))).conj
      (Checks.eq (d.comp x) (b.comp y)))

theorem compile :
    ∃ f : Input → Program, Primrec f ∧ ∀ i : Task,
      ∃ (p : i.A.o <+: i.E.o) (Q : Tree i.E.src i.A.src (Stage.transition p)),
        Index (f i.ix) Q.node ∧
        ∀ x, i.E.src.Legal x → i.E.tree.node x = i.A.tree.node (Q.node x) := by
  have total (i : Task) (x : Word) : ∃ y, Match i x y := by
    obtain ⟨_,Q,e⟩ := i.refines
    exact ⟨Q.node x,fun h => ⟨Q.legal h,e x⟩⟩
  obtain ⟨u,hu,g⟩ := Checks.search (R := Match) checkMatch total
  obtain ⟨f,hf,t⟩ := hu.compile
  refine ⟨f,hf,fun i => ?_⟩
  obtain ⟨p,Q,e⟩ := i.refines
  have eq {n x} (h : x ∈ i.E.src.level n) : u i x = Q.node x := by
    have h' := i.E.src.legal_of_mem h
    obtain ⟨l,d⟩ := g i _ h'
    exact i.A.tree.injective_on l (Q.legal h) (d.symm.trans (e x))
  let T : Tree i.E.src i.A.src (Stage.transition p) := {
    node := u i
    computable := hu.compute i
    legal := fun h => by rw [eq h]; exact Q.legal h
    order := fun h l => by rw [eq h,eq l]; exact Q.order h l
    lengths := fun h l => by rw [eq h,eq l]; exact Q.lengths h l
    transfer := by intro k n x y h l; rw [eq h,eq l]; exact Q.transfer k h l }
  exact ⟨p,T,t i,fun x h => (g i x h).2⟩

end LIS.Guess.Factor
