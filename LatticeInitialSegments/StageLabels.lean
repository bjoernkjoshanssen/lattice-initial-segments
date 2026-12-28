module
public import LatticeInitialSegments.DiagramSegment

/-! Natural-number names for the labels at a varying node. We use
the numbering in the computed operation table for the node, so that
the same integer can be used by a saved question and by its caller.
All operations have a total interpretation on malformed names. -/
@[expose] public section
namespace LIS.Full.Splitting
open Guess Encodable

/-- Local to the splitting controller. -/
@[instance_reducible] noncomputable def coding (o : Node) : Primcodable (Stage o) :=
  Primcodable.ofEquiv _ (table o).idx
attribute [local instance] coding

noncomputable def num {o : Node} (k : Stage o) := ((table o).idx k).val
noncomputable def count (o : Node) := Code.get (code o) 0
noncomputable def normalize (o : Node) (a : ℕ) := if a < count o then a else 0

variable {o : Node}

theorem num_lt (k : Stage o) : num k < count o := ((table o).idx k).isLt

theorem normalize_lt (o : Node) (a : ℕ) : normalize o a < count o := by
  unfold normalize
  split
  · assumption
  · exact (Nat.zero_le _).trans_lt (num_lt (⊥ : Stage o))

noncomputable def element (o : Node) (a : ℕ) :=
  (table o).idx.symm ⟨normalize o a,normalize_lt o a⟩

@[simp] theorem encode_eq (k : Stage o) : encode k = num k := rfl
@[simp] theorem normal_num (k : Stage o) : normalize o (num k) = num k :=
  ite_eq_left (num_lt k)
@[simp] theorem num_element (o : Node) (a : ℕ) : num (element o a) = normalize o a := by
  simp [num,element]
@[simp] theorem element_num (k : Stage o) : element o (num k) = k := by
  apply (table o).idx.injective
  exact Fin.ext ((num_element _ _).trans (normal_num _))

theorem count_comp : Computable count :=
  Code.get_pr.to_comp.comp Guess.recursiveDiagram.1 (.const 0)

theorem normalize_comp : Computable₂ normalize := by
  have test := (Primrec.nat_lt.decide.to_comp.comp Computable.snd
    (count_comp.comp Computable.fst))
  exact (Computable.cond test Computable.snd (Computable.const 0)).of_eq
    fun z => by simp [normalize,Bool.cond_eq_ite]

theorem project_comp : Computable (fun z : Node × ℕ × Word =>
    (table z.1).unionTable.project (element z.1 z.2.1) z.2.2) := by
  have r := (Primrec.list_getD ([] : Word)).to_comp.comp
    (Computable.snd.comp (data_comp.comp (Computable.fst (β := ℕ × Word))))
    (normalize_comp.comp .fst (.comp .fst .snd))
  have c := Guess.Split.project_comp.comp ((Computable.fst.pair r).pair (.comp .snd .snd))
  apply c.of_eq
  rintro ⟨o,a,w⟩
  let i : Fin (count o) := ⟨_,normalize_lt o a⟩
  obtain ⟨h,e⟩ := represents o i
  have eq : Split.label o (row (data o).2 i) = element o a := by
    refine Eq.trans ?_ e
    exact Subtype.ext (congrArg (sig o) (show Split.safe o (row (data o).2 i) =
      row (data o).2 i from ite_eq_left h))
  exact congrArg (fun k => (table o).unionTable.project k w) eq

/-- The operation table handles meet even at inconsistent guesses. -/
noncomputable def infimum (o : Node) (a b : ℕ) :=
  Code.inf (code o) (normalize o a) (normalize o b)

theorem infimum_comp : Computable (fun z : Node × ℕ × ℕ => infimum z.1 z.2.1 z.2.2) :=
  Code.get_pr.to_comp.comp (Code.get_pr.to_comp.comp
    (Code.get_pr.to_comp.comp (Guess.recursiveDiagram.1.comp .fst) (.const 4))
    (normalize_comp.comp .fst (.comp .fst .snd)))
    (normalize_comp.comp .fst (.comp .snd .snd))

theorem infimum_eq (o : Node) (a b : ℕ) :
    infimum o a b = num (element o a ⊓ element o b) := by
  have h : Code.inf (code o) (num (element o a)) (num (element o b)) = _ :=
    (table o).meet (element o a) (element o b)
  rw [num_element,num_element] at h
  exact h

@[simp] theorem infimum_num (k l : Stage o) :
    infimum o (num k) (num l) = num (k ⊓ l) := by simp [infimum_eq]

end LIS.Full.Splitting
