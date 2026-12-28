module
public import LatticeInitialSegments.StageChecks

/-! Choosing the agreement label and the meet interpolants uniformly
from the node. The table name of the chosen label is canonical. -/
@[expose] public section
namespace LIS.Full.Splitting
open Guess Dialogue

def Agreement (o : Node) (p : ℕ × ℕ) (m : ℕ) :=
  m < count o ∧ ∀ j : Stage o, (table o).unionTable.rel j p.1 p.2 ↔ j ≤ element o m

theorem agreement :
    ∃ f, Uniform id f ∧ ∀ o p, Agreement o p (f o p) := by
  have check : Checks (@id Node) (fun o (p : (ℕ × ℕ) × ℕ) => Agreement o p.1 p.2) := by
    have x : Uniform (@id Node) (fun _ => @id (((ℕ × ℕ) × ℕ) × ℕ)) := .input
    have h := (rel x.right x.left.left.left x.left.left.right).iff
      (below x.right x.left.right)
    exact (Checks.lt Uniform.input.right (Uniform.param count_comp)).conj
      (Splitting.all (R := fun o (p : (ℕ × ℕ) × ℕ) j =>
        (table o).unionTable.rel j p.1.1 p.1.2 ↔ j ≤ element o p.2) h)
  apply Checks.search (R := Agreement) check
  intro o p
  obtain ⟨k,h⟩ := (table o).unionTable.greatest_agreement p.1 p.2
  exact ⟨num k,num_lt k,by rwa [element_num]⟩

noncomputable def meetData (o : Node) (x : MeetData ℕ) : MeetData (Stage o) :=
  ((element o x.1.1,element o x.1.2),x.2)

theorem meet_project {A : Type} [Primcodable A] {a b : Node → A → ℕ} {x : Node → A → Word}
    (ha : Uniform id a) (hb : Uniform id b) (hx : Uniform id x) :
    Uniform id (fun o z => (table o).unionTable.project
      (element o (a o z) ⊓ element o (b o z)) (x o z)) := by
  simpa only [infimum_eq,element_num] using projectU (meetU ha hb) hx

local macro "meetU_check" : tactic => `(tactic|
  with_reducible repeat' first
    | exact Uniform.input
    | exact Uniform.constant _
    | apply Uniform.left
    | apply Uniform.right
    | apply Checks.conj
    | apply Checks.eq
    | apply Checks.lt
    | apply tailU
    | apply meet_project
    | apply projectU
    | apply Uniform.apply₁ Computable.list_length)

theorem interpolants :
    ∃ f, Uniform (@id Node) f ∧ ∀ o (x : MeetData ℕ),
      MeetReady (table o) (meetData o x) → Meets (table o) (meetData o x) (f o x) := by
  apply Splitting.choose (G := fun o x => MeetReady (table o) (meetData o x))
    (R := fun o x => Meets (table o) (meetData o x)) _ _
    (fun o x => meets_exists (table o) (meetData o x))
  · unfold MeetReady meetData
    meetU_check
  · unfold Meets meetData
    meetU_check

end LIS.Full.Splitting
