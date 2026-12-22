module
public import LatticeInitialSegments.GuessNormal
public import LatticeInitialSegments.GuessRun

/-! The universal diagram, the direct-limit theorem, and stabilization
of guessed initial segments for the same relative test. -/
@[expose] public section
namespace LIS.Guess
open Code

/-- A single recursive diagram suffices. Only the predicate choosing
the path depends on the input presentation. -/
theorem recursiveDiagram : Computable code ∧
    Computable (fun z : Node × Bool =>
      mapCode (table z.1) (table (child z)) (Stage.transition
        (show z.1 <+: child z from List.prefix_append _ _))) :=
  ⟨Computable.fst.comp data_comp,edge_comp⟩

variable {X : RealSeq} {L : Type} [SemilatticeSup L] [BoundedOrder L] [Nontrivial L]

theorem proposition234 (S : SigmaTwo X L) :
    Computable code ∧ Computable edgeCode ∧
    ∃ test : Node → ℕ → Bool, Relative X (fun z : Node × ℕ => test z.1 z.2 = true) ∧
      Nonempty (Limit (fun o y => test o y = true) ≃o L) := by
  classical
  obtain ⟨N,h⟩ := normal S
  let test := fun o y => decide (N.R o y)
  have eq : (fun o y => test o y = true) = N.R := by funext o y; simp [test]
  refine ⟨recursiveDiagram.1,recursiveDiagram.2,test,?_,?_⟩
  · simpa [test] using test_relative h
  · rw [eq]
    exact ⟨N.iso⟩

omit [Nontrivial L] in
theorem final_requirement {A : Type*} (test : Node → ℕ → Bool)
    (save : ℕ → Stack A → Stack A → Bool → A) (n : ℕ) :
    let z := states test save
    ∃ s, bits (z s).1 = path (fun o y => test o y = true) (n+1) ∧
      (z s).2 = true ∧ (∀ t ≥ s, (z s).1 <+: (z t).1) ∧
      (z (s+1)).1 = (z s).1 ∧ (z (s+1)).2 = false ∧
      ∀ t > s, (z t).2 = true → n+1 < (z t).1.length :=
  (run test save).lemma43 n

end LIS.Guess
