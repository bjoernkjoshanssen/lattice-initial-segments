module
public import LatticeInitialSegments.DiagonalRounds

/-! Full approximation for Σ⁰₃ presentations. The bound comes from
the limit of the ordinary computable run. Diagonalization and splitting
are verified on that same run. -/
@[expose] public section
namespace LIS
open Full.Splitting Full.Splitting.Cover Full.Splitting.Priority

/-- Every Σ⁰₃-presentable bounded upper semilattice is isomorphic
to an initial segment of the Turing degrees with endpoint at most 0′. -/
theorem sigma_three_initial_segment_le {L : Type} [SemilatticeSup L] [BoundedOrder L]
    (S : SigmaThreePresentable ⊥ L) :
    ∃ g : TotalDegree, g ≤ Post.degreeJump ⊥ ∧ Nonempty (L ≃o Set.Iic g) := by
  rcases subsingleton_or_nontrivial L with h|h
  · exact ⟨⊥,bot_le,singleton_segment L⟩
  obtain ⟨R,e,c,⟨iso⟩,scans⟩ := Full.Diagram.of_sigmaThree S
  obtain ⟨C⟩ := routes
  obtain ⟨M⟩ := engine
  obtain ⟨T⟩ := treeTest
  obtain ⟨A⟩ := Diag.selector
  obtain ⟨j,ok⟩ := Diag.test_code
  obtain ⟨H,P,d,split⟩ := Diag.scheduler_requirements C M T A ok scans
  exact ⟨degree P.G,Diag.realization iso P d split⟩

end LIS
