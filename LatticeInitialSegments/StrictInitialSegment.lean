module
public import LatticeInitialSegments.FullInitialSegment
public import LatticeInitialSegments.WithTopPresentation

/-! A strict bound by adjoining a top. The construction itself
only has to place the enlarged semilattice at or below 0′. -/
@[expose] public section
namespace LIS

variable {L : Type} [SemilatticeSup L] [BoundedOrder L]

/-- Restrict an initial segment representation of the enlarged order
to the cone below the old greatest element. -/
theorem restrict_old_top {g : TotalDegree} (e : WithTop L ≃o Set.Iic g) :
    ∃ h < g, Nonempty (L ≃o Set.Iic h) := by
  let t : WithTop L := ↑(⊤ : L)
  have lt : e t < ⊤ := by
    rw [← e.map_top,e.lt_iff_lt]
    exact WithTop.coe_lt_top _
  let f : L → Set.Iic (e t).val := fun a =>
    ⟨(e a).val,e.monotone (WithTop.coe_le_coe.mpr (show a ≤ ⊤ from le_top))⟩
  have order (a b : L) : f a ≤ f b ↔ a ≤ b :=
    (e.le_iff_le (x := (a : WithTop L)) (y := (b : WithTop L))).trans WithTop.coe_le_coe
  have inj : Function.Injective f := fun a b eq =>
    le_antisymm ((order a b).mp eq.le) ((order b a).mp eq.ge)
  have onto : Function.Surjective f := by
    intro v
    let u : Set.Iic g := ⟨v.val,cone_le (e t) v⟩
    have small : u < ⊤ := lt_of_le_of_lt (show u ≤ e t from v.property) lt
    have ne : e.symm u ≠ ⊤ := by
      rw [← e.symm.map_top]
      exact e.symm.injective.ne small.ne
    obtain ⟨a,eq⟩ := WithTop.ne_top_iff_exists.mp ne
    have val := congrArg Subtype.val ((congrArg e eq).trans (e.apply_symm_apply u))
    exact ⟨a,Subtype.ext val⟩
  exact ⟨(e t).val,lt,⟨⟨Equiv.ofBijective f ⟨inj,onto⟩,fun {a b} => order a b⟩⟩⟩

/-- Every Σ⁰₃-presentable bounded upper semilattice is isomorphic
to an initial segment of the Turing degrees strictly below 0′. -/
theorem sigma_three_initial_segment (S : SigmaThreePresentable ⊥ L) :
    ∃ g : TotalDegree, g < Post.degreeJump ⊥ ∧ Nonempty (L ≃o Set.Iic g) := by
  obtain ⟨g,bound,⟨e⟩⟩ := sigma_three_initial_segment_le (SigmaTwoPresentable.withTop S)
  obtain ⟨h,lt,iso⟩ := restrict_old_top e
  exact ⟨h,lt.trans_le bound,iso⟩

end LIS
