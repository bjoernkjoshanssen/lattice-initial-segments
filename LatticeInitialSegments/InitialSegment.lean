module
public import LatticeInitialSegments.Reflection

/-! The initial segment theorem without a prescribed upper bound.
The construction avoids the halting set even for arbitrary countable
bounded upper semilattices. -/
@[expose] public section
namespace LIS
open scoped Computability

theorem zero_le_degree (X : RealSeq) : degree (fun _ => 0) ≤ degree X :=
  (degree_le _ _).mpr (RecursiveIn.iff_nat.mpr .zero)

theorem halts_above_zero : ¬ degree halts ≤ degree (fun _ => 0) := by
  intro h
  have p : Partrec (oracle halts) := TuringReducible.partrec_of_const
    (s := Part.some 0) ((degree_le _ _).mp h)
  exact halts_not_computable (p.of_eq_tot (by simp [oracle]))

variable (L : Type) [SemilatticeSup L] [BoundedOrder L]

theorem singleton_segment [Subsingleton L] :
    Nonempty (L ≃o Set.Iic (degree (fun _ => 0))) := by
  let _ : Unique L := uniqueOfSubsingleton ⊥
  let _ : Subsingleton (Set.Iic (degree (fun _ => 0))) := by
    constructor
    rintro ⟨⟨_,X,rfl⟩,hx⟩ ⟨⟨_,Y,rfl⟩,hy⟩
    apply Subtype.ext
    exact (le_antisymm (show degree X ≤ degree (fun _ => 0) from hx) (zero_le_degree X)).trans
      (le_antisymm hy (zero_le_degree Y)).symm
  let _ : Unique (Set.Iic (degree (fun _ => 0))) := uniqueOfSubsingleton ⟨degree (fun _ => 0),Set.mem_Iic.mpr le_rfl⟩
  exact ⟨OrderIso.ofUnique _ _⟩

namespace Guess
open Encodable

theorem realization (test : Node → ℕ → Bool) :
    ∃ (s g : ℕ →. ℕ), RecursiveIn {oracle halts} s ∧ Diagonal.Procedure s ∧
      RecursiveIn {oracle tot} g ∧ AvoidanceSearch.Procedure g ∧
      ∃ H : Trace (fun o n => test o n = true) (allReq s g),
        ¬ degree halts ≤ degree H.g ∧
        Nonempty (Limit (fun o n => test o n = true) ≃o Set.Iic (degree H.g)) ∧
        ∀ X, oracle tot ≤ᵀ oracle X → oracle (fun n => encode (H.word n)) ≤ᵀ oracle X →
          degree H.g < degree X := by
  obtain ⟨s,hs,d⟩ := Diagonal.uniform
  obtain ⟨g,hg,a⟩ := AvoidanceSearch.uniformN
  let H := build test (all_ok d a)
  exact ⟨s,g,hs,d,hg,a,H,H.avoids_degree (all_numbered s g),
    ⟨H.segment (all_diagonal s g) (all_numbered s g)⟩,
    fun _ l => H.strict_of_roots (all_numbered s g) (halts_le_tot.trans l)⟩

theorem realize_limit (R : Test) :
    ∃ G, ¬ degree halts ≤ degree G ∧ Nonempty (Limit R ≃o Set.Iic (degree G)) := by
  classical
  let test := fun o n => decide (R o n)
  obtain ⟨_,_,_,_,_,_,H,h,f,_⟩ := realization test
  have e : (fun o n => test o n = true) = R := by funext o n; simp [test]
  exact ⟨H.g,h,by rw [← e]; exact f⟩

end Guess

open Guess in
/-- Every countable bounded upper semilattice is a full initial segment
whose top does not compute the halting set. -/
theorem countable_initial_segment [Countable L] :
    ∃ G, ¬ degree halts ≤ degree G ∧ Nonempty (L ≃o Set.Iic (degree G)) := by
  rcases subsingleton_or_nontrivial L with h|h
  · exact ⟨_,halts_above_zero,singleton_segment L⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat L
  let val : ℕ → L := fun n => match n with
    | 0 => ⊥
    | 1 => ⊤
    | n+2 => f n
  have onto : Function.Surjective val := by
    intro a
    obtain ⟨n,rfl⟩ := hf a
    exact ⟨n+2,rfl⟩
  let N : Names L := ⟨val,onto,rfl,rfl,fun a b c _ _ => val a ⊔ val b = val c,by simp⟩
  obtain ⟨G,u,⟨e⟩⟩ := realize_limit N.R
  exact ⟨G,u,⟨N.iso.symm.trans e⟩⟩

end LIS
