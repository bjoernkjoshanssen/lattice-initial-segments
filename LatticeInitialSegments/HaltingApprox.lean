module
public import LatticeInitialSegments.TotalitySearch
public import Mathlib.Computability.Halting

/-! A computable approximation to the specific halting set used for (N). -/
@[expose] public section
namespace LIS
open Denumerable Encodable Nat.Partrec.Code
open scoped Classical

def haltsAt (y s : ℕ) :=
  if (evaln s (ofNat Program y.unpair.1) y.unpair.2).isSome then 1 else 0

theorem haltsAt_pr : Primrec₂ haltsAt :=
  Primrec.ite ((Primrec.eq.comp (Primrec.option_isSome.comp
    (primrec_evaln.comp ((Primrec.snd.pair ((Primrec.ofNat Program).comp
      (Code.size_pr.comp .fst))).pair (Code.bits_pr.comp .fst)))) (.const true)))
    (.const 1) (.const 0)

theorem haltsAt_limit (y : ℕ) : ∃ s, ∀ t ≥ s, haltsAt y t = halts y := by
  let c := ofNat Program y.unpair.1
  by_cases h : (c.eval y.unpair.2).Dom
  · obtain ⟨a,e⟩ := Part.dom_iff_mem.mp h
    obtain ⟨s,g⟩ := evaln_complete.mp e
    refine ⟨s,fun t l => ?_⟩
    have b : evaln t c y.unpair.2 = some a := evaln_mono l g
    simp [haltsAt,halts,← show c = ofNat Program y.unpair.1 from rfl,h,b]
  · refine ⟨0,fun t _ => ?_⟩
    have b : evaln t c y.unpair.2 = none := by
      cases e : evaln t c y.unpair.2 with
      | none => rfl
      | some a => exact (h (Part.dom_iff_mem.mpr ⟨a,evaln_sound e⟩)).elim
    simp [haltsAt,halts,← show c = ofNat Program y.unpair.1 from rfl,h,b]

theorem halts_not_computable : ¬ Computable halts := by
  intro h
  apply ComputablePred.halting_problem 0
  have g := h.comp (Primrec₂.natPair.comp (Primrec.encode (α := Program)) (.const 0)).to_comp
  exact ((Primrec.eq.decide.to_comp.comp g (.const 1)).computablePred).of_eq
    (by intro c; simp [halts])

end LIS
