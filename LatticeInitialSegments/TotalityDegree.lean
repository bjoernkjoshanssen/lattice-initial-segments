module
public import LatticeInitialSegments.RelativePost
public import LatticeInitialSegments.DegreeMap

/-! The totality set has the degree of the iterated oracle halting problem. -/
@[expose] public section
namespace LIS.Post
open Encodable Denumerable Nat.Partrec.Code
open scoped Computability Classical

def zero : RealSeq := fun _ => 0
noncomputable def second := jump (jump zero)

def pending (i : ℕ) :=
  if (evaln i.unpair.2.unpair.2 (ofNat Program i.unpair.1) i.unpair.2.unpair.1).isSome = true
    then 1 else 0

theorem pending_pr : Primrec pending :=
  Primrec.ite (Primrec.eq.comp (.comp .option_isSome (primrec_evaln.comp
    (((Code.bits_pr.comp Code.bits_pr).pair ((Primrec.ofNat Program).comp Code.size_pr)).pair
      (Code.size_pr.comp Code.bits_pr)))) (.const true)) (.const _) (.const _)

theorem not_total : Sigma2 zero (fun i => tot i ≠ 0) := by
  refine ⟨_,Oracle.liftComp pending_pr.to_comp,fun i => ?_⟩
  simp only [tot,pending,Nat.unpair_pair]
  have eq (n : ℕ) : ((ofNat Program i).eval n).Dom ↔
      ∃ k, (evaln k (ofNat Program i) n).isSome = true := by
    rw [Part.dom_iff_mem]
    simp only [evaln_complete,Option.isSome_iff_exists]
    exact exists_comm
  simp [eq]

theorem tot_le_second : oracle tot ≤ᵀ oracle second := by
  obtain ⟨e,d⟩ := (to_jump not_total).index
  have o : Rec second second := .oracle _ (by simp)
  apply RecursiveIn.iff_nat.mpr
  refine (Oracle.comp (Oracle.liftComp flip_pr.to_comp)
    (Oracle.comp o (Oracle.liftComp (Primrec₂.natPair.comp (.const e) .id).to_comp))).of_eq ?_
  intro i
  simp only [oracle,id_eq,flipZero,second,jump_zero,← d]
  unfold tot
  split <;> simp

/-- Every Σ₂ predicate reduces many-one to non-totality. -/
theorem complete {P : ℕ → Prop} (h : Sigma2 zero P) :
    ∃ r : ℕ → ℕ, Primrec r ∧ ∀ i, P i ↔ tot (r i) ≠ 0 := by
  obtain ⟨f,hf,d⟩ := h
  obtain ⟨g,hg,t⟩ := counterexample hf
  have pg : Partrec g := RecursiveIn.partrec_of_const (s := Part.some 0)
    (RecursiveIn.iff_nat.mpr hg)
  obtain ⟨b,hb⟩ := exists_code.mp (Partrec.nat_iff.mp pg)
  refine ⟨_,Primrec.encode.comp (primrec₂_curry.comp (.const b) .id),fun i => ?_⟩
  rw [d,Ne,tot_spec]
  simp [eval_curry,hb,← t]

theorem second_le_tot : oracle second ≤ᵀ oracle tot := by
  obtain ⟨r,hr,d⟩ := complete (of_jump (halt_ce (jump zero)))
  have o : Rec tot tot := .oracle _ (by simp)
  apply RecursiveIn.iff_nat.mpr
  refine (Oracle.comp (Oracle.liftComp flip_pr.to_comp)
    (Oracle.comp o (Oracle.liftComp hr.to_comp))).of_eq ?_
  intro i
  change Part.some (flipZero (tot (r i))) = Part.some (jump (jump zero) i)
  rw [jump,d]
  unfold flipZero
  split <;> simp_all

theorem tot_degree : degree tot = degree (jump (jump zero)) :=
  le_antisymm ((degree_le _ _).mpr tot_le_second) ((degree_le _ _).mpr second_le_tot)

end LIS.Post
