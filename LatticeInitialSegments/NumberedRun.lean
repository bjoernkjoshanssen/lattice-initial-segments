module
public import LatticeInitialSegments.ReadLimit

/-! Use the same TOT program for every occurrence of (N), including
requirements subsequently injured by a change of guess. -/
@[expose] public section
namespace LIS
open Encodable Denumerable
open scoped Computability

theorem FiniteUse.compile :
    ∃ f : ℕ → Program, Primrec f ∧ ∀ e, Index (f e) (numbered e).eval := by
  have u : Uniform (@id ℕ) (fun e => (numbered e).eval) :=
    ⟨_,numbered_pr.to_comp.partrec,fun _ _ => rfl⟩
  exact u.compile

theorem halts_le_tot : oracle halts ≤ᵀ oracle tot := by
  let p := fun z : ℕ × ℕ => (ofNat Program z.1.unpair.1).eval z.1.unpair.2
  have hp : Partrec p := Nat.Partrec.Code.eval_part.comp
    ((Primrec.ofNat Program).to_comp.comp (Code.size_pr.to_comp.comp .fst))
    (Code.bits_pr.to_comp.comp .fst)
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.bind_decode₂_iff.mp hp)
  let j := fun y => encode (c.curry y)
  have hj : Primrec j := Primrec.encode.comp
    (Nat.Partrec.Code.primrec₂_curry.comp (.const c) .id)
  have e (y x : ℕ) : ((c.curry y).eval x).Dom ↔ ((ofNat Program y.unpair.1).eval y.unpair.2).Dom := by
    rw [Nat.Partrec.Code.eval_curry,← encode_nat y,← encode_nat x,← encode_prod_val,hc]
    simp only [decode₂_encode,Part.coe_some,Part.bind_some]
    rfl
  have eq : halts = fun y => 1 - tot (j y) := by
    funext y
    have d : (∀ x, ((c.curry y).eval x).Dom) ↔ ((ofNat Program y.unpair.1).eval y.unpair.2).Dom :=
      ⟨fun h => (e y 0).mp (h 0),fun h x => (e y x).mpr h⟩
    have d0 : tot (j y) = 0 ↔ ((ofNat Program y.unpair.1).eval y.unpair.2).Dom :=
      (tot_spec _).trans d
    unfold halts
    split
    · rename_i h; rw [d0.mpr h]
    · rename_i h; have ne := mt d0.mp h; omega
  rw [eq]
  have o : Nat.RecursiveIn {oracle tot} (oracle tot) := .oracle _ (by simp)
  exact RecursiveIn.iff_nat.mpr (Oracle.comp (Oracle.liftComp
    (Primrec.nat_sub.comp (.const 1) Primrec.id).to_comp) (Oracle.comp o (Oracle.liftComp hj.to_comp)))

namespace Guess.AvoidanceSearch

def Procedure (g : ℕ →. ℕ) :=
  ∀ i : Task, ∃ o, encode o ∈ g (encode i.ix) ∧ Realizes i o

def numberedReq (g : ℕ →. ℕ) : Requirement := fun w E F =>
  ∃ (i : Task) (o : Output), i.E = E ∧ i.ix.2.2.1 = w.length - 1 ∧
    encode o ∈ g (encode i.ix) ∧ Realizes i o ∧
    ∃ hx : i.E.src.Legal o.1, (i.E.restrict o.1 hx 0).Refines F ∧ splittingReq FiniteUse.numbered w E F

theorem admissible {g : ℕ →. ℕ} (ok : Procedure g) : Admissible (numberedReq g) := by
  intro w E fit
  obtain ⟨i,rfl,h⟩ := descriptions E (w.length - 1)
  obtain ⟨o,ans,out⟩ := ok i
  obtain ⟨hx,a⟩ := out
  have r := i.E.restrict_refines o.1 hx 0
  obtain ⟨F,e,t,l,f⟩ := splitting_ok FiniteUse.numbered w (i.E.restrict o.1 hx 0) (fit.strengthen rfl r)
  exact ⟨F,e,r.trans t,lt_of_le_of_lt r.roots.length_le l,i,o,rfl,h,ans,⟨hx,a⟩,hx,t,f⟩

theorem implements (g : ℕ →. ℕ) :
    ∀ w E F, numberedReq g w E F → requirements halts FiniteUse.numbered w E F := by
  rintro w E F ⟨i,o,_,e,_,⟨hx,h⟩,_,r,f⟩
  refine ⟨?_,f⟩
  rw [← e]
  exact h.1.mono r

theorem run (test : Node → ℕ → Bool) :
    ∃ g : ℕ →. ℕ, RecursiveIn {oracle tot} g ∧ Procedure g ∧
      ∃ H : Trace (fun o n => test o n = true) (numberedReq g),
        ¬ degree halts ≤ degree H.g ∧ Set.range H.induced = Set.Iic (degree H.g) ∧
        ∀ X, oracle tot ≤ᵀ oracle X → oracle (fun s => encode (H.word s)) ≤ᵀ oracle X →
          degree H.g < degree X := by
  obtain ⟨g,h,ok⟩ := uniformN
  let H := build test (admissible ok)
  exact ⟨g,h,ok,H,H.avoids_degree (implements g),H.lower_cone (implements g),
    fun _ l => H.strict_of_roots (implements g) (halts_le_tot.trans l)⟩

end Guess.AvoidanceSearch
end LIS
