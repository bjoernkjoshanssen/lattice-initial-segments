module
public import LatticeInitialSegments.Uniform

/-! A uniform search for a witness satisfying a Π⁰₁ condition on promised
inputs. The oracle is the characteristic function of the universal halting set. -/
@[expose] public section
namespace LIS
open Encodable
open scoped Classical

noncomputable def halts (n : ℕ) : ℕ :=
  if ((Denumerable.ofNat Program n.unpair.1).eval n.unpair.2).Dom then 1 else 0

theorem halts_spec (c : Program) (x : ℕ) :
    halts (Nat.pair (encode c) x) = 0 ↔ ¬ (c.eval x).Dom := by
  simp [halts,Denumerable.ofNat_encode]

namespace Uniform
variable {I : Type*} {P : Type} [Primcodable P] {ix : I → P}

private theorem counter_index {test : I → ℕ × ℕ → Bool}
    (h : Uniform ix test) :
    ∃ c : Program, ∀ i n, ¬ (c.eval (Nat.pair (encode (ix i)) n)).Dom ↔
      ∀ m, test i (n,m) = false := by
  obtain ⟨g,hg,e⟩ := h
  let p := fun z : P × ℕ => fun m : ℕ => g (z.1,z.2,m)
  have hp : Partrec₂ p := hg.comp ((Computable.fst.comp Computable.fst).pair
    ((Computable.snd.comp Computable.fst).pair Computable.snd))
  have r := Partrec.rfind hp
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.bind_decode₂_iff.mp r)
  refine ⟨c,fun i n => ?_⟩
  rw [← encode_nat n,← encode_prod_val,hc]
  simp only [decode₂_encode,Part.coe_some,Part.bind_some]
  have eq : p (ix i,n) = fun m => Part.some (test i (n,m)) := funext fun m => e i (n,m)
  rw [eq]
  change ¬ (Nat.rfind (fun m => Part.some (test i (n,m)))).Dom ↔ _
  rw [encode_nat]
  constructor
  · intro h m
    cases g : test i (n,m) with
    | false => rfl
    | true => exact (h (Nat.rfind_dom.mpr ⟨m,Part.mem_some_iff.mpr g.symm,fun _ => trivial⟩)).elim
  · intro h g
    obtain ⟨m,hm,_⟩ := Nat.rfind_dom.mp g
    have eqm : true = test i (n,m) := Part.mem_some_iff.mp hm
    exact Bool.noConfusion (eqm.trans (h m))

/-- No assumption is made on indices outside the image of ix. -/
theorem piOne {test : I → ℕ × ℕ → Bool} (h : Uniform ix test) :
    ∃ search : ℕ →. ℕ, RecursiveIn {oracle halts} search ∧
      ∀ i, (∃ n, ∀ m, test i (n,m) = false) → ∃ n ∈ search (encode (ix i)), ∀ m, test i (n,m) = false := by
  obtain ⟨c,hc⟩ := counter_index h
  let ask := fun x => halts (Nat.pair (encode c) x)
  have f : Nat.RecursiveIn {oracle halts} (oracle ask) := by
    have o : Nat.RecursiveIn {oracle halts} (oracle halts) := .oracle _ (by simp)
    have g : Nat.RecursiveIn {oracle halts} (oracle fun x => Nat.pair (encode c) x) :=
      RecursiveIn.iff_nat.mp (Primrec₂.natPair.comp (.const _) Primrec.id).computableIn
    exact (o.comp g).of_eq (fun n => Part.bind_some _ (oracle halts))
  refine ⟨_,RecursiveIn.iff_nat.mpr f.rfind,?_⟩
  intro i existsGood
  let p := fun n => Part.map (fun m : ℕ => decide (m = 0)) (oracle ask (Nat.pair (encode (ix i)) n))
  have spec (n : ℕ) : true ∈ p n ↔ ∀ m, test i (n,m) = false := by
    rw [← hc]
    simp only [p,oracle,ask,Part.map_some,Part.mem_some_iff,true_eq_decide_iff,halts_spec]
  obtain ⟨w,hw⟩ := existsGood
  have dom : (Nat.rfind p).Dom := Nat.rfind_dom.mpr ⟨w,(spec w).mpr hw,fun _ => trivial⟩
  obtain ⟨n,hn⟩ := Part.dom_iff_mem.mp dom
  exact ⟨n,hn,(spec n).mp (Nat.rfind_spec hn)⟩

end Uniform
end LIS
