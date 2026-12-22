module
public import LatticeInitialSegments.JumpSearch

/-! Uniform search for Π⁰₂ witnesses relative to the totality set. -/
@[expose] public section
namespace LIS
open Encodable
open scoped Classical

noncomputable def tot (n : ℕ) : ℕ :=
  if ∀ x, ((Denumerable.ofNat Program n).eval x).Dom then 0 else 1

theorem tot_spec (c : Program) : tot (encode c) = 0 ↔ ∀ x, (c.eval x).Dom := by
  simp [tot,Denumerable.ofNat_encode]

def unpack {A : Type} [Primcodable A] [Inhabited A] (n : ℕ) : A :=
  (decode n).getD default

theorem unpack_pr {A : Type} [Primcodable A] [Inhabited A] :
    Primrec (unpack (A := A)) := Primrec.option_getD.comp Primrec.decode (.const _)

@[simp] theorem unpack_encode {A : Type} [Primcodable A] [Inhabited A] (x : A) :
    unpack (encode x) = x := by simp [unpack]

variable {I : Type*} {P A B C : Type} [Primcodable P] [Primcodable A]
  [Primcodable B] [Primcodable C] {ix : I → P}

def Checks (ix : I → P) (R : I → A → Prop) :=
  ∃ f : I → A → Bool, Uniform ix f ∧ ∀ i a, f i a = true ↔ R i a

namespace Checks
variable {R S : I → A → Prop}

theorem fixed {p : A → Prop} (h : PrimrecPred p) : Checks ix (fun _ => p) :=
  ⟨_,.fixed h.decide.to_comp,by simp⟩

theorem comp (h : Checks ix R) {g : I → B → A} (hg : Uniform ix g) :
    Checks ix (fun i b => R i (g i b)) := by
  obtain ⟨_,hf,e⟩ := h
  exact ⟨_,hf.comp hg,fun i _ => e i _⟩

theorem conj (h : Checks ix R) (g : Checks ix S) :
    Checks ix (fun i a => R i a ∧ S i a) := by
  obtain ⟨_,hf,e⟩ := h
  obtain ⟨_,hg,d⟩ := g
  exact ⟨_,(Uniform.fixed Primrec.and.to_comp).comp (hf.pair hg),by simp [e,d]⟩

theorem neg (h : Checks ix R) : Checks ix (fun i a => ¬ R i a) := by
  obtain ⟨_,hf,e⟩ := h
  exact ⟨_,(Uniform.fixed Primrec.not.to_comp).comp hf,by simp [← e]⟩

theorem imp (h : Checks ix R) (g : Checks ix S) :
    Checks ix (fun i a => R i a → S i a) := by
  simpa using (h.conj g.neg).neg

theorem piTwo [Inhabited A] [Inhabited B] [Inhabited C] {test : I → A × B × C → Prop}
    (h : Checks ix test) :
    ∃ search : ℕ →. ℕ, RecursiveIn {oracle tot} search ∧
      ∀ i, (∃ a, ∀ b, ∃ w, test i (a,b,w)) →
        ∃ n ∈ search (encode (ix i)), ∀ b, ∃ w, test i (unpack n,b,w) := by
  obtain ⟨f,⟨g,hg,e⟩,spec⟩ := h
  let p := fun z : (P × ℕ) × ℕ => fun m : ℕ =>
    g (z.1.1,unpack z.1.2,unpack z.2,unpack m)
  have hp : Partrec₂ p := hg.comp
    (((Computable.fst.comp .fst).comp .fst).pair
      ((unpack_pr.to_comp.comp ((Computable.snd.comp .fst).comp .fst)).pair
      ((unpack_pr.to_comp.comp (.comp .snd .fst)).pair (unpack_pr.to_comp.comp .snd))))
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp
    (Partrec.bind_decode₂_iff.mp (Partrec.rfind hp))
  let ask := fun x => tot (encode (c.curry x))
  have recAsk : Nat.RecursiveIn {oracle tot} (oracle ask) := by
    have o : Nat.RecursiveIn {oracle tot} (oracle tot) := .oracle _ (by simp)
    have a : Nat.RecursiveIn {oracle tot} (oracle fun x => encode (c.curry x)) :=
      RecursiveIn.iff_nat.mp (Primrec.encode.comp
        (Nat.Partrec.Code.primrec₂_curry.comp (.const c) Primrec.id)).computableIn
    exact (o.comp a).of_eq (fun n => Part.bind_some _ (oracle tot))
  refine ⟨_,RecursiveIn.iff_nat.mpr recAsk.rfind,?_⟩
  intro i good
  let q := fun n => Part.map (fun m : ℕ => decide (m = 0))
    (oracle ask (Nat.pair (encode (ix i)) n))
  have eq (n : ℕ) : true ∈ q n ↔ ∀ b, ∃ w, test i (unpack n,b,w) := by
    simp only [q,oracle,ask,Part.map_some,Part.mem_some_iff,true_eq_decide_iff,tot_spec]
    have step (b : ℕ) :
        ((c.curry (Nat.pair (encode (ix i)) n)).eval b).Dom ↔
          ∃ w, test i (unpack n,unpack b,w) := by
      rw [Nat.Partrec.Code.eval_curry,← encode_nat n,← encode_prod_val,← encode_nat b,
        ← encode_prod_val,hc]
      simp only [decode₂_encode,Part.coe_some,Part.bind_some,encode_nat]
      have ep : p ((ix i,n),b) = fun m =>
          Part.some (f i (unpack n,unpack b,unpack m)) := funext fun m => e i _
      rw [ep]
      constructor
      · intro d
        obtain ⟨m,hm,_⟩ := Nat.rfind_dom.mp d
        exact ⟨unpack m,(spec i _).mp (Part.mem_some_iff.mp hm).symm⟩
      · rintro ⟨w,hw⟩
        apply Nat.rfind_dom.mpr
        exact ⟨encode w,Part.mem_some_iff.mpr (by simp [spec,hw]),fun _ => trivial⟩
    exact ⟨fun h b => by simpa using (step (encode b)).mp (h _),
      fun h b => (step b).mpr (h _)⟩
  obtain ⟨a,ha⟩ := good
  have dom : (Nat.rfind q).Dom := Nat.rfind_dom.mpr
    ⟨encode a,(eq _).mpr (by simpa using ha),fun _ => trivial⟩
  obtain ⟨n,hn⟩ := Part.dom_iff_mem.mp dom
  exact ⟨n,hn,(eq n).mp (Nat.rfind_spec hn)⟩

end Checks
end LIS
