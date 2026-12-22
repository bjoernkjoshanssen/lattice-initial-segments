module
public import Mathlib.Computability.PartrecCode
public import LatticeInitialSegments.Oracle

/-! Uniform computation on a family with possibly many descriptions of
the same object. A program may diverge off the promised descriptions. -/
@[expose] public section
namespace LIS
open Encodable
abbrev Program := Nat.Partrec.Code

variable {I : Type*} {P A B C : Type} [Primcodable P] [Primcodable A]
  [Primcodable B] [Primcodable C]

def Index (c : Program) (f : A → B) : Prop :=
  ∀ x, c.eval (encode x) = Part.some (encode (f x))

private theorem realize {f : A →. B} (h : Partrec f) :
    ∃ c : Program, ∀ x, c.eval (encode x) = Part.map encode (f x) := by
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.bind_decode₂_iff.mp h)
  exact ⟨c,fun x => by rw [hc]; simp [decode₂_encode]⟩

theorem index_exists {f : A → B} (h : Computable f) : ∃ c, Index c f := by
  obtain ⟨c,e⟩ := realize h.partrec
  exact ⟨c,fun x => by rw [e]; exact Part.map_some _ _⟩

def Uniform (ix : I → P) (f : I → A → B) : Prop :=
  ∃ g : P × A →. B, Partrec g ∧ ∀ i x, g (ix i,x) = Part.some (f i x)

namespace Uniform
variable {ix : I → P} {f : I → A → B}

theorem compile (h : Uniform ix f) :
    ∃ code : P → Program, Primrec code ∧ ∀ i, Index (code (ix i)) (f i) := by
  obtain ⟨g,hg,e⟩ := h
  obtain ⟨c,hc⟩ := realize hg
  refine ⟨fun p => c.curry (encode p),Nat.Partrec.Code.primrec₂_curry.comp
    (.const c) Primrec.encode,?_⟩
  intro i x
  rw [Nat.Partrec.Code.eval_curry,← encode_prod_val,hc,e,Part.map_some]

theorem fixed {g : A → B} (hg : Computable g) : Uniform ix (fun _ => g) :=
  ⟨_,(hg.comp Computable.snd).partrec,fun _ _ => rfl⟩

theorem fromIndex {c : P → Program} (hc : Computable c)
    (h : ∀ i, Index (c (ix i)) (f i)) : Uniform ix f := by
  have a : Partrec (fun z : P × A => (c z.1).eval (encode z.2)) :=
    Nat.Partrec.Code.eval_part.comp (hc.comp .fst) (Primrec.encode.to_comp.comp .snd)
  have b : Partrec (fun z : (P × A) × ℕ => (decode (α := B) z.2 : Part B)) :=
    (Primrec.decode.to_comp.comp Computable.snd).ofOption
  refine ⟨_,a.bind b.to₂,?_⟩
  intro i x
  simp [h i x]

theorem comp {g : I → B → C} (hg : Uniform ix g) (hf : Uniform ix f) :
    Uniform ix (fun i x => g i (f i x)) := by
  obtain ⟨u,hu,eu⟩ := hf
  obtain ⟨v,hv,ev⟩ := hg
  have b := hv.comp ((Computable.fst.comp (Computable.fst (β := B) (α := P × A))).pair
    Computable.snd)
  refine ⟨_,hu.bind b.to₂,?_⟩
  intro i x
  simp [eu,ev]

theorem pair {g : I → A → C} (hf : Uniform ix f) (hg : Uniform ix g) :
    Uniform ix (fun i x => (f i x,g i x)) := by
  obtain ⟨u,hu,eu⟩ := hf
  obtain ⟨v,hv,ev⟩ := hg
  have b := (hv.comp (Computable.fst (β := B))).map
    (g := fun (z : (P × A) × B) y => (z.2,y)) ((Computable.snd.comp Computable.fst).pair Computable.snd)
  refine ⟨_,hu.bind b.to₂,?_⟩
  intro i x
  simp [eu,ev]

theorem listMap [Inhabited A] (hf : Uniform ix f) :
    Uniform ix (fun i => List.map (f i)) := by
  obtain ⟨u,hu,eu⟩ := hf
  let step := fun (z : P × List A) (r : ℕ × List B) =>
    Part.map (fun y => r.2 ++ [y]) (u (z.1,z.2.getD r.1 default))
  have hs : Partrec₂ step :=
    (hu.comp ((Computable.fst.comp Computable.fst).pair
      ((Primrec.list_getD default).to_comp.comp (Computable.snd.comp Computable.fst)
        (Computable.fst.comp Computable.snd)))).map
      (g := fun (z : (P × List A) × ℕ × List B) y => z.2.2 ++ [y])
      (Computable.list_concat.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
        Computable.snd)
  refine ⟨_,Partrec.nat_rec (Computable.list_length.comp Computable.snd)
    (Computable.const ([] : List B)).partrec hs,?_⟩
  intro i xs
  suffices ∀ n ≤ xs.length, Nat.rec (Part.some ([] : List B))
      (fun j prev => prev.bind fun l => step (ix i,xs) (j,l)) n =
      Part.some ((xs.take n).map (f i)) by
    have h := this xs.length le_rfl
    rw [List.take_length] at h
    exact h
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    have e : n < xs.length := hn
    rw [List.take_succ_eq_append_getElem e,List.map_append]
    simp only [ih (by omega),Part.bind_some]
    simp only [step,eu,Part.map_some,List.map_cons,List.map_nil,
      List.getD_eq_getElem?_getD,List.getElem?_eq_getElem e,Option.getD_some]

end Uniform
end LIS
