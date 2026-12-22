module
public import LatticeInitialSegments.RestrictionTests

/-! Bounded quantification and total search on valid program descriptions. -/
@[expose] public section
namespace LIS
variable {I : Type*} {P A B C : Type} [Primcodable P] [Primcodable A] [Primcodable B]
  [Primcodable C] {ix : I → P}

namespace Uniform

theorem input : Uniform ix (fun _ (x : A) => x) := .fixed .id

theorem constant (a : A) : Uniform ix (fun _ (_ : B) => a) := .fixed (.const a)

theorem left {f : I → A → B × C} (h : Uniform ix f) :
    Uniform ix (fun i x => (f i x).1) := (fixed Computable.fst).comp h

theorem right {f : I → A → B × C} (h : Uniform ix f) :
    Uniform ix (fun i x => (f i x).2) := (fixed Computable.snd).comp h

theorem apply₁ {f : B → C} (hf : Computable f) {g : I → A → B} (hg : Uniform ix g) :
    Uniform ix (fun i x => f (g i x)) := (fixed hf).comp hg

theorem apply₂ {D : Type} [Primcodable D] {f : B → C → D} (hf : Computable₂ f)
    {g : I → A → B} {h : I → A → C} (hg : Uniform ix g) (hh : Uniform ix h) :
    Uniform ix (fun i x => f (g i x) (h i x)) := (fixed hf).comp (hg.pair hh)

theorem mapWith [Inhabited A] [Inhabited B] {xs : I → A → List B} {f : I → A → B → C}
    (h : Uniform ix xs) (g : Uniform ix (fun i (z : A × B) => f i z.1 z.2)) :
    Uniform ix (fun i a => (xs i a).map (f i a)) := by
  have tag : Primrec (fun z : A × List B => z.2.map (fun b => (z.1,b))) :=
    Primrec.list_map (g := fun (z : A × List B) b => (z.1,b)) .snd ((Primrec.fst.comp .fst).pair .snd)
  simpa [Function.comp_def] using g.listMap.comp ((fixed tag.to_comp).comp (input.pair h))

theorem compute {f : I → A → B} (h : Uniform ix f) (i : I) : Computable (f i) := by
  obtain ⟨_,g,e⟩ := h
  exact (g.comp ((Computable.const (ix i)).pair .id)).of_eq_tot
    (fun x => Part.eq_some_iff.mp (e i x))

theorem iterate {f : I → A → B} {step : I → A → ℕ → B → B}
    (h : Uniform ix f) (g : Uniform ix (fun i (z : A × ℕ × B) => step i z.1 z.2.1 z.2.2)) :
    Uniform ix (fun i (z : A × ℕ) => Nat.rec (motive := fun _ => B) (f i z.1) (step i z.1) z.2) := by
  obtain ⟨u,hu,eu⟩ := h
  obtain ⟨v,hv,ev⟩ := g
  let s := fun (z : P × A × ℕ) (p : ℕ × B) => v (z.1,z.2.1,p)
  have hs : Partrec₂ s := hv.comp ((Computable.fst.comp .fst).pair
    ((Computable.fst.comp (.comp .snd .fst)).pair .snd))
  refine ⟨_,Partrec.nat_rec (Computable.snd.comp .snd)
    (hu.comp (Computable.fst.pair (.comp .fst .snd))) hs,?_⟩
  rintro i ⟨a,n⟩
  simp only [eu,s,ev]
  induction n with
  | zero => rfl
  | succ n ih => simp only [ih,Part.bind_some]

end Uniform

namespace Checks

theorem iff {R S : I → A → Prop} (h : Checks ix R) (g : Checks ix S) :
    Checks ix (fun i a => R i a ↔ S i a) := by
  simpa only [← iff_iff_implies_and_implies] using (h.imp g).conj (g.imp h)

theorem eq {f g : I → A → B} (hf : Uniform ix f) (hg : Uniform ix g) :
    Checks ix (fun i a => f i a = g i a) := equal.comp (hf.pair hg)

theorem lt {f g : I → A → ℕ} (hf : Uniform ix f) (hg : Uniform ix g) :
    Checks ix (fun i a => f i a < g i a) :=
  (Checks.fixed (p := fun z : ℕ × ℕ => z.1 < z.2) Primrec.nat_lt).comp (hf.pair hg)

theorem member {xs : I → A → List B} {f : I → A → B} (hf : Uniform ix f) (h : Uniform ix xs) :
    Checks ix (fun i a => f i a ∈ xs i a) := mem.comp (h.pair hf)

variable [Inhabited A] [Inhabited B]

theorem each {xs : I → A → List B} {R : I → A → B → Prop} (h : Uniform ix xs)
    (g : Checks ix (fun i (z : A × B) => R i z.1 z.2)) :
    Checks ix (fun i a => ∀ b ∈ xs i a, R i a b) := by
  obtain ⟨f,hf,e⟩ := g
  have all : Primrec (fun l : List Bool => l.all id) :=
    Primrec.list_all (p := fun _ b => b) .id .snd
  exact ⟨_,Uniform.apply₁ all.to_comp (h.mapWith (f := fun i a b => f i (a,b)) hf),
    by simp [List.all_eq_true,e]⟩

theorem any {xs : I → A → List B} {R : I → A → B → Prop} (h : Uniform ix xs)
    (g : Checks ix (fun i (z : A × B) => R i z.1 z.2)) :
    Checks ix (fun i a => ∃ b ∈ xs i a, R i a b) := by
  simpa using (each (R := fun i a b => ¬ R i a b) h g.neg).neg

omit [Inhabited A] in
theorem search {R : I → A → B → Prop} (h : Checks ix (fun i (z : A × B) => R i z.1 z.2))
    (total : ∀ i a, ∃ b, R i a b) : ∃ f, Uniform ix f ∧ ∀ i a, R i a (f i a) := by
  obtain ⟨_,⟨g,hg,e⟩,spec⟩ := h
  let p := fun z : P × A => fun n : ℕ => g (z.1,z.2,unpack n)
  have hp : Partrec₂ p := hg.comp ((Computable.fst.comp .fst).pair
    ((Computable.snd.comp .fst).pair (unpack_pr.to_comp.comp .snd)))
  have dom (i : I) (a : A) : (Nat.rfind (p (ix i,a))).Dom := by
    obtain ⟨w,hw⟩ := total i a
    apply Nat.rfind_dom.mpr
    refine ⟨Encodable.encode w,?_,fun {_} _ => ?_⟩
    · simp [p,e,spec,hw]
    · simp [p,e]
  choose n hn using fun i a => Part.dom_iff_mem.mp (dom i a)
  have u : Uniform ix n := ⟨_,Partrec.rfind hp,fun i a => Part.eq_some_iff.mpr (hn i a)⟩
  refine ⟨_,Uniform.apply₁ unpack_pr.to_comp u,fun i a => ?_⟩
  have t := Nat.rfind_spec (hn i a)
  simpa [p,e,spec,eq_comm] using t

end Checks
end LIS
