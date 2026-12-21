module
public import LatticeInitialSegments.Table
public import Mathlib.Order.Hom.Basic

/-! Recovering the congruence lattice from the global interpolation properties.
The alphabet may be infinite. Only the indexing lattice must be finite. -/

@[expose] public section
namespace LIS.Table
variable {L A : Type} [Lattice L] [BoundedOrder L]

def Endo (T : Table L A) (f : A → A) : Prop :=
  ∀ k x y, T.rel k x y → T.rel k (f x) (f y)

/-- Congruences of the unary algebra with all table endomorphisms as operations. -/
def Congruence (T : Table L A) (R : A → A → Prop) : Prop :=
  Equivalence R ∧ ∀ f, T.Endo f → ∀ x y, R x y → R (f x) (f y)

theorem indexed (T : Table L A) (k : L) : T.Congruence (T.rel k) :=
  ⟨T.laws.eqv k, fun _ hf => hf k⟩

/-- A finite zigzag, allowing either orientation of each edge. -/
inductive Chain (E : A → A → Prop) (x : A) : A → Prop
  | start : Chain E x x
  | step {y z} : Chain E x y → (E y z ∨ E z y) → Chain E x z

theorem Chain.sound {E R : A → A → Prop} {x y : A} (c : Chain E x y)
    (h : Equivalence R) (e : ∀ a b, E a b → R a b) : R x y := by
  induction c with
  | start => exact h.refl _
  | step _ edge ih =>
    exact h.trans ih (edge.elim (e _ _) (fun g => h.symm (e _ _ g)))

def Meets (T : Table L A) : Prop :=
  ∀ k l x y, T.rel (k ⊓ l) x y →
    Chain (fun a b => T.rel k a b ∨ T.rel l a b) x y

def Homogeneous (T : Table L A) : Prop :=
  ∀ p q u v, (∀ k, T.rel k p q → T.rel k u v) →
    Chain (fun a b => ∃ f, T.Endo f ∧ f p = a ∧ f q = b) u v

omit [Lattice L] [BoundedOrder L] in
private theorem extremum [Finite L] (P : L → Prop) (z : L) (hz : P z)
    (r : L → L → Prop) (tr : ∀ a b c, r a b → r b c → r a c)
    (combine : ∀ a b, P a → P b → ∃ c, P c ∧ r a c ∧ r b c) :
    ∃ c, P c ∧ ∀ a, P a → r a c := by
  classical
  let _ := Fintype.ofFinite L
  suffices ∀ s : Finset L, ∃ c, P c ∧ ∀ a ∈ s, P a → r a c by
    obtain ⟨c,h,g⟩ := this Finset.univ
    exact ⟨c,h,fun a => g a (Finset.mem_univ a)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨z,hz,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨b,hb,g⟩ := ih
    by_cases ha : P a
    · obtain ⟨c,hc,ac,bc⟩ := combine a b ha hb
      refine ⟨c,hc,?_⟩
      intro x hx px
      rcases Finset.mem_insert.mp hx with rfl|mem
      · exact ac
      · exact tr _ _ _ (g x mem px) bc
    · refine ⟨b,hb,?_⟩
      intro x hx px
      rcases Finset.mem_insert.mp hx with rfl|mem
      · exact (ha px).elim
      · exact g _ mem px

/-- The agreement label used in the splitting argument of Lemma 3.15. -/
theorem agreement [Finite L] (T : Table L A) (x y : A) :
    ∃ m, ∀ k, T.rel k x y ↔ k ≤ m := by
  obtain ⟨m,hm,h⟩ := extremum (fun k => T.rel k x y) ⊥ (T.laws.zero x y)
    (· ≤ ·) (fun _ _ _ => le_trans)
    (fun a b ha hb => ⟨a ⊔ b, (T.laws.join _ _ _ _).mpr ⟨ha,hb⟩,
      le_sup_left, le_sup_right⟩)
  exact ⟨m,fun k => ⟨h k,fun e => T.antitone e hm⟩⟩

/-- Homogeneity makes each congruence containing a pair contain its entire
agreement relation. Meet interpolation then combines these relations. -/
theorem congruence_iff [Finite L] (T : Table L A) (mt : T.Meets)
    (hom : T.Homogeneous) (R : A → A → Prop) :
    T.Congruence R ↔ ∃ k, T.rel k = R := by
  constructor
  · intro h
    let P := fun k => ∀ x y, T.rel k x y → R x y
    have top : P ⊤ := by
      intro x y e
      rw [(T.laws.one x y).mp e]
      exact h.1.refl _
    have meet : ∀ a b, P a → P b → P (a ⊓ b) := by
      intro a b ha hb x y e
      exact (mt _ _ _ _ e).sound h.1 (fun u v d => d.elim (ha u v) (hb u v))
    obtain ⟨k,hk,least⟩ := extremum P ⊤ top (· ≥ ·) (fun _ _ _ => ge_trans)
      (fun a b ha hb => ⟨a ⊓ b, meet a b ha hb, inf_le_left, inf_le_right⟩)
    refine ⟨k,?_⟩
    funext x y
    apply propext
    refine ⟨hk x y, fun e => ?_⟩
    obtain ⟨m,hm⟩ := T.agreement x y
    apply (hm k).mpr
    apply least m
    intro u v d
    apply (hom x y u v (fun j g => T.antitone ((hm j).mp g) d)).sound h.1
    rintro _ _ ⟨f,hf,rfl,rfl⟩
    exact h.2 f hf x y e
  · rintro ⟨k,rfl⟩
    exact T.indexed k


/-- Under differentiation, the description is an order anti-isomorphism.
The subtype carries the pointwise order, i.e. inclusion of relations. -/
noncomputable def congruenceOrderIso [Finite L] (T : Table L A)
    (sep : T.Separates) (mt : T.Meets) (hom : T.Homogeneous) :
    Lᵒᵈ ≃o {R : A → A → Prop // T.Congruence R} := by
  let f : Lᵒᵈ → {R : A → A → Prop // T.Congruence R} :=
    fun k => ⟨T.rel (OrderDual.ofDual k), T.indexed _⟩
  have ord : ∀ i j, f i ≤ f j ↔ i ≤ j := by
    intro i j
    exact (T.order_iff sep (OrderDual.ofDual j) (OrderDual.ofDual i)).symm
  have bij : Function.Bijective f := by
    constructor
    · intro i j e
      exact le_antisymm ((ord i j).mp e.le) ((ord j i).mp e.ge)
    · rintro ⟨R,h⟩
      obtain ⟨k,hk⟩ := (T.congruence_iff mt hom R).mp h
      exact ⟨OrderDual.toDual k, Subtype.ext hk⟩
  exact ⟨Equiv.ofBijective f bij, fun {i j} => ord i j⟩

end LIS.Table
