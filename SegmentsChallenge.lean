module
public import Mathlib.Computability.TuringDegree
public import Mathlib.Order.LatticeIntervals

/-!
# Two initial segment theorems for the Turing degrees

A bounded upper semilattice has a least element, a greatest element and
all binary joins. We ask when its entire order occurs below a single
Turing degree. The endpoint must lie strictly below a specified bound.
At the first jump we allow a Σ₃ presentation. At any bound x at least
the second jump we allow a Σ₂(x) presentation.

Reals are total functions on the natural numbers. The graph of a real
and the real compute each other, so these are the usual Turing degrees.
The interval includes both endpoints. Order isomorphisms preserve joins
and the two bounds since these are characterized by the order.
-/

@[expose] public section
set_option autoImplicit false
namespace Segments

/-- A total oracle in Mathlib's space of partial functions. -/
def oracle (X : ℕ → ℕ) : ℕ →. ℕ := fun i => Part.some (X i)

/-- The suborder of the Turing quotient represented by total oracles. -/
abbrev Degrees := Set.range (fun X : ℕ → ℕ => toAntisymmetrization TuringReducible (oracle X))

/-- The degree of X under mutual Turing reducibility. -/
def deg (X : ℕ → ℕ) : Degrees :=
  ⟨toAntisymmetrization TuringReducible (oracle X), X, rfl⟩

/-- A predicate is c.e. in X if it is the domain of an X-recursive partial function. -/
def CE (X : ℕ → ℕ) (P : ℕ → Prop) : Prop :=
  ∃ f : ℕ →. ℕ, Nat.RecursiveIn {oracle X} f ∧ ∀ i, P i ↔ (f i).Dom

/-- A universal oracle halting set, coded with zero for membership.
Its columns include every relatively c.e. predicate. -/
def IsJump (J : (ℕ → ℕ) → ℕ → ℕ) : Prop :=
  ∀ X, (∀ i, J X i = 0 ∨ J X i = 1) ∧ CE X (fun i => J X i = 0) ∧
    ∀ P, CE X P → ∃ e, ∀ i, P i ↔ J X (Nat.pair e i) = 0

/-- A preorder c.e. in Y and a Y-computable join on names.
The surjection may repeat elements. Mutual comparison of names
is exactly equality of their values in L. -/
def Presented (Y : ℕ → ℕ) (L : Type) [SemilatticeSup L] : Prop :=
  ∃ (v : ℕ → L) (j : ℕ → ℕ → ℕ), Function.Surjective v ∧
    (∀ a b, v (j a b) = v a ⊔ v b) ∧
    CE Y (fun i => v i.unpair.1 ≤ v i.unpair.2) ∧
    Nat.RecursiveIn {oracle Y} (oracle (fun i => j i.unpair.1 i.unpair.2))

/-- The universal jump specification is inhabited. -/
theorem jump_exists : ∃ J, IsJump J := by
  sorry

/-- Every Σ₃-presentable bounded upper semilattice occurs strictly below 0′. -/
theorem below_first_jump {L : Type} [SemilatticeSup L] [BoundedOrder L]
    (J : (ℕ → ℕ) → ℕ → ℕ) (hj : IsJump J)
    (p : Presented (J (J (fun _ => 0))) L) :
    ∃ g : Degrees, g < deg (J (fun _ => 0)) ∧ Nonempty (L ≃o Set.Iic g) := by
  sorry

/-- For x ≥ 0″ every Σ₂(x)-presentable bounded upper semilattice
occurs strictly below x. Here X is any representative of x. -/
theorem below_prescribed_degree {L : Type} [SemilatticeSup L] [BoundedOrder L]
    (J : (ℕ → ℕ) → ℕ → ℕ) (hj : IsJump J) (X : ℕ → ℕ)
    (low : deg (J (J (fun _ => 0))) ≤ deg X) (p : Presented (J X) L) :
    ∃ g : Degrees, g < deg X ∧ Nonempty (L ≃o Set.Iic g) := by
  sorry

end Segments
