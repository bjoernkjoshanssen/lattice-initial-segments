module

public import Mathlib.Order.Lattice
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum

/-! Tables for bounded upper semilattices. Order separation is deliberately
separate from the equations so that pullbacks along quotients are allowed. -/

@[expose] public section
namespace LIS

variable {L M A B : Type} [SemilatticeSup L] [BoundedOrder L]
  [SemilatticeSup M] [BoundedOrder M]

structure Laws (r : L → A → A → Prop) : Prop where
  eqv : ∀ k, Equivalence (r k)
  zero : ∀ x y, r ⊥ x y
  one : ∀ x y, r ⊤ x y ↔ x = y
  join : ∀ k l x y, r (k ⊔ l) x y ↔ r k x y ∧ r l x y

structure Table (L A : Type) [SemilatticeSup L] [BoundedOrder L] where
  rel : L → A → A → Prop
  laws : Laws rel

structure Map (L M : Type) [SemilatticeSup L] [BoundedOrder L]
    [SemilatticeSup M] [BoundedOrder M] where
  toFun : L → M
  zero : toFun ⊥ = ⊥
  one : toFun ⊤ = ⊤
  join : ∀ k l, toFun (k ⊔ l) = toFun k ⊔ toFun l

namespace Table

def Separates (T : Table L A) : Prop :=
  ∀ k l : L, ¬ k ≤ l → ∃ x y, T.rel l x y ∧ ¬ T.rel k x y

theorem antitone (T : Table L A) {k l : L} (h : k ≤ l) {x y : A}
    (e : T.rel l x y) : T.rel k x y :=
  ((T.laws.join k l x y).mp (by rwa [sup_eq_right.mpr h])).1

theorem order_iff (T : Table L A) (s : T.Separates) (k l : L) :
    k ≤ l ↔ ∀ x y, T.rel l x y → T.rel k x y := by
  refine ⟨fun h _ _ => T.antitone h, fun h => ?_⟩
  by_contra bad
  obtain ⟨x,y,e,d⟩ := s k l bad
  exact d (h x y e)

def pull (T : Table M A) (φ : Map L M) : Table L A where
  rel k := T.rel (φ.toFun k)
  laws := {
    eqv := fun k => T.laws.eqv _
    zero := by simp only [φ.zero]; exact T.laws.zero
    one := by simp only [φ.one]; exact T.laws.one
    join := by intro k l x y; rw [φ.join]; exact T.laws.join _ _ _ _ }

structure Emb (S : Table L A) (T : Table L B) where
  fn : A → B
  inj : Function.Injective fn
  exact_rel : ∀ k x y, T.rel k (fn x) (fn y) ↔ S.rel k x y

theorem Emb.separates {S : Table L A} {T : Table L B} (i : Emb S T)
    (s : S.Separates) : T.Separates := by
  intro k l h
  obtain ⟨x,y,e,d⟩ := s k l h
  exact ⟨i.fn x, i.fn y, (i.exact_rel _ _ _).mpr e, fun r => d ((i.exact_rel _ _ _).mp r)⟩

/-- At nonzero levels, different components never agree. -/
def sumRel (S : Table L A) (T : Table L B) (k : L) : A ⊕ B → A ⊕ B → Prop
  | .inl x, .inl y => S.rel k x y
  | .inr x, .inr y => T.rel k x y
  | _, _ => k = ⊥

def sum [Nontrivial L] (S : Table L A) (T : Table L B) : Table L (A ⊕ B) where
  rel := sumRel S T
  laws := {
    eqv := by
      intro k
      constructor
      · rintro (x|x)
        · exact (S.laws.eqv k).refl x
        · exact (T.laws.eqv k).refl x
      · rintro (x|x) (y|y) h
        · exact (S.laws.eqv k).symm h
        · exact h
        · exact h
        · exact (T.laws.eqv k).symm h
      · rintro (x|x) (y|y) (z|z) h g <;> simp only [sumRel] at *
        · exact (S.laws.eqv k).trans h g
        · exact g
        · subst k; exact S.laws.zero _ _
        · exact h
        · exact h
        · subst k; exact T.laws.zero _ _
        · exact g
        · exact (T.laws.eqv k).trans h g
    zero := by rintro (x|x) (y|y) <;> simp [sumRel, S.laws.zero, T.laws.zero]
    one := by rintro (x|x) (y|y) <;> simp [sumRel, S.laws.one, T.laws.one]
    join := by
      rintro k l (x|x) (y|y) <;> simp [sumRel, S.laws.join, T.laws.join, sup_eq_bot_iff] }

/-- Collapse the principal filter of k, leaving every other point alone. -/
def seed (L : Type) [SemilatticeSup L] [BoundedOrder L] : Table L L where
  rel k x y := x = y ∨ k ≤ x ∧ k ≤ y
  laws := {
    eqv := by
      intro k
      constructor
      · exact fun x => Or.inl rfl
      · rintro x y (h|h)
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      · rintro x y z (rfl|h) g
        · exact g
        rcases g with rfl|g
        · exact Or.inr h
        · exact Or.inr ⟨h.1,g.2⟩
    zero := fun _ _ => Or.inr ⟨bot_le,bot_le⟩
    one := by
      intro x y
      refine ⟨fun h => h.elim id (fun p => ?_), Or.inl⟩
      exact (top_unique p.1).trans (top_unique p.2).symm
    join := by
      intro k l x y
      by_cases h : x = y
      · simp [h]
      · simp only [h, false_or, sup_le_iff]
        exact and_and_and_comm }

theorem seed_separates : (seed L).Separates := by
  intro k l h
  refine ⟨l, ⊤, Or.inr ⟨le_rfl,le_top⟩, ?_⟩
  rintro (e|p)
  · exact h (e.symm ▸ le_top : k ≤ l)
  · exact h p.1

end Table
end LIS
