module
public import LatticeInitialSegments.Table

/-! A single finite extension accommodates all pullbacks on a fixed finite
alphabet. Its choice does not depend on the target lattice or homomorphism. -/
public section
namespace LIS.Table

variable {L A B C M : Type} [SemilatticeSup L] [BoundedOrder L]
  [SemilatticeSup M] [BoundedOrder M]

instance [Finite L] [Finite A] : Finite (Table L A) := by
  classical
  let _ := Fintype.ofFinite L
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite Prop
  exact Finite.of_injective rel (by rintro ⟨r,h⟩ ⟨s,g⟩ e; cases e; rfl)

@[expose] def Emb.comp {S : Table L A} {T : Table L B} {U : Table L C}
    (j : Emb T U) (i : Emb S T) : Emb S U where
  fn := j.fn ∘ i.fn
  inj := j.inj.comp i.inj
  exact_rel k x y := (j.exact_rel _ _ _).trans (i.exact_rel k x y)

variable [Nontrivial L]

def left (S : Table L A) (T : Table L B) : Emb S (S.sum T) :=
  ⟨Sum.inl, Sum.inl_injective, fun _ _ _ => Iff.rfl⟩

def right (S : Table L A) (T : Table L B) : Emb T (S.sum T) :=
  ⟨Sum.inr, Sum.inr_injective, fun _ _ _ => Iff.rfl⟩

theorem extendList [Finite A] [Finite B] (S : Table L A) (ts : List (Table L B)) :
    ∃ (C : Type) (_ : Finite C) (U : Table L C), Nonempty (Emb S U) ∧
      ∀ T ∈ ts, Nonempty (Emb T U) := by
  induction ts with
  | nil => exact ⟨A, inferInstance, S, ⟨⟨id, Function.injective_id, fun _ _ _ => Iff.rfl⟩⟩,
      by simp⟩
  | cons T ts ih =>
    obtain ⟨C, hC, U, ⟨i⟩, h⟩ := ih
    let _ := Fintype.ofFinite C
    let _ := Fintype.ofFinite B
    refine ⟨C ⊕ B, inferInstance, U.sum T, ⟨(left U T).comp i⟩, ?_⟩
    intro V hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact ⟨right _ _⟩
    · obtain ⟨j⟩ := h V hv
      exact ⟨(left U T).comp j⟩

/-- Finite universality, including tables that fail differentiation. -/
theorem universal [Finite L] [Finite A] (S : Table L A) (B : Type) [Finite B] :
    ∃ (C : Type) (_ : Finite C) (U : Table L C), Nonempty (Emb S U) ∧
      ∀ T : Table L B, Nonempty (Emb T U) := by
  classical
  let _ := Fintype.ofFinite (Table L B)
  obtain ⟨C, hC, U, i, h⟩ := S.extendList (Finset.univ (α := Table L B)).toList
  exact ⟨C, hC, U, i, fun T => h T (by simp)⟩

/-- The finite extension step for (T5′). Even the choice of M can be
made after U is fixed. -/
theorem finitePullbacks [Finite L] [Finite A] (S : Table L A) (B : Type) [Finite B] :
    ∃ (C : Type) (_ : Finite C) (U : Table L C), Nonempty (Emb S U) ∧
      ∀ (M : Type) [SemilatticeSup M] [BoundedOrder M] (φ : Map L M)
        (T : Table M B), Nonempty (Emb (T.pull φ) U) := by
  obtain ⟨C, hC, U, i, h⟩ := S.universal B
  exact ⟨C, hC, U, i, fun _ _ _ φ T => h (T.pull φ)⟩

end LIS.Table
