module
public import LatticeInitialSegments.ParentEvidence

/-! Meaning of the two interruptions. The question stems have enough
slack that a fixed copy of the original product fits inside the delayed
cone. Its empty word maps to the very word authorized by the parent. -/
@[expose] public section
namespace LIS.Full

/-- Pull evidence back to a fixed cone, keeping all earlier witnesses. -/
def Evidence.above (E : Evidence) (r : Word) : Evidence where
  holds x z a := E.holds (r ++ x) z a
  mono := fun _ _ _ _ p h => E.mono ((List.prefix_append_right_inj r).mpr p) h

variable {L : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  {d : ℕ} {P : Code.Presentation L d} {k : L} {E : Evidence} {r : Word}

/-- Ordinary product inputs fit the delay used by the question. -/
theorem Tail.of_legal {x : Word} (hx : (product P).Legal x) {m h : ℕ} (b : h ≤ m) :
    Tail P m h x := by
  intro i hi
  have small : x.getD i 0 < Code.size (P.seq i) := (product P).legal hx i hi
  exact lt_of_lt_of_le small (P.grows (by dsimp; omega))

/-- No extra parent call is needed to enter the copy. -/
noncomputable def cone (P : Code.Presentation L d) (r : Word) (hr : (product P).Legal r) :
    Tree (product P) (product P) (Map.ident L) :=
  ((product P).prepend r hr).comp
    (((product P).shift r.length).narrow (product P) rfl
      (fun i => P.grows (Nat.le_add_left i r.length)))

theorem cone_node (hr : (product P).Legal r) (x : Word) : (cone P r hr).node x = r ++ x := rfl

/-- At a rank drop the new promise holds on the entire fixed copy. It
does not require a total parent, or a total functional. -/
theorem Reason.restart (a : Reason P E k r) :
    (∃ l < k, Respects P [] l (E.above r)) ∨
      ∃ z, ∀ x, (product P).Legal x → ∀ v, ¬ (E.above r).holds x z v := by
  rcases a with ⟨l,lt,b,no⟩|⟨h,_,b,z,no⟩
  · exact .inl ⟨l,lt,fun _ _ hx hy _ _ eq =>
      no (Tail.of_legal hx b) (Tail.of_legal hy b) eq⟩
  · exact .inr ⟨z,fun x hx => no x (Tail.of_legal hx b)⟩

variable {M : Type} [Lattice M] [BoundedOrder M] {D : Space M} {φ : Map M L}
  {T : Tree (product P) D φ} {Ψ : Functional}

theorem Evidence.Realizes.above (a : E.Realizes T Ψ) (hr : (product P).Legal r) :
    (E.above r).Realizes (T.comp (cone P r hr)) Ψ := by
  intro x z v hx
  exact a ((cone P r hr).legal hx)

/-- On a surviving parent the negative answer either supplies the promise
for a fresh attempt or forces divergence on every branch of the fixed copy. -/
theorem Reason.outcome (a : Reason P E k r) (hr : (product P).Legal r)
    (real : E.Realizes T Ψ) :
    (∃ l < k, (T.comp (cone P r hr)).NoConflict Ψ l) ∨
      ∃ z, ∀ X, (T.comp (cone P r hr)).Branch X → ∀ n, Ψ.eval (z,initial X n) = none := by
  have v := real.above hr
  rcases a.restart with ⟨l,lt,ns⟩|⟨z,no⟩
  · refine .inl ⟨l,lt,?_⟩
    intro n x y hx hy eq clash
    have lx := (product P).legal_of_mem hx
    have ly := (product P).legal_of_mem hy
    exact ns lx ly List.nil_prefix List.nil_prefix eq ((v.clash lx ly).mpr clash)
  · refine .inr ⟨z,?_⟩
    intro X branch n
    obtain ⟨x,hx,pre⟩ := Tree.branch_longer _ branch n
    cases e : Ψ.eval (z,initial X n) with
    | none => rfl
    | some i => exact (no x hx i ((v hx).mpr (Ψ.persists pre e))).elim

end LIS.Full
