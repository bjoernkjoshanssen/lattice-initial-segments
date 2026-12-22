module
public import LatticeInitialSegments.StringInterpolation

/-! Totality on a tree supplies a common convergence suffix for any
finite family on one level. -/
@[expose] public section
namespace LIS
variable {L M : Type} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]
  {S : Space L} {D : Space M} {φ : Map M L}

namespace Tree
variable (U : Tree S D φ) (Ψ : Functional)

def Total := ∀ x, S.Legal x → ∀ y, ∃ z, S.Legal (x ++ z) ∧
  Ψ.eval (y,U.node (x ++ z)) ≠ none

theorem persists {x z : Word} (hx : S.Legal x) (hz : S.Legal (x ++ z)) {y : ℕ}
    (h : Ψ.eval (y,U.node x) ≠ none) :
    Ψ.eval (y,U.node (x ++ z)) = Ψ.eval (y,U.node x) := by
  cases e : Ψ.eval (y,U.node x) with
  | none => exact (h e).elim
  | some a => exact Ψ.persists ((U.order hx hz).mpr (List.prefix_append _ _)) e

theorem commonSuffix (ht : U.Total Ψ) (y n : ℕ) (xs : List Word)
    (h : ∀ x ∈ xs, S.Legal x ∧ x.length = n) :
    ∃ z, (∀ x : Word, S.Legal x → x.length = n → S.Legal (x ++ z)) ∧
      ∀ x ∈ xs, Ψ.eval (y,U.node (x ++ z)) ≠ none := by
  induction xs with
  | nil => exact ⟨[],by simp; exact fun _ hx _ => hx⟩
  | cons x xs ih =>
    obtain ⟨hx,lx⟩ := h x List.mem_cons_self
    obtain ⟨v,hv,g⟩ := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    obtain ⟨u,hu,e⟩ := ht _ (hv x hx lx) y
    rw [List.append_assoc] at hu e
    have all (w : Word) (hw : S.Legal w) (lw : w.length = n) :=
      S.replace_stem hu hw (lx.trans lw.symm)
    refine ⟨v ++ u,all,?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact e
    obtain ⟨a,b⟩ := h w (List.mem_cons_of_mem _ hw)
    have good := all w a b
    rw [← List.append_assoc] at good ⊢
    rw [U.persists Ψ (hv w a b) good (g w hw)]
    exact g w hw

end Tree

namespace Code.Presentation
variable [Finite L] [Nontrivial L] {d : ℕ} {P : Presentation L d} {c : Schedule}
  {T : Tree (P.alphabet c) D φ} {Ψ : Functional} {r : Cut}

noncomputable abbrev subtree (T : Tree (P.alphabet c) D φ) (r : Cut) (hr : (P.alphabet c).Legal r.1) :=
  T.comp (P.restriction c _ hr r.2)

theorem hereditary_total (h : Hereditary T Ψ) (hr : (P.alphabet c).Legal r.1) :
    (subtree T r hr).Total Ψ :=
  (hereditary_iff T Ψ).mp h _ _ (restricts T _ hr r.2)

theorem tail_fits (c : Schedule) (r : Cut) (s : Word) (x : Word) :
    (P.tailSpace c (descend r (s,1))).Legal x ↔
      P.Fits (fun i => (c.after r.1.length r.2).stage (s.length+i) - 1) x := by
  rw [Space.legal_iff]
  simp only [tailSpace,descend,Schedule.after,alphabet,space,Fits,List.length_append,
    Nat.add_assoc,Nat.sub_sub]

theorem room {s x : Word} (hs : (P.tailSpace c r).Legal s)
    (pos : 1 ≤ (c.after r.1.length r.2).stage s.length)
    (hx : P.Fits (fun i => (c.after r.1.length r.2).stage (s.length+i) - 1 + 1) x) :
    (P.tailSpace c r).Legal (s ++ x) := by
  apply Space.append_legal _ hs
  rw [Space.legal_iff]
  intro i hi
  have b := pos.trans ((c.after r.1.length r.2).mono (Nat.le_add_right _ i))
  have g := hx i hi
  simp only [Nat.sub_add_cancel b] at g
  exact g

theorem same_answer (hr : (P.alphabet c).Legal r.1) {k : L} (hk : k ∈ K T Ψ r)
    {x z : Word} (hx : (P.tailSpace c r).Legal x) (hz : (P.tailSpace c r).Legal z)
    (e : P.unionTable.project k x = P.unionTable.project k z) {y : ℕ}
    (a : Ψ.eval (y,(subtree T r hr).node x) ≠ none)
    (b : Ψ.eval (y,(subtree T r hr).node z) ≠ none) :
    Ψ.eval (y,(subtree T r hr).node x) = Ψ.eval (y,(subtree T r hr).node z) :=
  by_contra fun ne => hk (x,z,y) ⟨hx,hz,e,a,b,ne⟩

end Code.Presentation
end LIS
