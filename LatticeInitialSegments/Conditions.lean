module
public import LatticeInitialSegments.DirectLimit
public import LatticeInitialSegments.PacedSwitch
public import LatticeInitialSegments.Compiler

/-! A condition records the composite tree down to level zero. Refinement
retains a factor tree and the actual map of the guess diagram. -/
@[expose] public section
namespace LIS

namespace Tree
variable {L M : Type} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]
  {S : Space L} {D : Space M} {φ : Map M L} (T : Tree S D φ)

def relabel (ψ : Map M L) (h : ∀ k, φ.toFun k = ψ.toFun k) : Tree S D ψ where
  node := T.node
  computable := T.computable
  legal := T.legal
  order := T.order
  lengths := T.lengths
  transfer := by intro k n x y hx hy; rw [← h]; exact T.transfer _ hx hy

theorem root_prefix {x : Word} (hx : S.Legal x) : T.node [] <+: T.node x :=
  (T.order (S.zero_mem 0) hx).mpr List.nil_prefix

theorem root_lt {x : Word} (hx : S.Legal x) (ne : x ≠ []) :
    (T.node []).length < (T.node x).length := by
  by_contra bad
  have eq := (T.root_prefix hx).eq_of_length_le (le_of_not_gt bad)
  have h := (T.order hx (S.zero_mem 0)).mp (by rw [← eq]; exact List.prefix_refl _)
  exact ne (h.eq_of_length_le (Nat.zero_le _))

theorem injective_on {x y : Word} (hx : S.Legal x) (hy : S.Legal y)
    (eq : T.node x = T.node y) : x = y := by
  have f := (T.order hx hy).mp (by rw [eq])
  have g := (T.order hy hx).mp (by rw [eq])
  exact f.eq_of_length_le g.length_le

end Tree

namespace Guess
noncomputable abbrev alphabet (o : Node) (c : Schedule) := (table o).alphabet c
noncomputable abbrev base := alphabet [] Schedule.standard

structure Condition where
  o : Node
  c : Schedule
  tree : Tree (alphabet o c) base (Stage.transition List.nil_prefix)

namespace Condition
noncomputable abbrev src (E : Condition) := alphabet E.o E.c
def root (E : Condition) := E.tree.node []

def Refines (E F : Condition) : Prop :=
  ∃ (h : E.o <+: F.o) (Q : Tree F.src E.src (Stage.transition h)),
    ∀ x, F.tree.node x = E.tree.node (Q.node x)

variable {E F G : Condition}

theorem move_self {o : Node} (h : o <+: o) (a : Stage o) : Stage.move h a = a :=
  Stage.of_rep a

theorem refl (E : Condition) : E.Refines E :=
  ⟨List.prefix_refl _,(Tree.ident E.src).relabel _ (fun a => (move_self (List.prefix_refl _) a).symm),fun _ => rfl⟩

theorem Refines.trans (h : E.Refines F) (g : F.Refines G) : E.Refines G := by
  obtain ⟨p,Q,e⟩ := h
  obtain ⟨q,U,f⟩ := g
  exact ⟨p.trans q,(Q.comp U).relabel _ (Stage.move_trans p q),fun x =>
    (f x).trans (e _)⟩

theorem Refines.preimage (h : E.Refines F) : ∃! x, E.src.Legal x ∧ E.tree.node x = F.root := by
  obtain ⟨p,Q,e⟩ := h
  have l : E.src.Legal (Q.node []) := Q.legal (F.src.zero_mem 0)
  exact ⟨_,⟨l,(e []).symm⟩,fun _ g => E.tree.injective_on g.1 l (g.2.trans (e []))⟩

theorem Refines.roots (h : E.Refines F) : E.root <+: F.root := by
  obtain ⟨_,⟨hx,e⟩,_⟩ := h.preimage
  rw [← e]
  exact E.tree.root_prefix hx

noncomputable def start : Condition :=
  ⟨[],Schedule.standard,(Tree.ident base).relabel _ (fun a => (move_self (List.prefix_refl _) a).symm)⟩

theorem start_refines (E : Condition) : start.Refines E := ⟨List.nil_prefix,E.tree,fun _ => rfl⟩

noncomputable def restrict (E : Condition) (x : Word) (hx : E.src.Legal x) (d : ℕ := 0) :
    Condition :=
  ⟨E.o,E.c.after x.length d,E.tree.comp ((table E.o).restriction E.c x hx d)⟩

theorem restrict_refines (E : Condition) (x : Word) (hx : E.src.Legal x) (d : ℕ) :
    E.Refines (E.restrict x hx d) :=
  ⟨List.prefix_refl _,((table E.o).restriction E.c x hx d).relabel _
    (fun a => (move_self (List.prefix_refl _) a).symm),fun _ => rfl⟩

theorem restrict_root (E : Condition) (x : Word) (hx : E.src.Legal x) (d : ℕ) :
    (E.restrict x hx d).root = E.tree.node x := by
  change E.tree.node (x ++ []) = _
  rw [List.append_nil]

noncomputable def switch (E : Condition) (b : Bool) : Condition :=
  let h : E.o <+: E.o ++ [b] := List.prefix_append _ _
  let A := table E.o
  let B := table (E.o ++ [b])
  let φ := Stage.transition h
  ⟨E.o ++ [b],Code.nextSchedule A B φ E.c,
    (E.tree.comp (Code.switchTree A B φ E.c)).relabel _ (Stage.move_trans List.nil_prefix h)⟩

theorem switch_refines (E : Condition) (b : Bool) : E.Refines (E.switch b) :=
  ⟨List.prefix_append _ _,Code.switchTree (table E.o) (table (E.o ++ [b]))
    (Stage.transition (List.prefix_append _ _)) E.c,fun _ => rfl⟩

/-- Recover the committed word at the injured level and switch above it. -/
theorem repair (h : E.Refines F) :
    ∃ G : Condition, G.o = E.o ++ [false] ∧ E.Refines G ∧ F.root <+: G.root := by
  obtain ⟨x,⟨hx,e⟩,_⟩ := h.preimage
  have g := (E.restrict x hx 0).switch_refines false
  refine ⟨_,rfl,(E.restrict_refines x hx 0).trans g,?_⟩
  simpa only [restrict_root,e] using g.roots

theorem lengthen (E : Condition) :
    ∃ F : Condition, F.o = E.o ∧ E.Refines F ∧ E.root.length < F.root.length := by
  have hx : E.src.Legal [0] := E.src.legal_of_mem (E.src.zero_mem 1)
  refine ⟨E.restrict _ hx 0,rfl,E.restrict_refines _ hx 0,?_⟩
  rw [restrict_root]
  exact E.tree.root_lt hx (by simp)

end Condition
end Guess
end LIS
