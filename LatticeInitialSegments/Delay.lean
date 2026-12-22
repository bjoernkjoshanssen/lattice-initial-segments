module
public import LatticeInitialSegments.Restriction

/-! Alphabet functions of Definition 3.1 and closure under delayed
extensions, as in Lemma 3.4(i). -/
@[expose] public section
namespace LIS

structure Schedule where
  stage : ℕ → ℕ
  comp : Computable stage
  mono : Monotone stage
  cofinal : ∀ k, ∃ i, k ≤ stage i

namespace Schedule

def standard : Schedule := ⟨id,Computable.id,monotone_id,fun k => ⟨k,le_rfl⟩⟩

def after (c : Schedule) (offset delay : ℕ) : Schedule where
  stage i := c.stage (offset+i) - delay
  comp := Primrec.nat_sub.to_comp.comp
    (c.comp.comp (Primrec.nat_add.to_comp.comp (.const offset) .id)) (.const delay)
  mono := fun _ _ h => Nat.sub_le_sub_right (c.mono (Nat.add_le_add_left h _)) _
  cofinal := by
    intro k
    obtain ⟨i,h⟩ := c.cofinal (k+delay)
    exact ⟨i,Nat.le_sub_of_add_le (h.trans (c.mono (Nat.le_add_left _ _)))⟩

theorem after_after (c : Schedule) (m s n t : ℕ) :
    (c.after m s).after n t = c.after (m+n) (s+t) := by
  have ext : ∀ x y : Schedule, x.stage = y.stage → x = y := by
    rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ rfl
    rfl
  apply ext
  funext i
  simp [after,Nat.add_assoc,Nat.sub_sub]

end Schedule

namespace Code.Presentation
variable {L : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  {d : ℕ} (P : Presentation L d)

noncomputable def alphabet (c : Schedule) := P.space c.stage c.comp

theorem reduced (c : Schedule) (m s i : ℕ) :
    (P.alphabet (c.after m s)).width i ≤ ((P.alphabet c).shift m).width i :=
  P.grows (Nat.sub_le _ _)

noncomputable def restriction (c : Schedule) (x : Word) (hx : (P.alphabet c).Legal x)
    (s : ℕ) : Tree (P.alphabet (c.after x.length s)) (P.alphabet c) (Map.ident L) :=
  ((P.alphabet c).prepend x hx).comp
    (((P.alphabet c).shift x.length).narrow (P.alphabet (c.after x.length s)) rfl (P.reduced c x.length s))

theorem restriction_node (c : Schedule) (x : Word) (hx : (P.alphabet c).Legal x)
    (s : ℕ) (y : Word) : (P.restriction c x hx s).node y = x ++ y := rfl

variable {M : Type} [Lattice M] [BoundedOrder M] {D : Space M} {φ : Map M L}

def Refines {c b : Schedule} (T : Tree (P.alphabet c) D φ) (U : Tree (P.alphabet b) D φ) :=
  ∃ (x : Word) (s : ℕ), (P.alphabet c).Legal x ∧ b = c.after x.length s ∧
    ∀ y, U.node y = T.node (x ++ y)

variable {P} {c b a : Schedule} {T : Tree (P.alphabet c) D φ}
  {U : Tree (P.alphabet b) D φ} {V : Tree (P.alphabet a) D φ}

theorem Refines.trans (h : P.Refines T U) (g : P.Refines U V) : P.Refines T V := by
  obtain ⟨x,s,hx,rfl,f⟩ := h
  obtain ⟨y,t,hy,rfl,j⟩ := g
  refine ⟨x ++ y,s+t,(P.restriction _ _ hx s).legal hy,?_,?_⟩
  · rw [Schedule.after_after,List.length_append]
  · intro z
    rw [j,f,List.append_assoc]

theorem Refines.subset (h : P.Refines T U) {Y : RealSeq} (g : U.Branch Y) : T.Branch Y := by
  obtain ⟨x,s,hx,rfl,f⟩ := h
  obtain ⟨X,hX,rfl⟩ := g
  apply T.comp_subset (P.restriction _ _ hx s)
  exact ⟨X,hX,funext fun i => by simp only [Tree.image,f]; rfl⟩

theorem restricts (T : Tree (P.alphabet c) D φ) (x : Word) (hx : (P.alphabet c).Legal x)
    (s : ℕ) : P.Refines T (T.comp (P.restriction c x hx s)) :=
  ⟨x,s,hx,rfl,fun _ => rfl⟩

end Code.Presentation
end LIS
