module
public import LatticeInitialSegments.Trees

/-! Identity and composition of level trees (Lemma 3.4(ii)). -/
@[expose] public section
namespace LIS
variable {L M N : Type} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]
  [Lattice N] [BoundedOrder N]

def Map.ident (L : Type) [Lattice L] [BoundedOrder L] : Map L L :=
  ⟨id,rfl,rfl,fun _ _ => rfl⟩

def Map.comp (ψ : Map M N) (φ : Map L M) : Map L N where
  toFun := ψ.toFun ∘ φ.toFun
  zero := by simp [φ.zero,ψ.zero]
  one := by simp [φ.one,ψ.one]
  join := by simp [φ.join,ψ.join]

namespace Tree
variable {S : Space M} {D : Space L} {A : Space N} {φ : Map L M} {ψ : Map M N}

def ident (D : Space L) : Tree D D (Map.ident L) where
  node := id
  computable := Computable.id
  legal := by
    intro n x hx
    change x ∈ D.level x.length
    rwa [D.length_of_mem hx]
  order := fun _ _ => Iff.rfl
  lengths := fun h g => (D.length_of_mem h).trans (D.length_of_mem g).symm
  transfer := fun _ {_ _ _} _ _ => Iff.rfl

@[simp] theorem ident_image (X : RealSeq) : (ident D).image X = X :=
  funext fun n => initial_get X (Nat.lt_succ_self n)

variable (T : Tree S D φ) (U : Tree A S ψ)

theorem at_height {n : ℕ} {x : Word} (h : x ∈ S.level n) :
    T.node x ∈ D.level (T.height n) := by
  rw [← T.height_eq h]
  exact T.legal h

def comp : Tree A D (ψ.comp φ) where
  node := T.node ∘ U.node
  computable := T.computable.comp U.computable
  legal := fun h => T.legal (U.legal h)
  order := fun h g => (T.order (U.legal h) (U.legal g)).trans (U.order h g)
  lengths := fun h g => T.lengths (U.at_height h) (U.at_height g)
  transfer := fun k {_ _ _} h g => (T.transfer k (U.at_height h) (U.at_height g)).trans
    (U.transfer (φ.toFun k) h g)

theorem comp_height (n : ℕ) : (T.comp U).height n = T.height (U.height n) :=
  T.height_eq (U.at_height (A.zero_mem n))

theorem comp_image {X : RealSeq} (h : A.Path X) :
    (T.comp U).image X = T.image (U.image X) := by
  funext i
  have e : initial ((T.comp U).image X) ((T.comp U).height (i+1)) =
      initial (T.image (U.image X)) ((T.comp U).height (i+1)) := by
    rw [(T.comp U).image_initial h,T.comp_height,T.image_initial (U.image_path h),
      U.image_initial h]
    rfl
  have b : i < (T.comp U).height (i+1) := (T.comp U).growth _
  simpa only [initial_get _ b] using congrArg (fun w : Word => w.getD i 0) e

end Tree
end LIS
