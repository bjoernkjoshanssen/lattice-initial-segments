module
public import LatticeInitialSegments.Composition

/-! Restricting a recursive level tree to a stem and smaller subsequent
alphabets. The branch inclusion is witnessed by prepending the stem. -/
@[expose] public section
namespace LIS
variable {L M : Type} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]

namespace Space
variable (S : Space L)

def Legal (x : Word) := x ∈ S.level x.length

theorem legal_iff (x : Word) :
    S.Legal x ↔ ∀ i < x.length, x.getD i 0 < S.width i := by
  refine ⟨fun h => S.legal h,?_⟩
  intro h
  let X := fun i => x.getD i 0
  have path : S.Path X := by
    intro i
    by_cases e : i < x.length
    · exact h i e
    · simpa [X,List.getD,List.getElem?_eq_none (le_of_not_gt e)] using S.positive i
  have eq : initial X x.length = x := by
    apply List.ext_getElem (by simp)
    intro i _ hi
    simp [initial,X,List.getD,hi]
  have g := S.mem_level path x.length
  rw [eq] at g
  exact g

theorem legal_of_mem {n : ℕ} {x : Word} (h : x ∈ S.level n) : S.Legal x := by
  unfold Legal
  rwa [S.length_of_mem h]

theorem replace_stem {x y z : Word} (h : S.Legal (x ++ z)) (g : S.Legal y)
    (e : x.length = y.length) : S.Legal (y ++ z) := by
  rw [legal_iff] at *
  intro i hi
  by_cases b : i < y.length
  · simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_left b] using g i b
  · have h' := h i (by simpa only [List.length_append,e] using hi)
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append,e,b,↓reduceIte] at h' ⊢
    exact h'

def shift (n : ℕ) : Space L where
  tab := S.tab
  width i := S.width (n+i)
  positive _ := S.positive _
  width_comp := S.width_comp.comp (Primrec.nat_add.to_comp.comp (.const n) .id)
  project_comp := S.project_comp

theorem append_legal {x y : Word} (hx : S.Legal x)
    (hy : (S.shift x.length).Legal y) : S.Legal (x ++ y) := by
  rw [legal_iff] at *
  intro i hi
  by_cases b : i < x.length
  · simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_left b] using hx i b
  · rw [List.length_append] at hi
    have h := hy (i-x.length) (by omega)
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_right (le_of_not_gt b),
      shift,Nat.add_sub_of_le (le_of_not_gt b)] using h

def prepend (x : Word) (hx : S.Legal x) :
    Tree (S.shift x.length) S (Map.ident L) where
  node y := x ++ y
  computable := Computable.list_append.comp (.const x) .id
  legal := fun h => S.append_legal hx ((S.shift _).legal_of_mem h)
  order := fun _ _ => List.prefix_append_right_inj x
  lengths := by
    intro n a b ha hb
    simp only [List.length_append,(S.shift _).length_of_mem ha,(S.shift _).length_of_mem hb]
  transfer := by
    intro k n a b ha hb
    simp [Table.project,shift,Map.ident]

def narrow (A : Space L) (same : A.tab = S.tab) (le : ∀ i, A.width i ≤ S.width i) :
    Tree A S (Map.ident L) where
  node := id
  computable := Computable.id
  legal := by
    intro n x hx
    apply (S.legal_iff x).mpr
    intro i hi
    exact lt_of_lt_of_le ((A.legal_iff x).mp (A.legal_of_mem hx) i hi) (le i)
  order := fun _ _ => Iff.rfl
  lengths := fun h g => (A.length_of_mem h).trans (A.length_of_mem g).symm
  transfer := by intro k n x y h g; simp [same,Map.ident]

end Space

namespace Tree
variable {S : Space M} {D : Space L} {φ : Map L M} (T : Tree S D φ)

def Branch (Y : RealSeq) := ∃ X, S.Path X ∧ T.image X = Y

theorem comp_subset {N : Type} [Lattice N] [BoundedOrder N] {A : Space N}
    {ψ : Map M N} (U : Tree A S ψ) {Y : RealSeq} (h : (T.comp U).Branch Y) :
    T.Branch Y := by
  obtain ⟨X,hX,rfl⟩ := h
  exact ⟨_,U.image_path hX,(T.comp_image U hX).symm⟩

def extend (x : Word) (hx : S.Legal x) : Tree (S.shift x.length) D φ :=
  T.comp (S.prepend x hx)

theorem extend_subset {x : Word} (hx : S.Legal x) {Y : RealSeq}
    (h : (T.extend x hx).Branch Y) : T.Branch Y :=
  T.comp_subset (S.prepend x hx) h

theorem branch_root {Y : RealSeq} (h : T.Branch Y) :
    initial Y (T.node []).length = T.node [] := by
  obtain ⟨X,hX,rfl⟩ := h
  exact T.image_initial hX 0

theorem extend_root {x : Word} (hx : S.Legal x) {Y : RealSeq}
    (h : (T.extend x hx).Branch Y) : initial Y (T.node x).length = T.node x := by
  simpa [extend,comp,Space.prepend] using (T.extend x hx).branch_root h

theorem branch_longer {Y : RealSeq} (h : T.Branch Y) (m : ℕ) :
    ∃ x, S.Legal x ∧ initial Y m <+: T.node x := by
  obtain ⟨X,hX,rfl⟩ := h
  refine ⟨initial X m,S.legal_of_mem (S.mem_level hX m),?_⟩
  rw [← T.image_initial hX]
  exact initial_prefix _ (T.growth m)

end Tree
end LIS
