module
public import LatticeInitialSegments.Restriction

/-! Different alphabet embeddings can be used at different positions.
Each position uses the same embedding in every word containing it. -/
@[expose] public section
namespace LIS

theorem mapIdx_comp {f : ℕ → ℕ → ℕ} (hf : Computable₂ f) :
    Computable (List.mapIdx f) := by
  let step := fun (xs : Word) (p : ℕ × Word) => p.2 ++ [f p.1 (xs.getD p.1 0)]
  have h : Computable₂ step := Computable.list_concat.comp (Computable.snd.comp .snd)
    (hf.comp (Computable.fst.comp .snd) ((Primrec.list_getD 0).to_comp.comp .fst (.comp .fst .snd)))
  refine (Computable.nat_rec Computable.list_length (.const []) h).of_eq ?_
  intro xs
  suffices ∀ n ≤ xs.length, Nat.rec ([] : Word) (fun i ys => step xs (i,ys)) n =
      (xs.take n).mapIdx f by simpa using this xs.length le_rfl
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    have e : n < xs.length := hn
    rw [List.take_succ_eq_append_getElem e,List.mapIdx_append]
    simp only [ih (by omega)]
    simp [step,List.getD,e,min_eq_left e.le]

variable {L M : Type} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]

structure Coordinate (S : Space M) (D : Space L) (φ : Map L M) where
  letter : ℕ → ℕ → ℕ
  comp : Computable₂ letter
  fits : ∀ i x, x < S.width i → letter i x < D.width i
  exact_rel : ∀ k i x y, x < S.width i → y < S.width i →
    (D.tab.rel k (letter i x) (letter i y) ↔ S.tab.rel (φ.toFun k) x y)

namespace Coordinate
variable {S : Space M} {D : Space L} {φ : Map L M} (E : Coordinate S D φ)

theorem injective {i x y : ℕ} (hx : x < S.width i) (hy : y < S.width i) :
    E.letter i x = E.letter i y ↔ x = y := by
  simpa only [φ.one,D.tab.laws.one,S.tab.laws.one] using E.exact_rel ⊤ i x y hx hy

theorem get {x : Word} {i : ℕ} (h : i < x.length) :
    (x.mapIdx E.letter).getD i 0 = E.letter i (x.getD i 0) := by
  simp [List.getD,h]

def tree : Tree S D φ where
  node := List.mapIdx E.letter
  computable := mapIdx_comp E.comp
  legal := by
    intro n x hx
    apply (D.legal_iff _).mpr
    intro i hi
    rw [List.length_mapIdx] at hi
    rw [E.get hi]
    exact E.fits _ _ ((S.legal_iff _).mp (S.legal_of_mem hx) i hi)
  order := by
    intro m n x y hx hy
    constructor
    · intro h
      obtain ⟨le,g⟩ := List.prefix_iff_getElem.mp h
      have b : x.length ≤ y.length := by simpa using le
      refine List.prefix_iff_getElem.mpr ⟨b,?_⟩
      intro i hi
      have hj := lt_of_lt_of_le hi b
      have ei : x[i] < S.width i := by
        simpa [List.getD,hi] using (S.legal_iff _).mp (S.legal_of_mem hx) i hi
      have ej : y[i] < S.width i := by
        simpa [List.getD,hj] using (S.legal_iff _).mp (S.legal_of_mem hy) i hj
      apply (E.injective ei ej).mp
      have ge := g i (by simpa using hi)
      rw [List.getElem_mapIdx,List.getElem_mapIdx] at ge
      exact ge
    · rintro ⟨z,rfl⟩
      rw [List.mapIdx_append]
      exact ⟨_,rfl⟩
  lengths := by
    intro n x y hx hy
    simp [S.length_of_mem hx,S.length_of_mem hy]
  transfer := by
    intro k n x y hx hy
    have ex := S.length_of_mem hx
    have ey := S.length_of_mem hy
    simp only [Table.project_eq,List.length_mapIdx,ex,ey,true_and]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    rw [E.get (by omega : i < x.length),E.get (by omega : i < y.length)]
    exact E.exact_rel k i _ _ (S.legal hx i hi) (S.legal hy i hi)

theorem image (X : RealSeq) : E.tree.image X = fun i => E.letter i (X i) := by
  funext i
  change ((initial X (i+1)).mapIdx E.letter).getD i 0 = _
  rw [E.get (by simp),initial_get _ (Nat.lt_succ_self i)]

end Coordinate
end LIS
