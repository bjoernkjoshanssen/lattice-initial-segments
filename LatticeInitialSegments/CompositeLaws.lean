module
public import LatticeInitialSegments.RowComposition

/-! Exact availability on a finite composite. All levels at or below the
requested one are present as soon as a single image at that level fits.
The labels of the two factors can belong to different lattices. -/
@[expose] public section
namespace LIS.Full
variable {L M N : Type} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]
  [Lattice N] [BoundedOrder N] {S : Space L} {A : Space M} {D : Space N}
  {φ : Map M L} {ψ : Map N M} {a b : List Rows} {n : ℕ} {x : Word}

namespace GoodRows

theorem height_eq (g : GoodRows S A φ b) (h : n < b.length) (hx : x ∈ S.level n) :
    (read b x).length = demand b n := g.lengths h hx (S.zero_mem n)

theorem at_height (g : GoodRows S A φ b) (h : n < b.length) (hx : x ∈ S.level n) :
    read b x ∈ A.level (demand b n) := by
  rw [← g.height_eq h hx]
  exact g.legal h hx

theorem available (g : GoodRows S A φ b) :
    n < (composeRows a b).length ↔ n < b.length ∧ demand b n < a.length := by
  rw [in_composite]
  exact ⟨fun ⟨u,v⟩ => ⟨u,v _ le_rfl⟩,fun ⟨u,v⟩ =>
    ⟨u,fun j le => (g.monotone_length u le (S.zero_mem j) (S.zero_mem n)).trans_lt v⟩⟩

theorem available_at (g : GoodRows S A φ b) (hx : S.Legal x) :
    x.length < (composeRows a b).length ↔
      x.length < b.length ∧ (read b x).length < a.length := by
  rw [g.available]
  exact and_congr_right fun h => by rw [g.height_eq h hx]

theorem read_comp (g : GoodRows S A φ b)
    (h : n < (composeRows a b).length) (hx : x ∈ S.level n) :
    read (composeRows a b) x = read a (read b x) := by
  have hb := (g.available.mp h).1
  have pos := g.growth hb hx
  have ht := g.height_eq hb hx
  have len := S.length_of_mem hx
  change lookup x ((composeRows a b).getD x.length []) =
    lookup (read b x) (a.getD (read b x).length [])
  rw [len,composite_row h,ht,← len]
  exact lookup_through _ _ _ (len.trans_le pos)

theorem demand_comp (outer : GoodRows A D ψ a) (g : GoodRows S A φ b)
    (h : n < (composeRows a b).length) :
    demand (composeRows a b) n = demand a (demand b n) := by
  unfold demand
  rw [g.read_comp h (S.zero_mem n)]
  obtain ⟨u,v⟩ := g.available.mp h
  exact outer.height_eq v (g.at_height u (S.zero_mem n))

theorem comp (outer : GoodRows A D ψ a) (inner : GoodRows S A φ b) :
    GoodRows S D (φ.comp ψ) (composeRows a b) := by
  constructor
  · intro j w h hw
    obtain ⟨u,v⟩ := inner.available.mp h
    rw [inner.read_comp h hw]
    exact outer.legal v (inner.at_height u hw)
  · intro m n x y h j hx hy
    obtain ⟨u,v⟩ := inner.available.mp h
    obtain ⟨r,s⟩ := inner.available.mp j
    rw [inner.read_comp h hx,inner.read_comp j hy]
    exact (outer.order v s (inner.at_height u hx) (inner.at_height r hy)).trans
      (inner.order u r hx hy)
  · intro m x y h hx hy
    obtain ⟨u,v⟩ := inner.available.mp h
    rw [inner.read_comp h hx,inner.read_comp h hy]
    exact outer.lengths v (inner.at_height u hx) (inner.at_height u hy)
  · intro k m x y h hx hy
    obtain ⟨u,v⟩ := inner.available.mp h
    rw [inner.read_comp h hx,inner.read_comp h hy]
    exact (outer.transfer k v (inner.at_height u hx) (inner.at_height u hy)).trans
      (inner.transfer (ψ.toFun k) u hx hy)

end GoodRows
end LIS.Full
