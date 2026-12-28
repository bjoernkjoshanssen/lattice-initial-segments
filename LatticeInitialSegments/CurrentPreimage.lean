module
public import LatticeInitialSegments.SwitchProgram

/-! Invert a physical commitment in a saved partial composite. The finite
tree laws concern legal inputs, so we enumerate just the published legal
levels. No search for an index of a total tree is necessary. -/
@[expose] public section
namespace LIS.Full

variable {L M : Type} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]
    {S : Space L} {D : Space M} {φ : Map M L}
    {x y w : Word} {l : List Rows} {b : RowLog}

theorem GoodRows.injective_on (g : GoodRows S D φ l) (hx : S.Legal x) (hy : S.Legal y)
    (bx : x.length < l.length) (by' : y.length < l.length)
    (e : read l x = read l y) : x = y := by
  have f := (g.order bx by' hx hy).mp (by rw [e])
  have r := (g.order by' bx hy hx).mp (by rw [e])
  exact f.eq_of_length_le r.length_le

/-- Images witnessed at different times can still be compared in a single
finite table, even when there will never be another publication. -/
theorem RowLog.Maps.order (g : b.Laws S D φ) (hx : S.Legal x) (hy : S.Legal y)
    {v : Word} (mx : b.Maps x w) (my : b.Maps y v) : w <+: v ↔ x <+: y := by
  obtain ⟨t,f,rfl⟩ := mx
  obtain ⟨s,le,h,rfl⟩ := my.later t
  rw [read_prefix (b.inc le) x f]
  exact (g s).order (f.trans_le (b.inc le).length_le) h hx hy

namespace Switch
open Guess

noncomputable def inputs (o : Node) (n : ℕ) :=
  ((List.range n).map (space o).level).flatten

theorem inputs_comp : Computable₂ inputs := by
  have u : Uniform (@id Node) (fun _ => List.range) := .fixed Primrec.list_range.to_comp
  obtain ⟨_,c,h⟩ := (levels.listMap.comp u)
  have h' : Computable (fun z : Node × ℕ => (List.range z.2).map (space z.1).level) :=
    c.of_eq_tot (fun z => Part.eq_some_iff.mp (h z.1 z.2))
  exact Primrec.list_flatten.to_comp.comp h'

theorem mem_inputs {o : Node} {n : ℕ} :
    x ∈ inputs o n ↔ (space o).Legal x ∧ x.length < n := by
  constructor
  · intro h
    obtain ⟨_,mem,hx⟩ := List.mem_flatten.mp h
    obtain ⟨m,lt,rfl⟩ := List.mem_map.mp mem
    exact ⟨(space o).legal_of_mem hx,by
      rw [(space o).length_of_mem hx]; exact List.mem_range.mp lt⟩
  · rintro ⟨hx,lt⟩
    exact List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨_,List.mem_range.mpr lt,rfl⟩,hx⟩

def findInput (z : List Word × List Rows × Word) :=
  z.1[z.1.findIdx (fun x => decide (read z.2.1 x = z.2.2))]?

theorem find_pr : Primrec findInput := by
  let T := List Word × List Rows × Word
  have p : Primrec₂ (fun z : T => fun x => decide (read z.2.1 x = z.2.2)) :=
    (Primrec.eq.comp (read_pr.comp (.comp .fst (.comp .snd .fst)) .snd)
      (.comp .snd (.comp .snd .fst))).decide
  exact Primrec.list_getElem?.comp .fst (Primrec.list_findIdx .fst p)

noncomputable def inverse (o : Node) (l : List Rows) (w : Word) :=
  findInput (inputs o l.length,l,w)

theorem inverse_comp : Computable (fun z : Node × List Rows × Word => inverse z.1 z.2.1 z.2.2) :=
  find_pr.to_comp.comp ((inputs_comp.comp .fst (.comp .list_length (.comp .fst .snd))).pair .snd)

variable {o : Node} {σ : Map M (Stage o)}

theorem inverse_iff (g : GoodRows (space o) D σ l) :
    inverse o l w = some x ↔ (space o).Legal x ∧ x.length < l.length ∧ read l x = w := by
  let xs := inputs o l.length
  let p := fun x => decide (read l x = w)
  change xs[xs.findIdx p]? = some x ↔ _
  have hit (lt : xs.findIdx p < xs.length) : read l xs[xs.findIdx p] = w :=
    of_decide_eq_true (List.findIdx_getElem (p := p) (w := lt))
  rw [List.getElem?_eq_some_iff]
  constructor
  · rintro ⟨lt,rfl⟩
    obtain ⟨hx,h⟩ := mem_inputs.mp (show xs[xs.findIdx p] ∈ xs from List.getElem_mem _)
    exact ⟨hx,h,hit lt⟩
  · rintro ⟨hx,bx,h⟩
    have lt : xs.findIdx p < xs.length :=
      List.findIdx_lt_length_of_exists ⟨x,mem_inputs.mpr ⟨hx,bx⟩,decide_eq_true h⟩
    obtain ⟨hy,by'⟩ := mem_inputs.mp (show xs[xs.findIdx p] ∈ xs from List.getElem_mem _)
    exact ⟨lt,g.injective_on hy hx by' bx ((hit lt).trans h.symm)⟩

theorem inverse_later (g : b.Laws (space o) D σ) (hx : (space o).Legal x) (v : b.Maps x w) :
    ∃ t, ∀ u ≥ t, inverse o (b.rows u) w = some x := by
  obtain ⟨t,h,rfl⟩ := v
  exact ⟨t,fun u le => (inverse_iff (g u)).mpr
    ⟨hx,h.trans_le (b.inc le).length_le,(read_prefix (b.inc le) x h).symm⟩⟩

end Switch
end LIS.Full
