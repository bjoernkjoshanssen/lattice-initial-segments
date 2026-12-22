module
public import LatticeInitialSegments.Verifier

/-! One partial recursive program on (lattice code, stage). The only unbounded
operations are searches for the seed and the next finite certificate. -/
@[expose] public section
namespace LIS.Code
open scoped Classical

noncomputable def find (p : ℕ → Prop) : Part ℕ :=
  Nat.rfind fun n => Part.some (decide (p n))

theorem find_spec {p : ℕ → Prop} {n : ℕ} (h : n ∈ find p) : p n := by
  have e := Nat.rfind_spec (p := fun n => Part.some (decide (p n))) h
  simpa [Part.mem_some_iff, eq_comm] using e

theorem find_total {p : ℕ → Prop} (h : ∃ n, p n) : ∃ n, n ∈ find p := by
  obtain ⟨n,hn⟩ := h
  apply Part.dom_iff_mem.mp
  unfold find
  exact Nat.rfind_dom.mpr ⟨n,by simp [hn],fun _ => trivial⟩

theorem find_pr {X : Type} [Primcodable X] {p : X → ℕ → Prop}
    (h : PrimrecRel p) : Partrec fun x => find (p x) := by
  have g : Primrec₂ (fun x n => decide (p x n)) := h.decide
  exact Partrec.rfind (p := fun x n => Part.some (decide (p x n))) g.to_comp.partrec

noncomputable def run (d : ℕ) : ℕ →. ℕ :=
  Nat.rec (find (Start d)) fun n prev => prev.bind fun t =>
    Part.map size (find (Step d t n))

theorem run_partrec : Partrec₂ run := by
  have g : Partrec (fun d => find (Start d)) := find_pr start_pr
  have h : Partrec (fun z : ℕ × ℕ × ℕ => find (Step z.1 z.2.1 z.2.2)) :=
    find_pr (p := fun z : ℕ × ℕ × ℕ => Step z.1 z.2.1 z.2.2) step_pr
  have s : Partrec (fun z : (ℕ × ℕ) × ℕ × ℕ =>
      Part.map size (find (Step z.1.1 z.2.2 z.2.1))) :=
    (h.comp ((Computable.fst.comp .fst).pair
      ((Computable.snd.comp .snd).pair (Computable.fst.comp .snd)))).map
        (g := fun _ => size) (size_pr.to_comp.comp Computable.snd)
  exact Partrec.nat_rec Computable.snd (g.comp Computable.fst) s.to₂

theorem run_succ {d n u : ℕ} :
    u ∈ run d (n+1) ↔ ∃ t ∈ run d n, ∃ w ∈ find (Step d t n), size w = u := by
  change u ∈ (run d n).bind (fun t => Part.map size (find (Step d t n))) ↔ _
  simp only [Part.mem_bind_iff, Part.mem_map_iff]

end LIS.Code
