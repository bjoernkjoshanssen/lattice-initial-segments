module
public import LatticeInitialSegments.GuessVerifier
public import LatticeInitialSegments.Switch

/-! Proposition 2.34 from the Σ₂ normal form for named join equations.
The same computable tree of lattices works for all input semilattices. -/
@[expose] public section
namespace LIS.Guess
open Code Stage Encodable

theorem number : ∃ f : Node → Data, Computable f ∧ ∀ o, Valid o (f o).1 (f o).2 := by
  obtain ⟨f,h,g⟩ := Checks.search (ix := @id ℕ) (R := fun _ o (z : Data) => Valid o z.1 z.2)
    (.fixed valid_pr) (fun _ => valid_exists)
  exact ⟨f 0,h.compute 0,g 0⟩

noncomputable def data := number.choose
theorem data_comp : Computable data := number.choose_spec.1
noncomputable def code (o : Node) := (data o).1
noncomputable def table (o : Node) : Presentation (Stage o) (code o) :=
  (realize (number.choose_spec.2 o)).choose

theorem represents (o : Node) (i : Fin (get (code o) 0)) :
    ∃ h : Small o (row (data o).2 i), ofWord o _ h = (table o).idx.symm i :=
  (realize (number.choose_spec.2 o)).choose_spec i

def child (z : Node × Bool) := z.1 ++ [z.2]
theorem child_pr : Primrec child := Primrec.list_concat

noncomputable def edge (z : Node × Bool) : Edge := (child z,data z.1,data (child z))
noncomputable def arrow (z : Node × Bool) :=
  transition (o := z.1) (v := child z) (List.prefix_append _ _)

noncomputable def edgeCode (z : Node × Bool) :=
  mapCode (table z.1) (table (child z)) (arrow z)

theorem matches_iff (z : Node × Bool) (k : ℕ) : Matches (edge z) k ↔
    ∀ i : Fin (get (code z.1) 0), get k i = get (edgeCode z) i := by
  let h : z.1 <+: child z := List.prefix_append _ _
  let Q := table (child z)
  have spec (i : Fin (get (code z.1) 0)) :
      get (edgeCode z) i = Q.idx (move h ((table z.1).idx.symm i)) := get_pack _ i
  constructor
  · intro g i
    obtain ⟨lt,e⟩ := g i
    obtain ⟨hx,a⟩ := represents z.1 i
    obtain ⟨hy,b⟩ := represents (child z) ⟨_,lt⟩
    have eq := (same_iff (grow h hx) hy).mp e
    rw [← move_word h hx,a,b] at eq
    rw [spec,eq]
    exact congrArg Fin.val (Q.idx.apply_symm_apply ⟨_,lt⟩).symm
  · intro g i
    obtain ⟨hx,a⟩ := represents z.1 i
    let j := Q.idx (move h ((table z.1).idx.symm i))
    obtain ⟨hy,b⟩ := represents (child z) j
    rw [g i,spec i]
    refine ⟨j.isLt,(same_iff (grow h hx) hy).mpr ?_⟩
    rw [← move_word h hx,a,b]
    exact (Q.idx.symm_apply_apply _).symm

private def normalize (n k : ℕ) := encode ((List.range n).map (get k))

theorem edge_comp : Computable edgeCode := by
  have he : Computable edge := child_pr.to_comp.pair
    ((data_comp.comp .fst).pair (data_comp.comp child_pr.to_comp))
  have test : Checks (@id ℕ) (fun _ (z : (Node × Bool) × ℕ) => Matches (edge z.1) z.2) :=
    (Checks.fixed (p := fun z : Edge × ℕ => Matches z.1 z.2) matches_pr).comp
      (.fixed ((he.comp .fst).pair .snd))
  obtain ⟨f,hf,g⟩ := Checks.search (R := fun _ z k => Matches (edge z) k) test
    (fun _ z => ⟨edgeCode z,(matches_iff z _).mpr (fun _ => rfl)⟩)
  have pr : Primrec₂ normalize := Primrec.encode.comp (Primrec.list_map
    (g := fun (z : ℕ × ℕ) a => get z.2 a) (Primrec.list_range.comp .fst)
    (get_pr.comp (.comp .snd .fst) .snd))
  have count : Computable (fun z : Node × Bool => get (code z.1) 0) :=
    get_pr.to_comp.comp (Computable.fst.comp (data_comp.comp .fst)) (.const 0)
  refine (pr.to_comp.comp count (hf.compute 0)).of_eq (fun z => ?_)
  unfold normalize edgeCode mapCode pack
  apply congrArg encode
  apply List.ext_getElem (by simp [code,table])
  intro j hj hk
  have b : j < get (code z.1) 0 := by simpa using hj
  rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  exact ((matches_iff _ _).mp (g 0 z) ⟨j,b⟩).trans (get_pack _ ⟨j,b⟩)

end LIS.Guess
