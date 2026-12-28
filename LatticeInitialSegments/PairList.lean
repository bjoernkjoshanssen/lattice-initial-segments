module
public import LatticeInitialSegments.ComposeDialogue

/-! Enumerate the pairs required in one cone. For each, compute a
coordinate of disagreement from its two projected words. -/
@[expose] public section
namespace LIS.Full.Dialogue

abbrev Task := (Word × Word) × ℕ
abbrev Tagged := Word × Word

def different (x y : Word) (j : ℕ) := decide (x.getD j 0 ≠ y.getD j 0)

def firstDiff (x y : Word) := (List.range x.length).findIdx (different x y)

def pick (p : Word) (z : Tagged × Tagged) : Option Task :=
  if p = z.1.1.take p.length ∧ p = z.2.1.take p.length ∧ z.1.2 ≠ z.2.2 then
    some ((z.1.1,z.2.1), firstDiff z.1.2 z.2.2)
  else none

theorem firstDiff_pr : Primrec₂ firstDiff := by
  have h : PrimrecPred (fun t : (Word × Word) × ℕ => t.1.1.getD t.2 0 ≠ t.1.2.getD t.2 0) :=
    (Primrec.eq.comp ((Primrec.list_getD 0).comp (.comp .fst .fst) .snd)
      ((Primrec.list_getD 0).comp (.comp .snd .fst) .snd)).not
  exact Primrec.list_findIdx (p := fun z : Word × Word => different z.1 z.2)
    (Primrec.list_range.comp (Primrec.list_length.comp .fst)) h.decide

theorem pick_pr : Primrec₂ pick := by
  let T := Word × Tagged × Tagged
  have a : Primrec (fun t : T => t.2.1.1) := .comp .fst (.comp .fst .snd)
  have b : Primrec (fun t : T => t.2.2.1) := .comp .fst (.comp .snd .snd)
  have x : Primrec (fun t : T => t.2.1.2) := .comp .snd (.comp .fst .snd)
  have y : Primrec (fun t : T => t.2.2.2) := .comp .snd (.comp .snd .snd)
  have n : Primrec (fun t : T => t.1.length) := .comp .list_length .fst
  have guard := (Primrec.eq.comp Primrec.fst (Primrec.list_take.comp n a)).and
    ((Primrec.eq.comp Primrec.fst (Primrec.list_take.comp n b)).and (Primrec.eq.comp x y).not)
  exact Primrec.ite guard (Primrec.option_some.comp ((a.pair b).pair
    (firstDiff_pr.comp x y))) (.const none)

theorem square_pr : Primrec (fun xs : List Tagged => xs.product xs) :=
  Primrec.list_flatMap (g := fun (xs : List Tagged) x => xs.map fun y => (x,y)) .id
    (Primrec.list_map (g := fun (z : List Tagged × Tagged) y => (z.2,y)) .fst ((Primrec.snd.comp .fst).pair .snd))

variable {L : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  {d : ℕ} (P : Code.Presentation L d)

noncomputable def tag (k : L) (x : Word) : Tagged := (x,P.unionTable.project k x)

noncomputable def tasks (H : ℕ) (p : Word) (k : L) :=
  let xs := ((product P).level H).map (tag P k)
  (xs.product xs).filterMap (pick p)

theorem tasks_comp [Primcodable L] :
    Computable (fun t : ℕ × Word × L => tasks P t.1 t.2.1 t.2.2) := by
  let _ : Inhabited L := ⟨⊥⟩
  let T := ℕ × Word × L
  have level : Uniform (@id ℕ) (fun _ (t : T) => (product P).level t.1) :=
    .fixed ((product P).level_comp.comp .fst)
  have k : Computable (fun t : T × Word => t.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp .fst)
  have pr := (allProjects P).comp (k.pair Computable.snd)
  have entry : Uniform (@id ℕ) (fun _ (t : T × Word) => tag P t.1.2.2 t.2) :=
    .fixed (Computable.snd.pair pr)
  have tagged := (level.mapWith (f := fun _ (t : T) => tag P t.2.2) entry).compute 0
  have collect : Primrec (fun z : Word × List (Tagged × Tagged) => z.2.filterMap (pick z.1)) :=
    Primrec.listFilterMap (g := fun z : Word × List (Tagged × Tagged) => pick z.1) .snd (pick_pr.comp (.comp .fst .fst) .snd)
  have pp : Computable (fun t : T => t.2.1) := Computable.fst.comp Computable.snd
  have result := collect.to_comp.comp (pp.pair (square_pr.to_comp.comp tagged))
  exact result

theorem tasks_length (H : ℕ) (p : Word) (k : L) :
    (tasks P H p k).length ≤ ((product P).level H).length ^ 2 := by
  unfold tasks
  refine le_trans (List.length_filterMap_le _ _) ?_
  let xs := ((product P).level H).map (tag P k)
  refine le_of_eq ((List.length_product xs xs).trans ?_)
  simp [xs,pow_two]

variable {P} {H : ℕ} {p x y : Word} {k : L}

theorem mem_tasks (need : Trial.Need P H p k (x,y)) :
    ∃ i, ((x,y),i) ∈ tasks P H p k := by
  obtain ⟨hx,hy,px,py,diff⟩ := need
  refine ⟨firstDiff (P.unionTable.project k x) (P.unionTable.project k y),
    List.mem_filterMap.mpr ⟨(tag P k x,tag P k y),List.mem_product.mpr
      ⟨List.mem_map_of_mem hx,List.mem_map_of_mem hy⟩,?_⟩⟩
  unfold pick
  rw [ite_eq_left ⟨List.prefix_iff_eq_take.mp px,List.prefix_iff_eq_take.mp py,diff⟩]
  rfl

def ValidTask (P : Code.Presentation L d) (H : ℕ) (p : Word) (k : L) (u : Task) :=
  Trial.Need P H p k u.1 ∧ u.2 < H ∧
    ¬ P.unionTable.rel k (u.1.1.getD u.2 0) (u.1.2.getD u.2 0)


theorem firstDiff_spec (hx : x ∈ (product P).level H) (hy : y ∈ (product P).level H)
    (ne : P.unionTable.project k x ≠ P.unionTable.project k y) :
    let j := firstDiff (P.unionTable.project k x) (P.unionTable.project k y)
    j < H ∧ ¬ P.unionTable.rel k (x.getD j 0) (y.getD j 0) := by
  let a := P.unionTable.project k x
  let b := P.unionTable.project k y
  have lx := (product P).length_of_mem hx
  have ly := (product P).length_of_mem hy
  have la : a.length = H := by simp [a,Table.project,lx]
  have test (i : ℕ) (hi : i < H) :
      different a b i = true ↔ ¬ P.unionTable.rel k (x.getD i 0) (y.getD i 0) := by
    have ix : i < x.length := hi.trans_eq lx.symm
    have iy : i < y.length := hi.trans_eq ly.symm
    unfold different
    rw [decide_eq_true_eq]
    have ia : i < (x.map (P.unionTable.rep k)).length := by simpa
    have ib : i < (y.map (P.unionTable.rep k)).length := by simpa
    simp only [a,b,Table.project,List.getD,List.getElem?_eq_getElem ia,List.getElem?_eq_getElem ib,
      List.getElem?_eq_getElem ix,List.getElem?_eq_getElem iy,List.getElem_map,
      Option.getD_some]
    exact not_congr (P.unionTable.rep_eq _ _ _)
  have ex : ∃ i ∈ List.range a.length, different a b i = true := by
    obtain ⟨i,hi,d⟩ := Trial.coordinate hx hy ne
    rw [Trial.letter_eq hx hi,Trial.letter_eq hy hi] at d
    exact ⟨i,List.mem_range.mpr (hi.trans_eq la.symm),(test i hi).mpr d⟩
  have l := List.findIdx_lt_length_of_exists ex
  have h : firstDiff a b < H := by simpa only [firstDiff,List.length_range,la] using l
  refine ⟨h,(test _ h).mp ?_⟩
  simpa only [List.getElem_range,firstDiff] using List.findIdx_getElem (w := l)

theorem valid_of_mem {u : Task} (hu : u ∈ tasks P H p k) : ValidTask P H p k u := by
  obtain ⟨⟨x',y'⟩,e,pickeq⟩ := List.mem_filterMap.mp hu
  obtain ⟨ax,ay⟩ := List.mem_product.mp e
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ax
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ay
  unfold pick at pickeq
  split at pickeq
  · rename_i need
    obtain rfl := Option.some.inj pickeq
    exact ⟨⟨hx,hy,List.prefix_iff_eq_take.mpr need.1,List.prefix_iff_eq_take.mpr need.2.1,
      need.2.2⟩,firstDiff_spec hx hy need.2.2⟩
  · contradiction

end LIS.Full.Dialogue
