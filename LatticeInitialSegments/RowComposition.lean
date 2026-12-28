module
public import LatticeInitialSegments.CoverRequest

/-! Compose two partially published maps. The image of a whole level
uses just one level of the older map. Stop before the first missing
level, so future publications can only append rows. -/
@[expose] public section
namespace LIS.Full

/-- On level zero a missing entry is a legitimate representation of the
empty image. Include its composite as a last resort, after all real keys. -/
def through (outer inner : Rows) : Rows :=
  (inner.map fun a => (a.1,lookup a.2 outer)) ++ [([],lookup [] outer)]

theorem through_pr : Primrec₂ through :=
  Primrec.list_concat.comp
    (Primrec.list_map (g := fun t : Rows × Rows => fun a : Word × Word => (a.1,lookup a.2 t.1)) .snd
      ((Primrec.fst.comp .snd).pair (lookup_pr.comp (.comp .snd .snd) (.comp .fst .fst))))
    ((Primrec.const []).pair (lookup_pr.comp (.const []) .fst))

theorem lookup_through (outer inner : Rows) (x : Word)
    (positive : x.length ≤ (lookup x inner).length) :
    lookup x (through outer inner) = lookup (lookup x inner) outer := by
  induction inner with
  | nil =>
    have : x = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero positive)
    subst x
    simp [through,lookup]
  | cons a l ih =>
    by_cases e : x = a.1
    · simp [through,lookup,e]
    · have b : lookup x (a :: l) = lookup x l := by simp [lookup,e]
      rw [b] at positive ⊢
      simpa only [through,List.map_cons,List.cons_append,lookup,List.foldr_cons,
        ite_eq_right e] using ih positive

theorem demand_pr : Primrec₂ demand := by
  have z : Primrec (fun n => initial (fun _ => 0) n) :=
    Primrec.list_map (g := fun _ _ => 0) Primrec.list_range (.const 0)
  exact Primrec.list_length.comp (read_pr.comp .fst (z.comp .snd))

def depth (outer inner : List Rows) :=
  (List.range inner.length).findIdx (fun n => decide (outer.length ≤ demand inner n))

def composeRows (outer inner : List Rows) : List Rows :=
  (List.range (depth outer inner)).map fun n =>
    through (outer.getD (demand inner n) []) (inner.getD n [])

theorem depth_pr : Primrec₂ depth := by
  let T := (List Rows × List Rows) × ℕ
  have b : PrimrecPred (fun z : T => ¬ demand z.1.2 z.2 < z.1.1.length) :=
    (Primrec.nat_lt.comp (demand_pr.comp (.comp .snd .fst) .snd)
      (.comp .list_length (.comp .fst .fst))).not
  have h : PrimrecPred (fun z : T => z.1.1.length ≤ demand z.1.2 z.2) := by
    simpa only [not_lt] using b
  exact Primrec.list_findIdx (p := fun z : List Rows × List Rows =>
    fun n => decide (z.1.length ≤ demand z.2 n))
    (Primrec.list_range.comp (Primrec.list_length.comp .snd)) h.decide

theorem composeRows_pr : Primrec₂ composeRows :=
  Primrec.list_map (g := fun z : List Rows × List Rows => fun n =>
    through (z.1.getD (demand z.2 n) []) (z.2.getD n []))
    (Primrec.list_range.comp depth_pr)
    (through_pr.comp ((Primrec.list_getD []).comp (.comp .fst .fst)
      (demand_pr.comp (.comp .snd .fst) .snd))
      ((Primrec.list_getD []).comp (.comp .snd .fst) .snd))

variable {a b a' b' : List Rows} {n : ℕ}

theorem demand_prefix (p : b <+: b') (h : n < b.length) : demand b n = demand b' n :=
  congrArg List.length (read_prefix p _ (by simpa using h))

theorem in_composite :
    n < (composeRows a b).length ↔ n < b.length ∧ ∀ j ≤ n, demand b j < a.length := by
  simp only [composeRows,List.length_map,List.length_range,depth,List.lt_findIdx_iff,
    List.getElem_range,decide_eq_false_iff_not,not_le,exists_prop]

theorem composite_row (h : n < (composeRows a b).length) :
    (composeRows a b).getD n [] = through (a.getD (demand b n) []) (b.getD n []) := by
  have lt : n < (List.range (depth a b)).length := by simpa [composeRows] using h
  simp only [List.getD_eq_getElem?_getD,Option.getD_some,
    composeRows,List.getElem?_map,List.getElem?_eq_getElem lt,Option.map_some,List.getElem_range]

theorem getD_prefix {α : Type} {l r : List α} (p : l <+: r) (h : n < l.length) (d : α) :
    l.getD n d = r.getD n d := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,
    List.getElem?_eq_getElem (h.trans_le p.length_le),Option.getD_some,p.getElem h]

/-- Literal prefix preservation, including when several successive
revisions have changed which layers are active. No tree laws are needed. -/
theorem composeRows_prefix (pa : a <+: a') (pb : b <+: b') :
    composeRows a b <+: composeRows a' b' := by
  have more {i} (h : i < (composeRows a b).length) :
      i < (composeRows a' b').length := by
    obtain ⟨u,v⟩ := in_composite.mp h
    refine in_composite.mpr ⟨u.trans_le pb.length_le,fun j le => ?_⟩
    rw [← demand_prefix pb (le.trans_lt u)]
    exact (v j le).trans_le pa.length_le
  refine List.prefix_iff_getElem.mpr ⟨le_of_not_gt fun h => (lt_irrefl _) (more h),?_⟩
  intro i hi
  obtain ⟨u,v⟩ := in_composite.mp hi
  have same : (composeRows a b).getD i [] = (composeRows a' b').getD i [] := by
    rw [composite_row hi,composite_row (more hi),← demand_prefix pb u,
      getD_prefix pb u,getD_prefix pa (v i le_rfl)]
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (more hi),Option.getD_some] using same

end LIS.Full
