module
public import LatticeInitialSegments.CompositeLog

/-! A fixed frame has an ordinary program computing each level. Even a
bad index must not block the stage simulation. Use the longest initial
segment of completed levels below the clock. -/
@[expose] public section
namespace LIS.Full.Fixed
open Encodable Nat.Partrec.Code

def height (c : Program) (t : ℕ) :=
  (List.range t).findIdx fun n => !(evaln t c (encode n)).isSome

def rows (c : Program) (t : ℕ) : List Rows :=
  (List.range (height c t)).map fun n => unpack ((evaln t c (encode n)).getD 0)

theorem sim_pr : Primrec₂ (fun z : Program × ℕ =>
    fun n : ℕ => evaln z.2 z.1 (encode n)) :=
  primrec_evaln.comp (((Primrec.snd.comp .fst).pair (.comp .fst .fst)).pair
    (Primrec.encode.comp .snd))

theorem height_pr : Primrec₂ height :=
  Primrec.list_findIdx (p := fun z : Program × ℕ => fun n : ℕ =>
    !(evaln z.2 z.1 (encode n)).isSome) (Primrec.list_range.comp .snd)
    (Primrec.not.comp (Primrec.option_isSome.comp sim_pr))

theorem rows_pr : Primrec₂ rows :=
  Primrec.list_map (g := fun z : Program × ℕ => fun n : ℕ =>
    (unpack ((evaln z.2 z.1 (encode n)).getD 0) : Rows))
    (Primrec.list_range.comp height_pr)
    (unpack_pr.comp (Primrec.option_getD.comp sim_pr (.const 0)))

variable {c : Program} {n t s v : ℕ}

theorem available :
    n < (rows c t).length ↔ n < t ∧ ∀ j ≤ n, ∃ r, evaln t c (encode j) = some r := by
  simp only [rows,List.length_map,List.length_range,height,List.lt_findIdx_iff,
    List.getElem_range,exists_prop]
  refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun _ => ?_
  cases evaln t c (encode j) <;> simp

theorem get (h : n < (rows c t).length) (hit : evaln t c (encode n) = some v) :
    (rows c t)[n] = unpack v := by
  simp only [rows,List.getElem_map,List.getElem_range,hit,Option.getD_some]

theorem rows_prefix (c : Program) (le : s ≤ t) : rows c s <+: rows c t := by
  have more {i} (h : i < (rows c s).length) : i < (rows c t).length := by
    obtain ⟨u,r⟩ := available.mp h
    refine available.mpr ⟨u.trans_le le,fun j b => ?_⟩
    obtain ⟨v,hv⟩ := r j b
    exact ⟨v,evaln_mono le hv⟩
  refine List.prefix_iff_getElem.mpr ⟨le_of_not_gt fun h => (lt_irrefl _) (more h),?_⟩
  intro i hi
  obtain ⟨v,hv⟩ := (available.mp hi).2 i le_rfl
  exact (get hi hv).trans (get (more hi) (v := v) (evaln_mono le hv)).symm

def stream (c : Program) : RowLog where
  rows := rows c
  effective := rows_pr.to_comp.comp (.const c) .id
  inc := fun _ _ le => rows_prefix c le

theorem unbounded {f : ℕ → Rows} (ok : Index c f) : (stream c).Unbounded := by
  intro n
  have hit (m : ℕ) : ∃ t, evaln t c (encode m) = some (encode (f m)) :=
    evaln_complete.mp (Part.eq_some_iff.mp (ok m))
  induction n with
  | zero =>
    obtain ⟨t,h⟩ := hit 0
    refine ⟨t+1,available.mpr ⟨by omega,?_⟩⟩
    intro i b
    obtain rfl := Nat.eq_zero_of_le_zero b
    exact ⟨_,evaln_mono (Nat.le_succ _) h⟩
  | succ n ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,ht⟩ := hit (n+1)
    refine ⟨max s t + 1,available.mpr ⟨?_,?_⟩⟩
    · have := (available.mp hs).1
      omega
    intro i b
    rcases b.eq_or_lt with rfl | lt
    · exact ⟨_,evaln_mono (by omega : t ≤ max s t + 1) ht⟩
    obtain ⟨v,hv⟩ := (available.mp hs).2 i (Nat.le_of_lt_succ lt)
    exact ⟨_,evaln_mono (by omega : s ≤ max s t + 1) hv⟩

variable {L M : Type} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]
    {S : Space L} {D : Space M} {φ : Map M L} {T : Tree S D φ}

def table (T : Tree S D φ) (n : ℕ) : Rows :=
  (S.level n).map fun w => (w,T.node w)

/-- One compiler for arbitrary lattices. Its inputs are just the
indices for source levels and the node map of a fixed frame. -/
theorem compiler :
    ∃ gen : Program × Program → Program, Primrec gen ∧
      ∀ (U V : Type) [Lattice U] [BoundedOrder U] [Lattice V] [BoundedOrder V]
        {X : Space U} {Y : Space V} {σ : Map V U} (F : Tree X Y σ) (a b : Program),
        Index a X.level → Index b F.node → Index (gen (a,b)) (table F) := by
  let I := {z : (Program × Program) × (ℕ → List Word) × (Word → Word) //
    Index z.1.1 z.2.1 ∧ Index z.1.2 z.2.2}
  let ix := fun z : I => z.val.1
  have lev : Uniform ix (fun i => i.val.2.1) := .fromIndex .fst (fun i => i.property.1)
  have node : Uniform ix (fun i => i.val.2.2) := .fromIndex .snd (fun i => i.property.2)
  obtain ⟨gen,hg,h⟩ := ((Uniform.input.pair node).listMap.comp lev).compile
  refine ⟨gen,hg,?_⟩
  intro U V _ _ _ _ X Y σ F a b ha hb
  exact h ⟨((a,b),X.level,F.node),ha,hb⟩

theorem exists_code (T : Tree S D φ) : ∃ c, Index c (table T) :=
  index_exists ((map_computable (Computable.id.pair T.computable)).comp S.level_comp)

theorem read_eq (ok : Index c (table T)) {x : Word} (hx : x ∈ S.level n)
    (h : n < (rows c t).length) : read (rows c t) x = T.node x := by
  obtain ⟨v,hv⟩ := (available.mp h).2 n le_rfl
  have a := evaln_sound hv
  rw [ok n,Part.mem_some_iff] at a
  have eq : (rows c t)[n] = table T n := by rw [get h hv,a,unpack_encode]
  simp only [read,S.length_of_mem hx,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,
    Option.getD_some,eq]
  exact lookup_eq hx (key := id) (value := T.node) fun _ _ e => congrArg T.node e

theorem maps (ok : Index c (table T)) {x : Word} (hx : S.Legal x) :
    (stream c).Maps x (T.node x) := by
  obtain ⟨t,h⟩ := unbounded ok x.length
  exact ⟨t,h,read_eq ok hx h⟩

theorem laws (ok : Index c (table T)) : (stream c).Laws S D φ := by
  intro t
  change GoodRows S D φ (rows c t)
  constructor
  · intro n x h hx
    rw [read_eq ok hx h]
    exact T.legal hx
  · intro n m x y h g hx hy
    rw [read_eq ok hx h,read_eq ok hy g]
    exact T.order hx hy
  · intro n x y h hx hy
    rw [read_eq ok hx h,read_eq ok hy h]
    exact T.lengths hx hy
  · intro k n x y h hx hy
    rw [read_eq ok hx h,read_eq ok hy h]
    exact T.transfer k hx hy

end LIS.Full.Fixed
