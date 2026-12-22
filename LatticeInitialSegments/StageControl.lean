module
public import LatticeInitialSegments.RepairAction

/-! Decide the first failed positive guess, using only the given relative test.
The sentinel is the stack length. We also compute the prospective next bit. -/
@[expose] public section
namespace LIS.Guess.Control
open Encodable
open scoped Computability

abbrev Input := ℕ × Node
abbrev Data := Input × Word

def block (s : ℕ) (o : Node) := ((List.range (s+1)).map fun y => encode (o,y)).sum
def bound (z : Input) :=
  ((List.range (z.2.length+1)).map fun j => block z.1 (z.2.take j)).sum + 1

theorem bound_pr : Primrec bound := by
  have b : Primrec₂ block :=
    Primrec.list_sum (Primrec.list_map (g := fun z y => encode (z.2,y))
      (.comp .list_range (.comp .succ .fst)) (Primrec.encode.comp ((Primrec.snd.comp .fst).pair .snd)))
  exact Primrec.succ.comp (Primrec.list_sum (Primrec.list_map
    (g := fun (z : Input) j => block z.1 (z.2.take j))
    (.comp .list_range (.comp .succ (.comp .list_length .snd)))
    (b.comp (.comp .fst .fst) (Primrec.list_take.comp .snd (.comp .snd .fst)))))

private theorem small {l : List ℕ} {i : ℕ} (h : i ∈ l) : i ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl|m
    · omega
    · have := ih m; omega

def pass (z : Data) (j : ℕ) :=
  (List.range (z.1.1+1)).all fun y => decide (z.2.getD (encode (z.1.2.take j,y)) 0 = 1)

def fails (z : Data) (j : ℕ) := z.1.2.getD j false && !(pass z j)
def choose (z : Data) := ((List.range z.1.2.length).findIdx (fails z),pass z z.1.2.length)

theorem choose_pr : Primrec choose := by
  have p : Primrec₂ pass := by
    have t : Primrec (fun z : Data × ℕ => z.1.1.2.take z.2) :=
      Primrec.list_take.comp .snd (.comp .snd (.comp .fst .fst))
    exact Primrec.list_all (p := fun (z : Data × ℕ) y =>
      decide (z.1.2.getD (encode (z.1.1.2.take z.2,y)) 0 = 1))
      (.comp .list_range (.comp .succ (.comp .fst (.comp .fst .fst))))
      (Primrec.eq.comp ((Primrec.list_getD 0).comp (.comp .snd (.comp .fst .fst))
        (.comp .encode ((t.comp .fst).pair .snd))) (.const 1)).decide
  have f : Primrec₂ fails := Primrec.and.comp
    ((Primrec.list_getD false).comp (.comp .snd (.comp .fst .fst)) .snd) (.comp .not p)
  have n : Primrec (fun z : Data => z.1.2.length) := .comp .list_length (.comp .snd .fst)
  exact (Primrec.list_findIdx (p := fails) (.comp .list_range n) f).pair (p.comp .id n)

def Good (R : Test) (z : Input) (d : ℕ × Bool) :=
  (d.2 = true ↔ ∀ y ≤ z.1, R z.2 y) ∧
  (∀ j < d.1, z.2.getD j false = true → ∀ y ≤ z.1, R (z.2.take j) y) ∧
  (d.1 < z.2.length → z.2.getD d.1 false = true ∧ ¬ ∀ y ≤ z.1, R (z.2.take d.1) y)

theorem control {X : RealSeq} {R : Test} (r : Relative X (fun z : Node × ℕ => R z.1 z.2)) :
    Action X (@id Input) (Good R) := by
  obtain ⟨f,hf,e⟩ := r
  have read : Action X (@id ℕ) (fun n a => a = initial f n) :=
    ⟨_,TuringReducible.trans (RecursiveIn.iff_nat.mpr (Oracle.prefix_recursive f))
      (RecursiveIn.iff_nat.mpr hf),fun n => ⟨_,by simp [oracle],rfl⟩⟩
  apply (read.pre (jx := @id Input) bound_pr.to_comp bound (fun _ => rfl)).seq
  apply Action.pure choose_pr.to_comp
  rintro ⟨⟨z,a⟩,ha⟩
  change a = initial f (bound z) at ha
  subst a
  let u := (z,initial f (bound z))
  have iff (j : ℕ) (l : j ≤ z.2.length) : pass u j = true ↔ ∀ y ≤ z.1, R (z.2.take j) y := by
    have m : block z.1 (z.2.take j) ≤ bound z - 1 := by
      unfold bound
      rw [Nat.add_sub_cancel]
      exact small (List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩)
    have eq (y : ℕ) (b : y ≤ z.1) :
        (initial f (bound z)).getD (encode (z.2.take j,y)) 0 = 1 ↔ R (z.2.take j) y := by
      have k : encode (z.2.take j,y) ≤ block z.1 (z.2.take j) :=
        small (List.mem_map.mpr ⟨y,List.mem_range.mpr (by omega),rfl⟩)
      have : 0 < bound z := Nat.succ_pos _
      rw [initial_get f (by omega)]
      exact e _
    simp only [pass,u,List.all_eq_true,List.mem_range,Nat.lt_succ_iff,decide_eq_true_eq]
    exact forall_congr' fun y => forall_congr' (eq y)
  change Good R z (choose u)
  refine ⟨by simpa [choose] using iff z.2.length le_rfl,?_,?_⟩
  · intro j h b
    change j < (List.range z.2.length).findIdx (fails u) at h
    have l := h.trans_le List.findIdx_le_length
    rw [List.length_range] at l
    apply (iff j l.le).mp
    have t := List.not_of_lt_findIdx h
    rw [List.getElem_range] at t
    change (z.2.getD j false && !(pass u j)) = false at t
    rw [b] at t
    simpa using t
  · intro h
    let n := (List.range z.2.length).findIdx (fails u)
    change n < z.2.length at h
    have l : n < (List.range z.2.length).length := by simpa
    have t := List.findIdx_getElem (p := fails u) (w := l)
    rw [List.getElem_range] at t
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp t
    exact ⟨a,fun k => by rw [(iff n h.le).mpr k] at b; contradiction⟩

end LIS.Guess.Control
