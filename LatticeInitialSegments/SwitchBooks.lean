module
public import LatticeInitialSegments.RepairReturn
public import LatticeInitialSegments.DiagramScan

/-! The saved route at a depth describes the parent just before its
switch. The last route describes the current product. On a repair we
read the current commitment in the saved route, not its old input. -/
@[expose] public section
namespace LIS.Full.Diagram
open Guess Encodable
set_option synthInstance.maxSize 2048

abbrev Book := Stack Route × Route

def route (b : Book) (i : ℕ) : Route := (b.1[i]?).getD (false,b.2) |>.2

theorem route_pr : Primrec₂ route :=
  Primrec.snd.comp (Primrec.option_getD.comp
    (Primrec.list_getElem?.comp (.comp .fst .fst) .snd)
    ((Primrec.const false).pair (.comp .snd .fst)))

theorem bits_pr : Primrec (bits (A := Route)) :=
  Primrec.list_map (g := fun _ => Prod.fst) .id (Primrec.fst.comp .snd)

def update (b : Book) (a : Decision) : Stack Route :=
  b.1.take a.1 ++ [((edge (bits b.1) a).2,route b a.1)]

theorem update_pr : Primrec₂ update :=
  Primrec.list_concat.comp (Primrec.list_take.comp (.comp .fst .snd) (.comp .fst .fst))
    ((Primrec.snd.comp (edge_pr.comp (bits_pr.comp (.comp .fst .fst)) .snd)).pair
      (route_pr.comp .fst (.comp .fst .snd)))

/-- The flag is set while the current depth still needs its requirement
phase. A failed positive guess takes precedence in either phase. -/
def resumeHere (phase : Bool) (b : Book) (a : Decision) :=
  phase && decide (b.1.length ≤ a.1)

def change (gen : Switch.Description → Program) (phase : Bool) (b : Book)
    (a : Decision) (x : Word) : Book :=
  bif resumeHere phase b a then b else
    (update b a,Switch.install gen (route b a.1) (edge (bits b.1) a,x))

variable {gen : Switch.Description → Program} {p : Publication} {y : Word}
  {b : Book} {a : Decision} {phase : Bool}

theorem transition {R : Test} {s : ℕ} (h : Guess.Control.Good R (s,bits b.1) a) (x : Word) :
    Transition R s b.1 phase (change gen phase b a x).1 (!resumeHere phase b a) := by
  rcases select h with ⟨lt,old,pre,clean,bad,_⟩|⟨le,clean,pass,eq⟩
  · refine .inl ⟨_,old,route b a.1,pre,clean,bad,?_⟩
    simp [change,resumeHere,not_le.mpr lt,update,edge,bits,lt]
  · cases phase with
    | true => exact .inr (.inr ⟨clean,rfl,by simp [change,resumeHere,le]⟩)
    | false =>
      refine .inr (.inl ⟨clean,rfl,a.2,route b a.1,pass,?_⟩)
      simp [change,resumeHere,update,eq,List.take_of_length_le le]

def Located (p : Publication) (o : Node) (r : Route) (y : Word) :=
  (∃ φ : Map (Stage []) (Stage o), (p.parent r).Laws (Switch.space o) (Switch.space []) φ) ∧
  ∃ x, (Switch.space o).Legal x ∧ (p.parent r).Maps x y

/-- Physical location and nesting of live writers at *all* the saved
depths. Indices at or beyond the end name the current route. -/
def Aligned (p : Publication) (b : Book) (y : Word) :=
  ∀ i, Located p ((bits b.1).take i) (route b i) y ∧
    ∀ j ≤ i, Repair.active (route b j) <:+ Repair.active (route b i)

theorem Aligned.suffix (h : Aligned p b y) (i : ℕ) :
    Repair.active (route b i) <:+ Repair.active b.2 := by
  have u := (h (b.1.length + i)).2 i (by omega)
  rwa [show route b (b.1.length+i) = b.2 by
    simp [route]] at u

theorem bits_update (b : Book) (a : Decision) :
    bits (update b a) = child (edge (bits b.1) a) := by
  simp [bits,update,child,edge,List.map_take]

theorem route_update (b : Book) (a : Decision) (r : Route) (i : ℕ) :
    route (update b a,r) i = if i < (update b a).length then route b i else r := by
  by_cases lt : i < (update b a).length
  · rw [ite_eq_left lt]
    change ((update b a)[i]?.getD (false,r)).2 = route b i
    rw [update]
    simp only [update,List.length_append,List.length_singleton] at lt
    rcases (Nat.le_of_lt_succ lt).eq_or_lt with eq|small
    · subst i
      simp only [List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero,
        Option.getD_some]
      by_cases h : b.1.length ≤ a.1
      · simp [route,List.length_take,min_eq_right h,List.getElem?_eq_none h]
      · rw [List.length_take,min_eq_left (le_of_not_ge h)]
    · rw [List.getElem?_append_left small,List.getElem?_take_of_lt
        (small.trans_le (List.length_take_le _ _))]
      have hi : i < b.1.length := small.trans_le (List.take_prefix _ _).length_le
      simp [route,hi]
  · simp [route,lt]


theorem Aligned.change (g : Aligned p b y) (compiler : Switch.Compiles gen) {x : Word}
    (hx : (Switch.space ((bits b.1).take a.1)).Legal x)
    (seen : (p.parent (route b a.1)).Maps x y) :
    Aligned p (Diagram.change gen phase b a x) y := by
  unfold Diagram.change
  cases resumeHere phase b a with
  | true => exact g
  | false =>
    let z := edge (bits b.1) a
    let r := Switch.install gen (route b a.1) (z,x)
    have act : Repair.active r = Repair.active (route b a.1) :=
      Repair.active_fixed _ _
    have small {i : ℕ} (hi : i < (update b a).length) : i ≤ a.1 := by
      simp [update] at hi
      omega
    have old {i : ℕ} (hi : i < (update b a).length) :
        (bits (update b a)).take i = (bits b.1).take i := by
      have l : i ≤ (b.1.take a.1).length := by simpa [update,Nat.lt_succ_iff] using hi
      rw [bits,← List.map_take,update,List.take_append_of_le_length l,
        List.take_take,min_eq_left (small hi),bits,List.map_take]
    have fresh : Located p (child z) r y := by
      obtain ⟨φ,laws⟩ := (g a.1).1.1
      exact ⟨⟨_,compiler.laws (z := z) hx laws⟩,[],(Switch.space _).zero_mem 0,
        (compiler.root (z := z) hx).mpr seen⟩
    change Aligned p (update b a,r) y
    intro i
    simp only [route_update]
    by_cases hi : i < (update b a).length
    · rw [ite_eq_left hi,old hi]
      refine ⟨(g i).1,?_⟩
      intro j hj
      rw [ite_eq_left (hj.trans_lt hi)]
      exact (g i).2 j hj
    · rw [ite_eq_right hi,act,List.take_of_length_le
        (show (bits (update b a)).length ≤ i by simpa [bits] using le_of_not_gt hi),bits_update]
      refine ⟨fresh,?_⟩
      intro j _
      split
      · next hj => exact (g a.1).2 j (small hj)
      · rw [act]

end LIS.Full.Diagram
