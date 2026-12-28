module
public import LatticeInitialSegments.RoomRestart

/-! Proof data for the logical rounds. The entry at index e describes
the switch to depth e+1 and the current outcome of the e-th splitting
requirement. Its parent chain begins with the fixed switch. A live
writer can be replaced at a smaller lattice element, or give way to a
fixed cone on which one input diverges. -/
@[expose] public section
namespace LIS.Full.Splitting.Priority
open Guess Machine Cover
set_option synthInstance.maxSize 4096

/-- The elements below a label provide a numerical rank even when
the table numbering has no relation to the order. -/
noncomputable def weight {o : Node} (k : Stage o) :=
  @Fintype.card (Set.Iic k) (Fintype.ofFinite _)

theorem weight_lt {o : Node} {k l : Stage o} (lt : k < l) : weight k < weight l := by
  let fk := Fintype.ofFinite (Set.Iic k)
  let fl := Fintype.ofFinite (Set.Iic l)
  have sub := (Set.Iic_ssubset_Iic.mpr lt).1
  apply Fintype.card_lt_of_injective_not_surjective (Set.inclusion sub)
    (Set.inclusion_injective sub)
  intro onto
  obtain ⟨y,hy⟩ := onto ⟨l,show l ≤ l from le_rfl⟩
  have eq : y.val = l := congrArg Subtype.val hy
  exact lt.not_ge (eq ▸ (show y.val ≤ k from y.property))

structure Slot where
  node : Node
  older : Chain
  index : ℕ
  base : Word
  label : Stage node
  live : Option ℕ

abbrev Entries := Stack Slot

noncomputable def rank (d : Slot) : ℕ :=
  match d.live with
  | none => 0
  | some _ => weight d.label + 1

noncomputable def Slot.chain (C : Routes) (d : Slot) : Chain :=
  match d.live with
  | none => restrict d.node d.base :: d.older
  | some i => occurrence C d.older i (d.index,d.base) d.label

def saved (C : Routes) (d : Slot) := C.route d.older.tail

noncomputable def chain (C : Routes) (w : Entries) :=
  (w.getLast?.map fun z => z.2.chain C).getD []

noncomputable def book (C : Routes) (w : Entries) : Diagram.Book :=
  (Ranked.forget (saved C) w,C.route (chain C w))

variable {C : Routes} {p : Policy} {hp : Computable₂ p} {w v : Entries} {d : Slot}
  {t : ℕ} {x : Word} {b : Bool}

@[simp] theorem chain_snoc (C : Routes) (w : Entries) (b : Bool) (d : Slot) :
    chain C (w ++ [(b,d)]) = d.chain C := by simp only [chain,List.getLast?_concat]; rfl

@[simp] theorem book_bits (C : Routes) (w : Entries) :
    bits (book C w).1 = bits w := Ranked.bits_forget _ _

@[simp] theorem book_length (C : Routes) (w : Entries) :
    (book C w).1.length = w.length := List.length_map _

/-- No eventuality is part of this condition. A fixed outcome has to
cite its particular unanswered convergence question. -/
def Justified (C : Routes) (hp : Computable₂ p) (d : Slot) :=
  d.live = none → ∃ a s h z, d.base = a ++ s ∧
    Cause hp (C.route d.older) (d.index,a) d.label s none h z

/-- At a round boundary there is one splitting outcome per switch.
The two installed frames are exactly the ones on the machine. -/
inductive Valid (C : Routes) (hp : Computable₂ p) : Entries → Prop where
  | empty : Valid C hp []
  | push {w : Entries} (old : Valid C hp w) (b : Bool) (x : Word) (d : Slot)
      (stem : (Switch.space (bits w)).Legal x)
      (node : d.node = child (bits w,b)) (index : d.index = w.length)
      (parent : d.older = edge (bits w,b) x :: chain C w)
      (base : (Switch.space d.node).Legal d.base)
      (why : Justified C hp d) :
      Valid C hp (w ++ [(b,d)])

theorem Slot.tail (C : Routes) (d : Slot) : (d.chain C).tail = d.older := by
  unfold Slot.chain
  cases d.live <;> rfl

theorem Slot.below (C : Routes) (d : Slot) : d.older <:+ d.chain C := by
  unfold Slot.chain
  cases d.live <;> exact ⟨[_],rfl⟩

theorem Valid.suffix (h : Valid C hp w) (pre : v <+: w) :
    Valid C hp v ∧ chain C v <:+ chain C w ∧
      Diagram.route (book C w) v.length = C.route (chain C v) := by
  induction h with
  | empty =>
    have eq : v = [] := by simpa using pre
    subst v
    exact ⟨.empty,List.suffix_refl _,rfl⟩
  | @push w old b a d legal node index parent base why ih =>
    by_cases len : v.length ≤ w.length
    · have earlier : v <+: w := by
        rw [List.prefix_iff_eq_take] at pre ⊢
        rwa [List.take_append_of_le_length len] at pre
      obtain ⟨valid,sub,eq⟩ := ih earlier
      have lower : chain C w <:+ d.older := by rw [parent]; exact ⟨[_],rfl⟩
      refine ⟨valid,by rw [chain_snoc]; exact sub.trans (lower.trans (d.below C)),?_⟩
      have same : saved C d = C.route (chain C w) := by rw [saved,parent]; rfl
      rw [← eq]
      rcases len.eq_or_lt with atEnd|lt
      · rw [atEnd,Diagram.route_last (book C w) (by simp)]
        simp [Diagram.route,book,Ranked.forget,same]
      · simp only [Diagram.route,book,Ranked.forget,List.map_append]
        rw [List.getElem?_append_left (by simpa using lt)]
        simp [lt]
    · have eq := pre.eq_of_length_le (by simp; omega)
      subst v
      exact ⟨.push old b a d legal node index parent base why,List.suffix_refl _,
        Diagram.route_last _ (by simp)⟩

end LIS.Full.Splitting.Priority
