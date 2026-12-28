module
public import LatticeInitialSegments.AttemptStack

/-! Recover the earlier commitments and the maps between them directly
from one position of the splitting controller. No totality assumption
or extra coherence hypothesis on the different depths is necessary. -/
@[expose] public section
namespace LIS.Full.Splitting.Priority
open Guess Machine Cover
set_option synthInstance.maxSize 4096

variable {C : Routes} {p : Policy} {hp : Computable₂ p} {w v : Entries}
  {o : Node} {t : ℕ} {x : Word} {f : Chain}

private def source : Chain → Node
  | [] => []
  | a :: _ =>
    match a.2.2.1 with
    | none => a.1
    | some b => child (a.1,b)

private theorem at_source (h : Ready hp t f o x) : source f = o := by
  cases h <;> rfl

private theorem end_node (h : Valid C hp w) : source (chain C w) = bits w := by
  cases h with
  | empty => rfl
  | push _ _ _ d _ node =>
    rw [chain_snoc]
    have e : source (d.chain C) = d.node := by
      unfold Slot.chain
      cases d.live <;> rfl
    rw [e,node]
    simp [bits,child]

theorem Valid.focus (h : Valid C hp w) (pre : v <+: w)
    (ready : Ready hp t (chain C w) (bits w) x) :
    ∃ y, Ready hp t (chain C v) (bits v) y ∧
      image p t (chain C v) y = image p t (chain C w) x := by
  obtain ⟨valid,sub,_⟩ := h.suffix pre
  obtain ⟨u,y,r,e⟩ := ready.suffix sub
  have node := (at_source r).symm.trans (end_node valid)
  exact ⟨y,node ▸ r,e⟩

theorem active_route (C : Routes) (f : Chain) :
    Repair.active (C.route f) = active f := by
  induction f with
  | nil => rfl
  | cons a f ih =>
    change Repair.active (C.add a (C.route f)) = _
    obtain ⟨o,x,b,_|⟨i,r,e,k⟩⟩ := a
    · cases b <;> exact ih
    · exact congrArg (List.cons i) ih

theorem Valid.at_level (h : Valid C hp w) (i : ℕ) :
    Diagram.route (book C w) i = C.route (chain C (w.take i)) := by
  rcases le_total i w.length with le|le
  · have g := (h.suffix (List.take_prefix i w)).2.2
    rwa [List.length_take,min_eq_left le] at g
  · rw [Diagram.route_last _ (by simpa using le),List.take_of_length_le le]
    rfl

theorem Valid.aligned (h : Valid C hp w) (pos : Position hp t (chain C w) (bits w) x) :
    Diagram.Aligned (publication hp) (book C w) (out p t) := by
  intro i
  obtain ⟨y,ready,eq⟩ := h.focus (List.take_prefix i w) pos.ready
  rw [book_bits,h.at_level,show (bits w).take i = bits (w.take i) by simp [bits,List.map_take]]
  refine ⟨⟨ready.laws C,y,ready.legal,?_⟩,?_⟩
  · rw [pos.aligned,← eq]
    exact ready.maps C
  · intro j le
    rw [h.at_level,active_route,active_route]
    exact (((h.suffix (List.take_prefix i w)).1.suffix
      (List.take_prefix_take_left le)).2.1).filterMap _

theorem Valid.wired (h : Valid C hp w) : Wired C (chain C w) := by
  induction h with
  | empty => exact Wired.empty _
  | @push w old b y d legal node index parent base why ih =>
    have next : Wired C d.older := by
      rw [parent]
      exact ih.fixed rfl
    rw [chain_snoc]
    unfold Slot.chain
    cases d.live with
    | none => exact next.fixed rfl
    | some i => exact next.add _ _ _ _

private theorem after_switch {d : Slot} {b : Bool} {a : Word}
    (parent : d.older = edge (bits w,b) a :: chain C w) :
    Diagram.attach C.switch (book C w) b a =
      ((book C (w ++ [(b,d)])).1,C.route d.older) := by
  rw [Diagram.attach,book_bits]
  have same : saved C d = C.route (chain C w) := by rw [saved,parent]; rfl
  simp only [book,Ranked.forget,List.map_append,List.map_cons,List.map_nil,same,parent]
  rfl

theorem Valid.joined (h : Valid C hp w) (here : Ready hp t (chain C w) (bits w) x) :
    Diagram.Joined (publication hp) (book C w) := by
  induction h generalizing x with
  | empty => exact fun i hi => (Nat.not_lt_zero i hi).elim
  | @push w old b a d stem node index parent base why ih =>
    have ok := Valid.push old b a d stem node index parent base why
    obtain ⟨y,r,_⟩ := ok.focus (List.prefix_append _ _) here
    have prev := (ih r).attach (j := b) C.switch_ok (x := a)
      (by rw [book_bits]; exact stem)
    rw [after_switch parent] at prev
    have endNode : bits (book C (w ++ [(b,d)])).1 = d.node := by
      rw [book_bits,node]; simp [child,bits]
    have pad := Fixed.laws (C.pad_ok _ _ base)
    have joined := prev.extend (f := fixed (C.pad (d.node,d.base)))
      (by dsimp only; rw [endNode]; exact pad)
    change Diagram.Joined _ ((book C (w ++ [(b,d)])).1, C.route (chain C (w ++ [(b,d)])))
    rw [chain_snoc] at here ⊢
    unfold Slot.chain at here ⊢
    cases e : d.live with
    | none => exact joined
    | some i =>
      rw [e] at here
      obtain ⟨_,⟨_,_,localOk,_⟩,_⟩ := here.occurrence
        (List.suffix_refl (occurrence C d.older i (d.index,d.base) d.label))
      exact joined.extend (f := growing i) (by dsimp only; rw [endNode]; exact localOk.laws)

end LIS.Full.Splitting.Priority
