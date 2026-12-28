module
public import LatticeInitialSegments.RoomInstall

/-! Entry into a fresh attempt at the current node. The same four
instructions handle the top label and a smaller label selected by a
negative test. The caller is responsible for the finite laws of later
speculative publications at the new identifier. -/
@[expose] public section
namespace LIS.Full.Splitting.Cover
open Guess Machine Encodable
set_option synthInstance.maxSize 4096

variable {p : Policy} {hp : Computable₂ p} {M : Engine} {j t caller : ℕ}
  {f : Chain} {o : Node} {x : Word} {k : Stage o} {src : Query.Source} {r : Route}

theorem top_comp : Computable (fun o : Node => num (⊤ : Stage o)) :=
  (Code.get_pr.to_comp.comp Guess.recursiveDiagram.1 (.const 2)).of_eq fun o => (table o).top

theorem Position.switch (pos : Position hp t f o x) (b : Bool) :
    Position hp t (edge (o,b) x :: f) (child (o,b)) [] := by
  have eq : Switch.image ((o,b),x) [] = x := List.append_nil _
  refine ⟨pos.clean,pos.pile,.switch pos.ready.legal ((Switch.space _).zero_mem 0) ?_,?_⟩
  · rw [eq]
    exact pos.ready
  · change out p t = image p t f (Switch.image ((o,b),x) [])
    rw [eq]
    exact pos.aligned

theorem Position.cone (pos : Position hp t f o x) :
    Position hp t (restrict o x :: f) o [] := by
  refine ⟨pos.clean,pos.pile,.cone pos.ready.legal ((Switch.space _).zero_mem 0) ?_,?_⟩
  · rw [List.append_nil]
    exact pos.ready
  · change out p t = image p t f (x ++ [])
    rw [List.append_nil]
    exact pos.aligned

theorem Ready.top (h : Ready hp t f o x) (C : Routes) (e : ℕ) :
    Respects (table o) [] ⊤ (observations hp (C.route f) (e,x)) := by
  obtain ⟨_,laws⟩ := h.laws C
  have no := RowLog.respects_top laws (FiniteUse.numbered e) []
  intro a b ha hb _ _ eq
  apply no ((Full.cone (table o) x h.legal).legal ha)
    ((Full.cone (table o) x h.legal).legal hb) List.nil_prefix List.nil_prefix
  rw [cone_node,cone_node]
  simp only [Table.project,List.map_append] at eq ⊢
  rw [eq]

/-- Derive the correct empty commitment, label promise and alignment
for the new frame. It first acquires a nonempty input on a later grant. -/
theorem Position.launch (pos : Position hp t f o src.2)
    (promise : Respects (table o) [] k (observations hp r src))
    (H : Handler M j p) (B : Mounts j p)
    (first : p t (run p t) = allocate j caller)
    (safe : ∀ s ≥ t+4, Good (table o) ((publication hp).rows (fresh p t) s)) :
    Position hp (t+4) (writer o (fresh p t) r src (num k) :: f) o [] ∧
      out p (t+4) = out p t ∧
      TrialJump.key (top (history p (t+4))) = (j+4,encode ((caller,none) : Reply)) := by
  obtain ⟨same,rootEq,clean,pile,key⟩ :=
    At.newWriter (hp := hp) (ids := active f) ⟨pos.clean,pos.pile,first⟩ H B
  have le : t ≤ t+4 := Nat.le_add_right _ _
  have here : Local hp (t+4) (fresh p t) r src k [] := by
    refine ⟨pos.ready.legal,(Switch.space _).zero_mem 0,safe,?_,?_,?_⟩
    · rw [rootEq]; exact Nat.zero_lt_succ _
    · intro i hi; exact (Nat.not_lt_zero _ hi).elim
    · rw [rootEq]; exact promise
  have eq : src.2 ++ read ((publication hp).rows (fresh p t) (t+4)) [] = src.2 := by
    rw [rootEq]
    exact List.append_nil _
  refine ⟨⟨clean,pile,.grow here ?_,?_⟩,same,key⟩
  · rw [eq]
    exact pos.ready.later le
  · rw [image_writer hp,eq,pos.ready.stable le,same,pos.aligned]

theorem Position.start (pos : Position hp t f o x) (C : Routes) (e : ℕ)
    (H : Handler M j p) (B : Mounts j p)
    (first : p t (run p t) = allocate j caller)
    (safe : ∀ s ≥ t+4, Good (table o) ((publication hp).rows (fresh p t) s)) :
    Position hp (t+4) (occurrence C f (fresh p t) (e,x) (⊤ : Stage o)) o [] :=
  (pos.launch (pos.ready.top C e) H B first safe).1

end LIS.Full.Splitting.Cover
