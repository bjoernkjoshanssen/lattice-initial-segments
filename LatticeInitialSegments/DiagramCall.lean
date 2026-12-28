module
public import LatticeInitialSegments.DiagramPolicy

/-! The three diagram transitions of Lemma 4.3 occur at real stages
of a single computable run. In a repair the new edge is rooted at the
current physical word, even if younger requirements have extended it. -/
@[expose] public section
namespace LIS.Full.Diagram
open Guess Machine Encodable
set_option synthInstance.maxSize 2048

variable {p other : Policy} {j e : ℕ} {c : Program} {R : Test} {b : Job}
    {t u : ℕ} {gen : Switch.Description → Program}

structure Ready (hp : Computable₂ p) (b : Job) (t : ℕ) : Prop where
  clean : (watch (publication hp)).Sound (history p t)
  pile : (run p t).1.2 = ([],Repair.active b.2.2.2)
  positions : Aligned (publication hp) b.2.2 (out p t)

theorem active_change (gen : Switch.Description → Program) (phase : Bool) (book : Book)
    (a : Decision) (x : Word) :
    Repair.active (change gen phase book a x).2 = Repair.active (route book a.1) := by
  unfold change
  cases h : resumeHere phase book a with
  | true =>
    have le := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
    simp [route,List.getElem?_eq_none le]
  | false =>
    exact Repair.active_fixed _ _

theorem decode {hp : Computable₂ p} {a : Decision} {x y : Word}
    (h : Repair.Done hp j (request b a) y x u) :
    returned gen (top (history p u)) = next gen (b,a) x := by
  simp only [returned,choice,word,Repair.target,TrialJump.key,TrialJump.trialOf,h.event,
    Repair.tag,request,unpack_encode]
  rw [show [encode x].getD 0 0 = encode x from rfl,unpack_encode]

/-- A new fixed frame is installed after a repair or a push. On a clean
requirement round the current route is left in place. The continuation
can read the new phase and book from the last event. -/
structure Finished (R : Test) (gen : Switch.Description → Program) (hp : Computable₂ p)
    (other : Policy) (b : Job) (t u family : ℕ) : Prop where
  later : t < u
  same : out p u = out p t
  clock : (returned gen (top (history p u))).1 = b.1+1
  ready : Ready hp (returned gen (top (history p u))) u
  step : Transition R b.1 b.2.2.1 b.2.1
    (returned gen (top (history p u))).2.2.1 (returned gen (top (history p u))).2.1
  control : p u (run p u) = other u (run p u)
  saved : ∃ a x, returned gen (top (history p u)) = next gen (b,a) x ∧
    (Switch.space ((bits b.2.2.1).take a.1)).Legal x ∧
    ((publication hp).parent (route b.2.2 a.1)).Maps x (out p t)
  key : (TrialJump.key (top (history p u))).1 = family

private theorem repaired {hp : Computable₂ p} {a : Decision} {x : Word}
    (compiler : Switch.Compiles gen) (ready : Ready hp b t)
    (good : Guess.Control.Good R (b.1,bits b.2.2.1) a)
    (hx : (Switch.space ((bits b.2.2.1).take a.1)).Legal x)
    (seen : ((publication hp).parent (route b.2.2 a.1)).Maps x (out p t))
    (done : Repair.Done hp j (request b a) (out p t) x u)
    (later : t < u) (ctrl : p u (run p u) = other u (run p u)) :
    Finished R gen hp other b t u j := by
  refine ⟨later,done.stem,?_,?_,?_,ctrl,⟨a,x,decode done,hx,seen⟩,?_⟩
  · rw [decode done]; rfl
  · rw [decode done]
    refine ⟨done.clean,?_,?_⟩
    · simp only [next,active_change]
      exact done.pile
    · rw [done.stem]
      simp only [next]
      exact ready.positions.change (a := a) (phase := b.2.1) compiler hx seen
  · rw [decode done]
    simp only [next]
    exact transition (R := R) (s := b.1) (b := b.2.2) (phase := b.2.1) (gen := gen) (a := a) good x
  · simp only [done.event,TrialJump.key,Repair.tag,unpack_encode]

theorem finish (compiler : Switch.Compiles gen) (scans : Scans R e c)
    (hp : Computable₂ (serve j e c other)) (ready : Ready hp b t)
    (ins : serve j e c other t (run (serve j e c other) t) = beginScan j c b) :
    ∃ u, Finished R gen hp other b t u (j+1) := by
  let p := serve j e c other
  have retry : TrialJump.Retries p j c := Repair.retries TrialJump.retries
  obtain ⟨s,n,back,h⟩ := scans j p hp retry (input b) (encode b) t ready.clean
    (by rw [ready.pile]) ins
  let a := readDecision e (top (history p s))
  have eq : top (run p s).2 = _ := back.event
  have begin : p s (run p s) = Repair.step (j+1) (request b a) s (run p s) :=
    after_scan _ eq
  obtain ⟨pre,sub⟩ := ready.positions.suffix a.1
  have move : Repair.Moving hp (j+1) (request b a) (out p t) pre s := by
    refine ⟨back.sound,back.stem,?_,begin⟩
    rw [back.pile,ready.pile]
    exact Prod.ext rfl sub.symm
  obtain ⟨⟨φ,laws⟩,x,hx,seen⟩ := (ready.positions a.1).1
  obtain ⟨u,gt,done⟩ := move.finish Repair.continues (φ := φ) laws hx seen
  exact ⟨u,repaired (a := a) compiler ready h hx seen done
    (back.later.trans_le ((Nat.le_add_right _ _).trans gt.le)) (after_return done)⟩

end LIS.Full.Diagram
