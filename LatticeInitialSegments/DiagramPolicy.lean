module
public import LatticeInitialSegments.SwitchBooks

/-! A computable call for either a new switch, a repair, or resuming
work at the current depth. Both the logical clock and the phase are
checkpointed. The physical clock is used only for bounded simulations. -/
@[expose] public section
namespace LIS.Full.Diagram
open Guess Machine Encodable
set_option synthInstance.maxSize 2048

/-- Logical round, phase and saved routes. -/
abbrev Job := ℕ × Bool × Book

def input (b : Job) : Guess.Control.Input := (b.1,bits b.2.2.1)
def beginScan (family : ℕ) (c : Program) (b : Job) :=
  scan family c (encode b) (input b)

def request (b : Job) (a : Decision) : Repair.Target :=
  (encode (b,a),(bits b.2.2.1).take a.1,route b.2.2 a.1)

def saved (v : Event) := (unpack (TrialJump.dataOf v).1 : Job)

def choice (v : Event) := (unpack (Repair.target v).1 : Job × Decision)
def word (v : Event) := (unpack (TrialJump.trialOf v) : Word)

def next (gen : Switch.Description → Program) (z : Job × Decision) (x : Word) : Job :=
  let b := z.1
  (b.1+1,!resumeHere b.2.1 b.2.2 z.2,change gen b.2.1 b.2.2 z.2 x)

def returned (gen : Switch.Description → Program) (v : Event) :=
  next gen (choice v) (word v)

theorem begin_pr (family : ℕ) (c : Program) : Primrec (beginScan family c) :=
  (scan_pr family c).comp Primrec.encode
    (Primrec.fst.pair (bits_pr.comp (.comp .fst (.comp .snd .snd))))

theorem request_pr : Primrec₂ request := by
  have b : Primrec (fun z : Job × Decision => z.1.2.2) := .comp .snd (.comp .snd .fst)
  have n := Primrec.fst.comp (Primrec.snd (α := Job) (β := Decision))
  exact Primrec.encode.pair ((Primrec.list_take.comp n (bits_pr.comp (.comp .fst b))).pair
    (route_pr.comp b n))

theorem saved_pr : Primrec saved := unpack_pr.comp (.comp .fst TrialJump.data_pr)
theorem choice_pr : Primrec choice := unpack_pr.comp (.comp .fst Repair.target_pr)
theorem word_pr : Primrec word := unpack_pr.comp TrialJump.trial_pr

variable {gen : Switch.Description → Program}

theorem next_pr (hg : Primrec gen) : Primrec₂ (next gen) := by
  let T := (Job × Decision) × Word
  have j : Primrec (fun z : T => z.1.1.2) := .comp .snd (.comp .fst .fst)
  have a : Primrec (fun z : T => z.1.2) := .comp .snd .fst
  have b := Primrec.snd.comp j
  have stay := Primrec.and.comp (Primrec.fst.comp j) (Primrec.nat_le.comp
    (Primrec.list_length.comp (.comp .fst b)) (.comp .fst a)).decide
  have d := edge_pr.comp (bits_pr.comp (.comp .fst b)) a
  have fresh := (Switch.install_pr hg).comp (route_pr.comp b (.comp .fst a)) (d.pair .snd)
  have book := Primrec.cond stay b ((update_pr.comp b a).pair fresh)
  exact (Primrec.succ.comp (.comp .fst (.comp .fst .fst))).pair
    ((Primrec.not.comp stay).pair book)

theorem returned_pr (hg : Primrec gen) : Primrec (returned gen) :=
  (next_pr hg).comp choice_pr word_pr

def fromScan (family : ℕ) (v : Event) :=
  decide ((TrialJump.key v).1 = family) && pending v

/-- A tentative negative on the jump trial starts the preparation
immediately. A future refutation can undo everything back to that trial. -/
noncomputable def prepare (family e : ℕ) (other : Policy) : Policy := fun t x =>
  let a := top x.2
  bif fromScan family a then
    Repair.step (family+1) (request (saved a) (readDecision e a)) t x
  else other t x

noncomputable def serve (family e : ℕ) (c : Program) (other : Policy) :=
  Repair.serve (family+1) (TrialJump.serve family c (prepare family e other))

variable {family e : ℕ} {c : Program} {p : Policy}

theorem serve_comp (hp : Computable₂ p) : Computable₂ (serve family e c p) := by
  have a : Primrec (fun z : ℕ × Config => top z.2.2) := top_pr.comp (.comp .snd .snd)
  have test : Primrec (fromScan family) := Primrec.and.comp
    (Primrec.eq.comp (.comp .fst TrialJump.key_pr) (.const family)).decide pending_pr
  have r := request_pr.comp (saved_pr.comp a) ((read_pr e).comp a)
  have go := (Repair.step_comp (family+1)).comp (r.to_comp.pair Computable.id)
  have prep : Computable₂ (prepare family e p) :=
    Computable.cond (test.comp a).to_comp go
      (show Computable (fun z : ℕ × Config => p z.1 z.2) from hp)
  exact Repair.serve_comp (TrialJump.serve_comp prep)

theorem after_scan (t : ℕ) {x y : Config} {b : Job} {n : ℕ}
    (h : top x.2 = (entry y (TrialJump.probe family c (encode b,encode (input b)) n),none)) :
    serve family e c p t x = Repair.step (family+1) (request b (readDecision e (top x.2))) t x := by
  have off : Repair.waiting (family+1) (top x.2) = false := by
    simp [Repair.waiting,h,entry,TrialJump.probe]
  have on : fromScan family (top x.2) = true := by
    simp only [fromScan,h,TrialJump.key,entry,TrialJump.probe,TrialJump.tag,unpack_encode]
    simp [pending]
  have old : saved (top x.2) = b := by
    simp only [saved,TrialJump.dataOf,TrialJump.key,h,entry,TrialJump.probe,TrialJump.tag,
      unpack_encode]
  have none : (top x.2).2 = Option.none := by rw [h]
  simp [serve,Repair.serve,off,TrialJump.serve,none,prepare,on,old]

theorem after_return {j : ℕ} {d : Repair.Target} {w x : Word} {t : ℕ}
    {hp : Computable₂ (serve family e c p)}
    (h : Repair.Done hp j d w x t) :
    serve family e c p t (run (serve family e c p) t) =
      p t (run (serve family e c p) t) := by
  let a := top (run (serve family e c p) t).2
  have he : a = _ := h.event
  have off : Repair.waiting (family+1) a = false := by simp [Repair.waiting,he]
  have no : a.2 = none := by rw [he]
  have stop : fromScan family a = false := by simp [fromScan,pending,he]
  change (bif Repair.waiting (family+1) a then _ else
    (if (TrialJump.key a).1 = family ∧ a.2.isSome = true then _ else
      bif fromScan family a then _ else p _ _)) = _
  simp [off,no,stop]

end LIS.Full.Diagram
