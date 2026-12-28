module
public import LatticeInitialSegments.StageBatches

/-! A return address stores the original diagram node as well as the
caller. Every positive answer, immediate or on correction, resumes the
same program on that node. Other instructions pass to the caller. -/
@[expose] public section
namespace LIS.Full.Splitting
open Guess Dialogue Machine Encodable
attribute [local instance] coding
set_option synthInstance.maxSize 2048

structure Engine extends Selectors where
  codes : Node → Codes
  codes_pr : Primrec codes
  correctCodes : ∀ o, CorrectCodes (table o) (codes o)

theorem engine : Nonempty Engine := by
  obtain ⟨S⟩ := selectors
  obtain ⟨c,h,g⟩ := monitors
  exact ⟨⟨S,c,h,g⟩⟩

/-- Node, caller, parent, functional with its base, and saved request. -/
abbrev Ticket := Node × Machine.CallData ℕ

def tag (j : ℕ) (d : Ticket) := encode (j,encode d)
def ticket (v : Event) := (unpack (TrialJump.key v).2 : Ticket)
def tape (v : Event) := v.1.2.2.1

theorem tag_pr (j : ℕ) : Primrec (tag j) :=
  Primrec.encode.comp ((Primrec.const j).pair Primrec.encode)
theorem ticket_pr : Primrec ticket := unpack_pr.comp (.comp .snd TrialJump.key_pr)
theorem tape_pr : Primrec tape := by
  unfold tape
  exact Primrec.fst.comp (.comp .snd (.comp .snd .fst))

noncomputable def save {o : Node} (caller : ℕ) (r : Route)
    (src : Query.Source) (a : Request (Stage o)) : Ticket := (o,caller,r,src,request a)

namespace Engine
variable (M : Engine) {o : Node} {j : ℕ} {p : Policy}

noncomputable def play (d : Ticket) := M.batch d.1 d.2.2.2.2
noncomputable def invoke (j : ℕ) (d : Ticket) :=
  call (tag j d) d.2.2.1 (M.codes d.1) d.2.2.2.1 (M.play d)

/-- The caller can recover the exact final command from the event. -/
noncomputable def result (v : Event) := M.play (ticket v) (tape v)

noncomputable def serve (j : ℕ) (other : Policy) : Policy := fun t x =>
  let v := top x.2
  if (TrialJump.key v).1 = j ∧ v.2.isSome = true then
    M.invoke j (ticket v) (tape v ++ [v.2.getD 0])
  else other t x

theorem play_comp : Computable₂ M.play := by
  have req : Computable (fun z : Ticket × List ℕ => z.1.2.2.2.2) :=
    .comp .snd (.comp .snd (.comp .snd (.comp .snd .fst)))
  have u := (total M.batchU).comp ((Computable.fst.comp .fst).pair (req.pair .snd))
  unfold play
  exact u

theorem invoke_comp (j : ℕ) : Computable₂ (M.invoke j) := by
  have d : Computable (fun z : Ticket × List ℕ => z.1.2.2) :=
    .comp .snd (.comp .snd .fst)
  have cfg := (Computable.fst.comp d).pair
    ((M.codes_pr.to_comp.comp (.comp .fst .fst)).pair (.comp .fst (.comp .snd d)))
  have opt := ask_pr.to_comp.comp (cfg.pair (show Computable
    (fun z : Ticket × List ℕ => M.play z.1 z.2) from M.play_comp))
  have n := ((tag_pr j).to_comp.comp (Computable.fst (α := Ticket) (β := List ℕ))).pair
    (Computable.snd.pair (.const ([] : Word)))
  exact (Computable.const ((0,[]) : Op)).pair (opt.pair n)

theorem result_comp : Computable M.result :=
  M.play_comp.comp ticket_pr.to_comp tape_pr.to_comp

theorem serve_comp (j : ℕ) (c : Computable₂ p) : Computable₂ (M.serve j p) := by
  let T := ℕ × Config
  have v : Primrec (fun z : T => top z.2.2) := top_pr.comp (.comp .snd .snd)
  have ans := Primrec.snd.comp v
  have test := (Primrec.eq.comp (Primrec.fst.comp (TrialJump.key_pr.comp v)) (.const j)).and
    (Primrec.eq.comp (Primrec.option_isSome.comp ans) (.const true))
  have h := Primrec.list_concat.comp (tape_pr.comp v) (Primrec.option_getD.comp ans (.const 0))
  have go := (M.invoke_comp j).comp (ticket_pr.comp v).to_comp h.to_comp
  refine (Computable.cond test.decide.to_comp go
    (show Computable (fun z : T => p z.1 z.2) from c)).of_eq ?_
  intro z
  simp [serve,Bool.cond_eq_ite]

noncomputable def typed (a : Request (Stage o)) :=
  extend (table o) (M.choices o).run a

theorem invoke_eq (j caller : ℕ) (r : Route) (src : Query.Source)
    (a : Request (Stage o)) (h : List ℕ) :
    M.invoke j (save caller r src a) h =
    call (tag j (save caller r src a)) r (M.codes o) src (M.typed a) h := by
  simp only [invoke,save,call,play,M.toSelectors.batch_eq,ask_numbered,typed]

def Handles (j : ℕ) (p : Policy) :=
  ∀ (t : ℕ) (x : Config) (i : ℕ), (TrialJump.key (top x.2)).1 = j → (top x.2).2 = some i →
    p t x = M.invoke j (ticket (top x.2)) (tape (top x.2) ++ [i])

theorem handles (j : ℕ) (other : Policy) : M.Handles j (M.serve j other) := by
  intro t x i name ans
  simp [serve,name,ans]

theorem handles_call (handler : M.Handles j p) (caller : ℕ) (r : Route)
    (src : Query.Source) (a : Request (Stage o)) :
    Machine.Handles p (tag j (save caller r src a)) r (M.codes o) src (M.typed a) := by
  intro t x i name ans
  have key : TrialJump.key (top x.2) = (j,encode (save caller r src a)) := by
    simp only [TrialJump.key,name,tag,unpack_encode]
  rw [handler t x i (by rw [key]) ans,ticket,key,unpack_encode,M.invoke_eq]
  rfl

end Engine
end LIS.Full.Splitting
