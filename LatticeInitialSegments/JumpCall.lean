module
public import LatticeInitialSegments.JumpTrial
public import LatticeInitialSegments.MachinePoll

/-! A jump call is a sequence of ordinary questions. A refutation starts
the next trial. A provisional negative lets the calling policy act on
the tentative value immediately, with revision still enabled. -/
@[expose] public section
namespace LIS.Full.TrialJump
open Encodable Machine
set_option synthInstance.maxSize 2048

def tag (family : ℕ) (data : ℕ × ℕ) := encode (family,encode data)

def probe (family : ℕ) (c : Program) (data : ℕ × ℕ) (n : ℕ) : Instruction :=
  ((0,[]),some (question default c (data.2,n)),tag family data,[n],[])

def key (a : Event) := (unpack a.1.2.1 : ℕ × ℕ)
def dataOf (a : Event) := (unpack (key a).2 : ℕ × ℕ)
def trialOf (a : Event) := a.1.2.2.1.getD 0 0

/-- Caller, original input, and proposed value. This is available immediately
after a negative answer, before the policy knows if it is permanent. -/
def output (e : ℕ) (a : Event) :=
  let d := dataOf a
  (d.1,d.2,value e (d.2,trialOf a))

def serve (family : ℕ) (c : Program) (other : Policy) : Policy := fun t x =>
  let a := top x.2
  if (key a).1 = family ∧ a.2.isSome = true then
    probe family c (dataOf a) (trialOf a + 1)
  else other t x

variable {p : Policy} {family e : ℕ} {c : Program} {data : ℕ × ℕ} {n : ℕ}

theorem probe_pr (family : ℕ) (c : Program) : Primrec₂ (probe family c) := by
  have key : Primrec (tag family) :=
    Primrec.encode.comp ((Primrec.const family).pair Primrec.encode)
  have q : Primrec (fun z : (ℕ × ℕ) × ℕ => question default c (z.1.2,z.2)) :=
    (question_pr _ _).comp ((Primrec.snd.comp .fst).pair .snd)
  exact (Primrec.const _).pair ((Primrec.option_some.comp q).pair
    ((key.comp .fst).pair ((Primrec.list_cons.comp .snd (.const [])).pair (.const []))))

theorem key_pr : Primrec key :=
  unpack_pr.comp (Primrec.fst.comp (.comp .snd .fst))
theorem data_pr : Primrec dataOf := unpack_pr.comp (.comp .snd key_pr)
theorem trial_pr : Primrec trialOf := (Primrec.list_getD 0).comp
  (Primrec.fst.comp (.comp .snd (.comp .snd .fst))) (.const 0)

theorem output_pr (e : ℕ) : Primrec (output e) :=
  (Primrec.fst.comp data_pr).pair ((Primrec.snd.comp data_pr).pair
    ((value_pr e).comp ((Primrec.snd.comp data_pr).pair trial_pr)))

theorem serve_comp (co : Computable₂ p) : Computable₂ (serve family c p) := by
  have a : Primrec (fun z : ℕ × Config => top z.2.2) := top_pr.comp (.comp .snd .snd)
  have check := (Primrec.eq.comp (Primrec.fst.comp (key_pr.comp a)) (.const family)).and
    (Primrec.eq.comp (Primrec.option_isSome.comp (.comp .snd a)) (.const true))
  have go := (probe_pr family c).comp (data_pr.comp a) (Primrec.succ.comp (trial_pr.comp a))
  have ans := Computable.cond check.decide.to_comp go.to_comp
    (show Computable (fun z : ℕ × Config => p z.1 z.2) from co)
  refine ans.of_eq ?_
  rintro ⟨t,x⟩
  simp [serve,Bool.cond_eq_ite]

/-- The monitor sends all refutations, immediate or delayed, through
the same entry point. No assumption about the negative branch is needed. -/
def Retries (p : Policy) (family : ℕ) (c : Program) :=
  ∀ t x y d n i, top x.2 = (entry y (probe family c d n),some i) →
    p t x = probe family c d (n+1)

theorem retries : Retries (serve family c p) family c := by
  intro t x y d n i h
  simp only [serve,h,dataOf,trialOf,key,entry,probe,tag,unpack_encode]
  simp

theorem output_eq (e : ℕ) (x : Config) :
    output e (entry x (probe family c data n),none) =
      (data.1,data.2,value e (data.2,n)) := by
  simp only [output,dataOf,key,trialOf,entry,probe,tag,unpack_encode]
  rfl

theorem handles_other {L A : Type} [Primcodable L] {r : Route} {codes : Dialogue.Codes}
    {src : Query.Source} {f : Dialogue.Play L A} {name : ℕ}
    (h : Handles p name r codes src f) (ne : (unpack name : ℕ × ℕ).1 ≠ family) :
    Handles (serve family c p) name r codes src f := by
  intro t x i addr yes
  simp only [serve,key,addr,ne,false_and,↓reduceIte]
  exact h t x i addr yes

end LIS.Full.TrialJump
