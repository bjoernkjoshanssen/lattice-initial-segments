module
public import LatticeInitialSegments.CurrentPreimage
public import LatticeInitialSegments.MachineOrdinary
public import LatticeInitialSegments.JumpCall

/-! Restore the route saved immediately before a failed switch. Pop one
younger writer per tick and keep monitoring the older questions. If the
fixed programs have not yet supplied enough rows, wait for the next tick.
The same routine with no pops prepares a fresh switch. -/
@[expose] public section
namespace LIS.Full.Repair
open Encodable Machine Guess
set_option synthInstance.maxSize 2048

def writer (f : Frame) := bif f.2.isSome then none else some f.1
def active (r : Route) := r.2.filterMap writer

theorem active_pr : Primrec active := by
  have h : Primrec writer := Primrec.cond (Primrec.option_isSome.comp .snd) (.const none)
    (Primrec.option_some.comp .fst)
  exact Primrec.listFilterMap (g := fun _ => writer) .snd (h.comp .snd)

@[simp] theorem active_fixed (r : Route) (c : Program) : active (push r (fixed c)) = active r := by
  simp [active,push,writer,fixed]

@[simp] theorem active_growing (r : Route) (j : ℕ) :
    active (push r (growing j)) = j :: active r := by
  simp [active,push,writer,growing]

/-- Caller, node in the diagram and route to retain. -/
abbrev Target := ℕ × Node × Route

def tag (family : ℕ) (d : Target) := encode (family,encode d)

def emit (family : ℕ) (d : Target) (op : ℕ) (tape : Word) : Instruction :=
  ((op,[]),none,tag family d,tape,[])

def answer (w : Option Word) : Word := Option.casesOn w ([] : Word) fun x => [encode x]

noncomputable def step (family : ℕ) (d : Target) : Policy := fun t x =>
  if (active d.2.2).length < x.1.2.2.length then emit family d 2 []
  else emit family d 0 (answer (Switch.inverse d.2.1 (view x.1.1 t d.2.2) (stem (top x.2))))

def target (a : Event) := (unpack (TrialJump.key a).2 : Target)

def waiting (family : ℕ) (a : Event) :=
  decide ((TrialJump.key a).1 = family ∧ a.1.2.2.1 = [] ∧ a.2 = none)

noncomputable def serve (family : ℕ) (other : Policy) : Policy := fun t x =>
  let a := top x.2
  bif waiting family a then step family (target a) t x else other t x

theorem emit_pr (family : ℕ) (op : ℕ) :
    Primrec₂ (fun d => emit family d op) := by
  have addr : Primrec (tag family) :=
    Primrec.encode.comp ((Primrec.const family).pair Primrec.encode)
  exact (Primrec.const _).pair ((Primrec.const none).pair ((addr.comp .fst).pair
    (Primrec.snd.pair (.const []))))

theorem answer_pr : Primrec answer :=
  Primrec.option_casesOn (g := fun _ w => [encode w]) .id (.const [])
    (Primrec.list_cons.comp (.comp .encode .snd) (.const []))

theorem step_comp (family : ℕ) : Computable
    (fun z : Target × ℕ × Config => step family z.1 z.2.1 z.2.2) := by
  let T := Target × ℕ × Config
  have d : Primrec (fun z : T => z.1.2) := .comp .snd .fst
  have x : Primrec (fun z : T => z.2.2) := .comp .snd .snd
  have r := Primrec.snd.comp d
  have v := view_pr.comp ((Primrec.fst.comp (Primrec.fst.comp x)).pair
    ((Primrec.fst.comp .snd).pair r))
  have w := stem_pr.comp (top_pr.comp (.comp .snd x))
  have pop := Primrec.nat_lt.comp (Primrec.list_length.comp (active_pr.comp r))
    (Primrec.list_length.comp (.comp .snd (.comp .snd (.comp .fst x))))
  have l := Switch.inverse_comp.comp ((Primrec.fst.comp d).pair (v.pair w)).to_comp
  have out := (emit_pr family 0).to_comp.comp Computable.fst (answer_pr.to_comp.comp l)
  have result := Computable.cond pop.decide.to_comp
    ((emit_pr family 2).to_comp.comp .fst (.const [])) out
  refine result.of_eq ?_
  intro z
  simp [step,Bool.cond_eq_ite]

theorem waiting_pr (family : ℕ) : Primrec (waiting family) :=
  ((Primrec.eq.comp (Primrec.fst.comp TrialJump.key_pr) (.const family)).and
    ((Primrec.eq.comp (.comp .fst (.comp .snd (.comp .snd .fst))) (.const [])).and
      (Primrec.eq.comp .snd (.const none)))).decide

theorem target_pr : Primrec target := unpack_pr.comp (.comp .snd TrialJump.key_pr)

variable {family : ℕ} {p : Policy}

theorem serve_comp (co : Computable₂ p) : Computable₂ (serve family p) := by
  have a : Primrec (fun z : ℕ × Config => top z.2.2) := top_pr.comp (.comp .snd .snd)
  have go := (step_comp family).comp ((target_pr.comp a).to_comp.pair Computable.id)
  exact Computable.cond ((waiting_pr family).comp a).to_comp go
    (show Computable (fun z : ℕ × Config => p z.1 z.2) from co)

def Continues (p : Policy) (family : ℕ) :=
  ∀ t x d, (top x.2).1.2.1 = tag family d → (top x.2).1.2.2.1 = [] →
    (top x.2).2 = none → p t x = step family d t x

theorem continues : Continues (serve family p) family := by
  intro t x d name tape neg
  simp only [serve,waiting,target,TrialJump.key,name,tape,neg,tag,unpack_encode]
  simp

theorem retries {j : ℕ} {c : Program} (h : TrialJump.Retries p j c) :
    TrialJump.Retries (serve family p) j c := by
  intro t x y d n i hit
  have off : waiting family (top x.2) = false := by simp [waiting,hit]
  simp only [serve,off,Bool.cond_false]
  exact h t x y d n i hit

end LIS.Full.Repair
