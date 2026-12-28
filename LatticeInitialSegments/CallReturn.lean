module
public import LatticeInitialSegments.ResumeStage
public import LatticeInitialSegments.MachineLimit

/-! A local controller may be called from any sound instruction prefix.
Reserve a return address for the request. A positive reply at this address
resumes the controller. Nothing is assumed of the policy on a provisional
negative branch, including its running time or its choice of publications. -/
@[expose] public section
namespace LIS.Full.Machine
open Dialogue
set_option synthInstance.maxSize 2048

variable {L A : Type} [Primcodable L]

def call (tag : ℕ) (r : Route) (codes : Codes) (src : Query.Source) (f : Play L A)
    (h : List ℕ) : Instruction := ((0,[]),Machine.ask r codes src (f h),tag,h,[])

/-- The policy need only recognize a positive answer at this address. -/
def Handles (next : Policy) (tag : ℕ) (r : Route) (codes : Codes) (src : Query.Source)
    (f : Play L A) :=
  ∀ (t : ℕ) (x : Config) (i : ℕ), (top x.2).1.2.1 = tag → (top x.2).2 = some i →
    next t x = call tag r codes src f ((top x.2).1.2.2.1 ++ [i])

def dispatch (tag : ℕ) (r : Route) (codes : Codes) (src : Query.Source)
    (f : Play L A) (other : Policy) : Policy := fun t x =>
  let e := top x.2
  if e.1.2.1 = tag ∧ e.2.isSome = true then
    call tag r codes src f (e.1.2.2.1 ++ [e.2.getD 0])
  else other t x

theorem handles_dispatch (tag : ℕ) (r : Route) (codes : Codes) (src : Query.Source)
    (f : Play L A) (other : Policy) :
    Handles (dispatch tag r codes src f other) tag r codes src f := by
  intro t x i name answer
  simp [dispatch,name,answer]

variable {next : Policy} {tag : ℕ} {r : Route} {codes : Codes} {src : Query.Source}
  {f : Play L A}

theorem call_comp [Primcodable A] (hf : Computable f) :
    Computable (call tag r codes src f) := by
  have q := (ask_pr (L := L) (A := A)).to_comp.comp
    ((Computable.const (r,codes,src)).pair hf)
  have n : Computable (fun h : List ℕ => (tag,h,([] : Word))) :=
    (Computable.const tag).pair (Computable.id.pair (.const []))
  exact (Computable.const ((0,[]) : Op)).pair (q.pair n)

theorem dispatch_comp [Primcodable A] (hf : Computable f) (c : Computable₂ next) :
    Computable₂ (dispatch tag r codes src f next) := by
  let T := ℕ × Config
  have e : Primrec (fun z : T => top z.2.2) := top_pr.comp (.comp .snd .snd)
  have note := Primrec.snd.comp (Primrec.fst.comp e)
  have key := Primrec.fst.comp note
  have a := Primrec.snd.comp e
  have test := (Primrec.eq.comp key (.const tag)).and
    (Primrec.eq.comp (Primrec.option_isSome.comp a) (.const true))
  have h := Primrec.list_concat.comp (Primrec.fst.comp (Primrec.snd.comp note))
    (Primrec.option_getD.comp a (.const 0))
  have go := (call_comp (tag := tag) (r := r) (codes := codes) (src := src) hf).comp h.to_comp
  have result := Computable.cond test.decide.to_comp go (show Computable (fun z : T =>
    next z.1 z.2) from c)
  refine result.of_eq ?_
  rintro ⟨t,x⟩
  simp [dispatch,Bool.cond_eq_ite]

variable [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  {d : ℕ} {P : Code.Presentation L d}
  {o : Word} {k : L} {R : Evidence → A → Prop} {cap : ℕ} {hist : List ℕ}

/-- On the permanent history each positive reply costs exactly one
instruction. At the final question both the physical stem and the
caller's pending and available writers are unchanged. -/
theorem complete (c : Computable₂ next) (ok : CorrectCodes P codes)
    (handler : Handles next tag r codes src f)
    {t : ℕ} (clean : (Machine.watch (publication c)).Sound (history next t))
    (atCall : next t (run next t) = call tag r codes src f hist)
    (g : Cursor P o k R (evidence src ((publication c).parent r).rows) f cap hist) :
    ∃ u ≥ t, ∃ h, hist <+: h ∧ h.length ≤ cap ∧
      (history next u).length + hist.length = (history next t).length + h.length ∧
      (run next u).1.2 = (run next t).1.2 ∧ out next u = out next t ∧
      next u (run next u) = call tag r codes src f h ∧
      (Machine.watch (publication c)).Permanent (history next)
        (history next u ++ [(entry (run next u) (next u (run next u)),none)]) ∧
      Status P o k R (evidence src ((publication c).parent r).rows) True (f h) := by
  have fuel : cap ≤ hist.length + (cap - hist.length) := by omega
  generalize cap - hist.length = n at fuel
  induction n using Nat.strong_induction_on generalizing t hist with
  | ind n ih =>
    let a := entry (run next t) (next t (run next t))
    have question : (next t (run next t)).2.1 = Machine.ask r codes src (f hist) := by
      rw [atCall]; rfl
    obtain ⟨tape,done|⟨i,kept,g',lt⟩⟩ :=
      Machine.resolve c ok g clean question (by rw [atCall]; rfl)
    · exact ⟨t,le_rfl,hist,List.prefix_refl _,g.bound,rfl,rfl,rfl,atCall,done⟩
    obtain ⟨s,ts,eq,stable,ctrl,_⟩ := resume (a := a) rfl kept
    have last : top (history next s) = (a,some i) := by rw [eq,top_snoc]
    have addr : a.2.1 = tag := by dsimp only [a]; rw [atCall]; rfl
    have here : next s (run next s) = call tag r codes src f (hist ++ [i]) := by
      have topEq : top (run next s).2 = (a,some i) := last
      rw [handler s _ i (by rw [topEq]; exact addr) (by rw [topEq]),topEq]
      exact congrArg (call tag r codes src f) (congrArg (fun v => v ++ [i]) tape)
    have equal : out next s = out next t := by
      unfold out
      rw [last]
      change stem (top (history next t)) ++ (next t (run next t)).2.2.2.2 = _
      rw [atCall]; exact List.append_nil _
    obtain ⟨u,us,h,sub,len,num,same,stay,tail⟩ :=
      ih (n-1) (by omega) stable here g' (by simp; omega)
    refine ⟨u,ts.le.trans us,h,(List.prefix_append _ _).trans sub,len,?_,
      same.trans ctrl,stay.trans equal,tail⟩
    rw [eq,List.length_append,List.length_singleton,List.length_append,List.length_singleton] at num
    omega

end LIS.Full.Machine
