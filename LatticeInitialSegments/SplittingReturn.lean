module
public import LatticeInitialSegments.SplittingPolicy

/-! The actual return in the monitored run. No bound on provisional
work is used, only the bound on replies on the permanent history. -/
@[expose] public section
namespace LIS.Full.Splitting.Engine
open Guess Dialogue Machine Encodable
attribute [local instance] coding
set_option synthInstance.maxSize 2048

variable {o : Node} {p : Policy} {t u : ℕ} {j caller : ℕ}
  {r : Route} {src : Query.Source} {a : Request (Stage o)} {M : Engine}

structure Returned (M : Engine) (hp : Computable₂ p) (j caller : ℕ)
    (r : Route) (src : Query.Source) (a : Request (Stage o)) (t u : ℕ) : Prop where
  later : t < u
  clean : (Machine.watch (publication hp)).Sound (history p u)
  same : out p u = out p t
  key : TrialJump.key (top (history p u)) = (j,encode (save caller r src a))
  negative : (top (history p u)).2 = none
  bound : (tape (top (history p u))).length ≤
    7 * ((Switch.space o).level (height a)).length ^ 2
  count : (history p u).length = (history p t).length + (tape (top (history p u))).length + 1
  pile : (run p u).1.2 = (bif (top (history p u)).1.1.1.isSome then
    (freeze (run p t).1).2 else (run p t).1.2)
  bases : ∀ w ∈ ((publication hp).state t).now.pending,
    (publication hp).rows w.key u = (publication hp).rows w.key t
  question : (top (history p u)).1.1.1 =
    Machine.ask r (M.codes o) src (M.result (top (history p u)))
  status : Result (table o) a (evidence src ((publication hp).parent r).rows)
    True (M.typed a (tape (top (history p u))))

variable {hp : Computable₂ p}

theorem Returned.data (h : M.Returned hp j caller r src a t u) :
    ticket (top (history p u)) = save caller r src a := by
  rw [ticket,h.key,unpack_encode]

theorem Returned.output (h : M.Returned hp j caller r src a t u) :
    M.result (top (history p u)) = numbered (M.typed a (tape (top (history p u)))) := by
  rw [result,h.data]
  exact M.toSelectors.batch_eq _ _

/-- The parent may have acquired new rows during the call. All writers
already pending at entry still have exactly their saved rows on exit. -/
theorem finish (handler : M.Handles j p) (hp : Computable₂ p)
    (good : Good (table o) a.1) (legal : (Switch.space o).Legal a.2.1)
    (len : a.2.1.length < a.1.length)
    (clean : (Machine.watch (publication hp)).Sound (history p t))
    (first : p t (run p t) = M.invoke j (save caller r src a) []) :
    ∃ u, M.Returned hp j caller r src a t u := by
  rw [M.invoke_eq] at first
  have d := extend_drives _ (M.correct o) a good legal len
  obtain ⟨s,le,h,_,b,n,same,stay,last,perm,res⟩ :=
    complete hp (M.correctCodes o) (M.handles_call handler caller r src a) clean first
      (Cursor.start d)
  obtain ⟨hist,sound,reg⟩ := final_step hp last perm
  let cmd := M.typed a h
  let opt := Machine.ask r (M.codes o) src cmd
  have event : top (history p (s+1)) =
      (((opt,(run p t).1.2),tag j (save caller r src a),h,out p t),none) := by
    rw [hist,top_snoc]
    change (((opt,(run p s).1.2),tag j (save caller r src a),h,out p s ++ []),none) = _
    rw [same,stay,List.append_nil]
  have tapeEq : tape (top (history p (s+1))) = h := by rw [event]; rfl
  have ctrl : (run p (s+1)).1 =
      (bif opt.isSome then freeze (run p s).1 else (run p s).1) := by
    rw [reg]
    change (bif (opt.isSome && !false) then freeze (run p s).1 else
      bif opt.isSome then (run p s).1 else act (run p s).1 (0,[])) = _
    cases opt.isSome <;> rfl
  have key : TrialJump.key (top (history p (s+1))) = (j,encode (save caller r src a)) := by
    simp only [event,TrialJump.key,tag,unpack_encode]
  refine ⟨s+1,Nat.lt_succ_of_le le,sound,?_,key,by rw [event],?_,?_,?_,?_,?_,?_⟩
  · unfold out
    rw [event]; rfl
  · rw [tapeEq]
    exact b.trans (Nat.mul_le_mul_left _ (tasks_length (table o) _ _ _))
  · rw [tapeEq,hist,List.length_append,List.length_singleton,← n]
    rfl
  · rw [ctrl,event]
    change (bif opt.isSome then freeze (run p s).1 else (run p s).1).2 =
      (bif opt.isSome then (freeze (run p t).1).2 else (run p t).1.2)
    cases opt.isSome <;> simp [freeze,same]
  · intro w mem
    have now : ((publication hp).state s).now = ((publication hp).state t).now :=
      congrArg Machine.control same
    have ready (v : ℕ) := ((publication hp).reachable v).safe.current.ready
    refine Eq.trans ?_ ((ready s w (now.symm ▸ mem)).trans (ready t w mem).symm)
    change logs (run p (s+1)).1.1 w.key = logs (run p s).1.1 w.key
    rw [ctrl]
    cases opt.isSome <;> rfl
  · have ans : M.result (top (history p (s+1))) = numbered cmd := by
      rw [result,ticket,key,unpack_encode,tapeEq]
      exact M.toSelectors.batch_eq _ _
    rw [ans,ask_numbered,event]
  · rw [tapeEq]
    exact res

end LIS.Full.Splitting.Engine
