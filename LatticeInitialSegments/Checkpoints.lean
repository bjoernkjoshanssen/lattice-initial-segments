module
public import LatticeInitialSegments.Revision
public import LatticeInitialSegments.Suspension

/-! Relate the oldest-first scan of the real-stage history to the
newest-first stack of suspended writers. -/
@[expose] public section
namespace LIS.Full.Monitor
variable {E α : Type} (m : Monitor E)

/-- The scan either appends an instruction or replaces the first refuted
answer, dropping every instruction that depended on it. -/
theorem advance_cases (s : ℕ) (next : E) (events : List E) :
    ((∀ e ∈ events, m.bad s e = false) ∧ m.advance s next events = events ++ [next]) ∨
    ∃ pre e post, events = pre ++ e :: post ∧ (∀ a ∈ pre, m.bad s a = false) ∧
      m.bad s e = true ∧ m.advance s next events = pre ++ [m.fix s e] := by
  induction events with
  | nil => exact .inl ⟨by simp,rfl⟩
  | cons e rest ih =>
    cases h : m.bad s e with
    | true => exact .inr ⟨[],e,rest,rfl,by simp,h,by simp [advance,h]⟩
    | false =>
      rcases ih with ⟨g,t⟩ | ⟨pre,a,post,eq,g,b,t⟩
      · exact .inl ⟨by simpa [h] using g,by simp [advance,h,t]⟩
      · exact .inr ⟨e :: pre,a,post,by rw [eq]; rfl,by simpa [h] using g,b,by simp [advance,h,t]⟩

/-- Negative answers carry the control state from before the provisional exit. -/
def stack (save : E → Option (Control α)) (events : List E) :=
  (events.filterMap save).reverse

theorem stack_suspend {save : E → Option (Control α)} {e : E} {c : Control α}
    (he : save e = some c) (events : List E) :
    stack save (events ++ [e]) = c :: stack save events := by
  simp [stack,he]

/-- At any stage with a refutation, the scan determines a legal restoration
that keeps the live log and the identifier supply. All writers restored by
that action can use their previously saved bases without rechecking them. -/
theorem restore_first {save : E → Option (Control α)} {s : State α} {events : List E}
    (run : s.Reachable) (sync : s.saved = stack save events)
    (t : ℕ) (next : E)
    (tracked : ∀ e, m.bad t e = true → ∃ c, save e = some c ∧ save (m.fix t e) = none)
    (bad : ∃ e ∈ events, m.bad t e = true) :
    ∃ pre e post c, events = pre ++ e :: post ∧ (∀ a ∈ pre, m.bad t a = false) ∧
      m.bad t e = true ∧ save e = some c ∧
      Step s ⟨s.fresh,s.log,c,stack save (m.advance t next events)⟩ ∧
      ∀ r ∈ c.pending, s.log r.key = r.base := by
  obtain ⟨a,ha,ba⟩ := bad
  rcases m.advance_cases t next events with ⟨clean,_⟩ | ⟨pre,e,post,eq,g,b,update⟩
  · exact Bool.noConfusion ((clean a ha).symm.trans ba)
  obtain ⟨c,ce,cf⟩ := tracked e b
  refine ⟨pre,e,post,c,eq,g,b,ce,?_⟩
  have old : s.saved = stack save post ++ c :: stack save pre := by
    rw [sync,eq]
    simp [stack,ce]
  have new : stack save (m.advance t next events) = stack save pre := by
    rw [update]
    simp [stack,cf]
  rw [new]
  cases s with
  | mk n l now saved =>
    change saved = _ at old
    subst saved
    exact ⟨Step.restore _,State.Reachable.resume run⟩

end LIS.Full.Monitor
