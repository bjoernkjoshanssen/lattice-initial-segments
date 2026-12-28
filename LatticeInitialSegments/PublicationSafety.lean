module
public import LatticeInitialSegments.TreeOwners

/-! Publication safety is an induction on real time, independent of
soundness of the current guesses. A revision changes no rows. The only
case adding a row is checked at the immutable node of the actual writer. -/
@[expose] public section
namespace LIS.Full.Splitting
open Guess Machine

private theorem empty_good (o : Node) : Good (table o) [] := by
  constructor
  · intro _ _ h; exact (Nat.not_lt_zero _ h).elim
  · intro _ _ _ _ h; exact (Nat.not_lt_zero _ h).elim
  · intro _ _ _ h; exact (Nat.not_lt_zero _ h).elim
  · intro _ _ _ _ h; exact (Nat.not_lt_zero _ h).elim

/-- Distinguish an actual write from a proposed instruction. In
particular, no writer is credited on a step that restores a checkpoint. -/
private def Change (r : Reg) (op : Op) (m : Memory) (i : ℕ) :=
  logs m i = logs r.1 i ∨
    let w := r.2.1.getD 0 (0,[])
    op.1 = 4 ∧ i = w.1 ∧ i < r.1.length ∧ logs m i = w.2 ++ op.2

private theorem act_change (r : Reg) (op : Op) (i : ℕ) : Change r op (act r op).1 i := by
  unfold act
  split
  · left
    unfold install
    split
    · exact congrFun (logs_install r.1) i
    · rfl
  split
  · left; unfold retire; split <;> rfl
  split
  · left; unfold enter; split <;> rfl
  split
  · rename_i write
    let w := r.2.1.getD 0 (0,[])
    dsimp only [publish]
    split
    · exact .inl rfl
    by_cases hi : i = w.1
    · subst i
      by_cases bound : w.1 < r.1.length
      · right
        refine ⟨write,rfl,bound,?_⟩
        change logs (r.1.set w.1 (w.2 ++ op.2)) w.1 = _
        rw [logs_publish bound]
        simp [Writer.publish,w]
      · left
        rw [List.set_eq_of_length_le (le_of_not_gt bound)]
    · left
      change logs (r.1.set w.1 (w.2 ++ op.2)) i = _
      simp only [logs,List.getD_eq_getElem?_getD,List.getElem?_set_ne (Ne.symm hi)]
  · exact .inl rfl

private theorem tick_change (t : ℕ) (x : Config) (ins : Instruction) (i : ℕ) :
    Change x.1 ins.1 (tick t x ins).1.1 i := by
  unfold tick cycle finish
  split
  · simp only [execute,Bool.cond_eq_ite]
    split
    · exact .inl rfl
    split
    · exact .inl rfl
    · exact act_change _ _ _
  · exact .inl rfl

variable {p : Policy} {t s i : ℕ} {o : Node}

/-- All identifiers and all real stages, including those that will
disappear from the permanent history. No liveness premise is used. -/
theorem Checked.good (h : Checked p) (t i : ℕ) :
    Good (table (owner p t i)) (logs (run p t).1.1 i) := by
  induction t with
  | zero => exact empty_good _
  | succ t ih =>
    have changeLog : Change (run p t).1 (p t (run p t)).1 (run p (t+1)).1.1 i :=
      tick_change t _ _ _
    rcases changeLog with same|⟨write,key,hi,eq⟩
    · rw [same]
      by_cases hi : i < (run p t).1.1.length
      · rw [owner_stable hi (Nat.le_succ _)]
        exact ih
      have nil : logs (run p t).1.1 i = [] :=
        (reachable p t).safe.unused _ (le_of_not_gt hi)
      rw [nil]
      exact empty_good _
    · rw [owner_stable hi (Nat.le_succ _),eq,key]
      exact h t (run p t) write

/-- Once an identifier is assigned, the finite laws at its node hold
at *every* stage. All earlier snapshots before allocation are empty. -/
theorem Checked.all (h : Checked p) (hp : Computable₂ p)
    (hi : i < (run p t).1.1.length) (name : owner p t i = o) (s : ℕ) :
    Good (table o) ((publication hp).rows i s) := by
  by_cases hs : i < (run p s).1.1.length
  · have e : owner p s i = o :=
      (owner_stable hs (le_max_left s t)).symm.trans
        ((owner_stable hi (le_max_right s t)).trans name)
    rw [← e]
    exact h.good s i
  · have nil : (publication hp).rows i s = [] :=
      (reachable p s).safe.unused _ (le_of_not_gt hs)
    rw [nil]
    exact empty_good _

end LIS.Full.Splitting
