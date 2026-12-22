module
public import LatticeInitialSegments.NumberedRun

/-! The payload at a true-path switch is the final composite at the
preceding level, even when the switch itself has to be corrected. -/
@[expose] public section
namespace LIS.Guess

theorem saved_unique {w v u : History} {j k : Bool} {E F : Condition}
    (a : Saved w v j E) (b : Saved w u k F) (l : v.length = u.length) : E = F := by
  have e : v ++ [(j,E)] = u ++ [(k,F)] := by
    rcases List.prefix_or_prefix_of_prefix a b with g|g
    · exact g.eq_of_length (by simp [l])
    · exact (g.eq_of_length (by simp [l])).symm
  exact congrArg Prod.snd (List.cons.inj (List.append_inj e l).2).1

namespace Trace
variable {R : Test} {req : Requirement} (H : Trace R req)

theorem final_phase (i : ℕ) : (H.state (H.time i)).phase = false := by
  cases i with
  | zero => exact H.run.phase
  | succ i => exact (H.last_spec i).2.2.2.1

theorem recorded {i t : ℕ} (lt : H.time i < t) :
    ∃ j, Saved (H.state t).stack (H.state (H.time i)).stack j (H.final i) := by
  induction t,lt using Nat.le_induction with
  | base =>
    exact (H.next _).record _ _ (.inl ⟨rfl,H.final_phase _,rfl⟩)
      (H.run.permanent (H.final_bits i) _ (Nat.le_succ _))
  | succ t l ih =>
    exact (H.next _).record _ _ (.inr ih)
      (H.run.permanent (H.final_bits i) _ (by omega))

theorem last_length (n : ℕ) : (H.state (H.last n)).stack.length = n+1 := by
  simpa [bits] using congrArg List.length (H.last_spec n).1

theorem final_saved {i n : ℕ} (le : i ≤ n) :
    ∃ v j, Saved (H.state (H.last n)).stack v j (H.final i) ∧ v.length = i := by
  have len : (H.state (H.time i)).stack.length = i := by
    simpa [bits] using congrArg List.length (H.final_bits i)
  have l : H.time i ≤ H.last n := by
    cases i with
    | zero => exact Nat.zero_le _
    | succ i => exact H.last_strict le
  have ne : H.time i ≠ H.last n := by
    intro e
    rw [e,H.last_length] at len
    omega
  obtain ⟨j,h⟩ := H.recorded (lt_of_le_of_ne l ne)
  exact ⟨_,j,h,len⟩

end Trace
end LIS.Guess
