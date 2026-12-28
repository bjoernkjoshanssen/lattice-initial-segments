module
public import LatticeInitialSegments.ExtensionPolicy

/-! Ordinary instructions from a sound history take effect in one real
step. Their commitments and the resulting history are permanent. -/
@[expose] public section
namespace LIS.Full.Machine
set_option synthInstance.maxSize 2048

variable {p : Policy} {t : ℕ}

theorem ordinary (c : Computable₂ p) (clean : (watch (publication c)).Sound (history p t))
    {op : Op} {tag : ℕ} {tape : List ℕ} {suffix : Word}
    (ins : p t (run p t) = (op,none,tag,tape,suffix)) :
    (watch (publication c)).Sound (history p (t+1)) ∧
    (run p (t+1)).1 = act (run p t).1 op ∧
    out p (t+1) = out p t ++ suffix ∧
    top (history p (t+1)) = (((none,(run p t).1.2),tag,tape,out p t ++ suffix),none) := by
  have h := recorded c clean
  rw [ins] at h
  let a := entry (run p t) (op,none,tag,tape,suffix)
  change history p (t+1) = history p t ++ [(a,none)] at h
  have sound : (watch (publication c)).Sound (history p (t+1)) := by
    rw [h]
    exact clean.snoc (fun _ => rfl)
  have last : top (history p (t+1)) = (a,none) := by rw [h,top_snoc]
  have keep : (watch (publication c)).Permanent (history p)
      (history p t ++ [(entry (run p t) (p t (run p t)),none)]) := by
    rw [ins]
    exact ⟨h ▸ sound,t+1,by rw [h]⟩
  refine ⟨sound,(final_step c ins keep).2.2,?_,last⟩
  unfold out
  rw [last]
  rfl

/-- The event at the end of a sound history yields a permanent commitment. -/
theorem sound_top (c : Computable₂ p) (clean : (watch (publication c)).Sound (history p t))
    (pos : 0 < t) : Kept c (top (history p t)) := by
  refine ⟨history p t,⟨clean,t,List.prefix_refl _⟩,?_⟩
  have nonempty : history p t ≠ [] := by
    cases t with
    | zero => omega
    | succ t =>
      obtain ⟨a,h⟩ := (monitored c).step t
      rw [h]
      rcases (watch (publication c)).advance_cases t a (history p t) with
        ⟨_,eq⟩|⟨_,_,_,_,_,_,eq⟩ <;> simp [eq]
  generalize history p t = l at *
  induction l using List.reverseRecOn with
  | nil => contradiction
  | append_singleton l a _ => simp [top_snoc]

end LIS.Full.Machine
