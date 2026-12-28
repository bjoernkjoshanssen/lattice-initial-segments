module
public import LatticeInitialSegments.MachineQuestion

/-! A permanent reply is realized at a real stage, with the old caller
again in control. In particular there is no fairness assumption about
the code that ran while the question was outstanding. -/
@[expose] public section
namespace LIS.Full

/-- Every prefix of a history was once the entire history. One step may
erase arbitrarily many entries but can write only one new last entry. -/
theorem Monitor.Run.appears {E : Type} {m : Monitor E} {h : ℕ → List E} (r : m.Run h)
    {p : List E} {s : ℕ} (a : p <+: h s) : ∃ u ≤ s, h u = p := by
  induction s with
  | zero => exact ⟨0,le_rfl,(a.eq_of_length_le (by simp [r.start])).symm⟩
  | succ s ih =>
    obtain ⟨e,step⟩ := r.step s
    have last : ∃ q b, q <+: h s ∧ h (s+1) = q ++ [b] := by
      rcases m.advance_cases s e (h s) with ⟨_,eq⟩ | ⟨q,c,l,old,_,_,eq⟩
      · exact ⟨_,_,List.prefix_refl _,step.trans eq⟩
      · exact ⟨q,_,by rw [old]; exact List.prefix_append _ _,step.trans eq⟩
    obtain ⟨q,b,pre,eq⟩ := last
    by_cases small : p.length ≤ q.length
    · rw [eq] at a
      have sub : p <+: q := by
        rcases List.prefix_or_prefix_of_prefix a (List.prefix_append q [b]) with f|f
        · exact f
        · rw [f.eq_of_length_le small]
      obtain ⟨u,le,hit⟩ := ih (sub.trans pre)
      exact ⟨u,Nat.le_succ_of_le le,hit⟩
    · exact ⟨s+1,le_rfl,(a.eq_of_length_le (by rw [eq,List.length_append,List.length_singleton]
                                               omega)).symm⟩

theorem Monitor.Run.later {E : Type} {m : Monitor E} {h : ℕ → List E}
    (r : m.Run h) {t : ℕ} {e : E} (kept : m.Permanent h (h t ++ [e])) :
    ∃ u > t, h u = h t ++ [e] ∧ m.Sound (h u) := by
  obtain ⟨sound,s,hp⟩ := kept
  obtain ⟨u,_,eq⟩ := r.appears hp
  refine ⟨u,?_,eq,eq.symm ▸ sound⟩
  by_contra! le
  have b := (r.retained sound (s := u) (by rw [eq]) t le).length_le
  simp at b

namespace Machine
open Dialogue
set_option synthInstance.maxSize 2048

/-- A positive entry at the top is the return point. An immediate yes
has kept the registers unchanged. A corrected no has restored them. -/
theorem positive_top {x : Config} {t : ℕ} {i : Instruction}
    (yes : (top (tick t x i).2).2.isSome = true) :
    (tick t x i).1.2 = (top (tick t x i).2).1.1.2 := by
  let v := view x.1.1 t
  let e := issue v t (entry x i)
  change (top (scan v t e x.2)).2.isSome = true at yes
  change (finish x i.1 (scan v t e x.2)).1.2 = (top (scan v t e x.2)).1.1.2
  rcases scan_cases v t e x.2 with ⟨_,eq⟩ | ⟨p,a,post,old,_,_,eq⟩
  · rw [eq,top_snoc] at yes
    have has : e.1.1.1.isSome = true := by
      change (supply v t e.1.1.1).isSome = true at yes
      cases g : e.1.1.1 with
      | none => rw [g] at yes; contradiction
      | some _ => rfl
    have lt : x.2.length < (x.2 ++ [e]).length := by simp
    simp only [eq,finish,lt,↓reduceIte,top_snoc,execute,pending,yes,has,Bool.not_true,
      Bool.and_false,Bool.cond_false,Bool.cond_true]
    rfl
  · have small : ¬ x.2.length < (p ++ [issue v t a.1]).length := by simp [old]
    simp only [eq,finish,small,↓reduceIte]

variable {next : Policy} {c : Computable₂ next}

/-- There is a real return stage. Every pending writer still has the
same rows as when the question was asked. Older rows may have grown. -/
theorem resume {t i : ℕ} {a : Entry} (prior : a.1.2 = (run next t).1.2)
    (kept : (Machine.watch (publication c)).Permanent (history next)
      (history next t ++ [(a,some i)])) :
    ∃ u > t, history next u = history next t ++ [(a,some i)] ∧
      (Machine.watch (publication c)).Sound (history next u) ∧
      (run next u).1.2 = (run next t).1.2 ∧
      ∀ w ∈ ((publication c).state t).now.pending,
        (publication c).rows w.key u = (publication c).rows w.key t := by
  obtain ⟨u,gt,eq,clean⟩ := (monitored c).later kept
  have last : top (history next u) = (a,some i) := by rw [eq,top_snoc]
  have same : (run next u).1.2 = (run next t).1.2 := by
    have ctrl : (run next u).1.2 = (top (history next u)).1.1.2 := by
      cases u with
      | zero => omega
      | succ s =>
        have yes : (top (history next (s+1))).2.isSome = true := by rw [last]; rfl
        exact positive_top (x := run next s) (t := s) (i := next s (run next s)) yes
    rw [ctrl,last]
    exact prior
  refine ⟨u,gt,eq,clean,same,?_⟩
  intro w mem
  have now : ((publication c).state u).now = ((publication c).state t).now :=
    congrArg control same
  have ready (s : ℕ) := ((publication c).reachable s).safe.current.ready
  exact (ready u w (now.symm ▸ mem)).trans (ready t w mem).symm

end Machine
end LIS.Full
