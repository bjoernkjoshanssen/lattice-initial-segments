module
public import LatticeInitialSegments.ExtensionPolicy

/-! A question at the end of a sound history can be used outside the
splitting controller. Its permanent reply is determined by the existence
of a finite witness anywhere in the publication run. -/
@[expose] public section
namespace LIS.Full.Machine
open Encodable
set_option synthInstance.maxSize 2048

variable {p : Policy} {t : ℕ}

theorem poll (c : Computable₂ p) (clean : (watch (publication c)).Sound (history p t))
    {i : Instruction} (ins : p t (run p t) = i) :
    let pub := publication c
    let a := entry (run p t) i
    let keep := fun reply => (watch pub).Permanent (history p) (history p t ++ [(a,reply)])
    (keep none ∧ ∀ s, supply (reader pub s) s i.2.1 = none) ∨
      ∃ s j, keep (some j) ∧ supply (reader pub s) s i.2.1 = some j := by
  intro pub a keep
  let reply := fun s => supply (reader pub s) s i.2.1
  have pre : history p t ++ [(a,reply t)] <+: history p (t+1) := by
    rw [recorded c clean,ins]
    exact List.prefix_refl _
  rcases (monitored c).settle_next clean pre with ⟨valid,kept⟩ | ⟨s,_,bad,kept⟩
  · cases g : reply t with
    | some j =>
      rw [g] at kept
      exact .inr ⟨t,j,kept,g⟩
    | none =>
      rw [g] at kept valid
      refine .inl ⟨kept,fun s => ?_⟩
      have no : (reply s).isSome = false := valid s
      exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp no)
  · have pos : (reply s).isSome = true := (Bool.and_eq_true_iff.mp
      (show (!((reply t).isSome) && (reply s).isSome) = true from bad)).2
    obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp pos
    change keep (reply s) at kept
    rw [hj] at kept
    exact .inr ⟨s,j,kept,hj⟩

variable {Q : Type} [Primcodable Q] {c : Program}
  {test : Q → List Rows → Query.Answer → Prop}

def question (r : Route) (c : Program) (q : Q) : Question := (r,false,c,encode q)

theorem question_pr (r : Route) (c : Program) : Primrec (question (Q := Q) r c) :=
  (Primrec.const r).pair ((Primrec.const false).pair ((Primrec.const c).pair Primrec.encode))

theorem supply_question (v : Reader) (s : ℕ) (r : Route) (q : Q) :
    supply v s (some (question r c q)) = Query.reply Query.Answer c (v r,s,q) :=
  Query.reply_encoded _ _ _ _

/-- The positive case retains the actual answer. The negative case rules
out witnesses even in rows published after the question was first asked. -/
theorem poll_question (comp : Computable₂ p) (clean : (watch (publication comp)).Sound (history p t))
    {i : Instruction} (ins : p t (run p t) = i) (ok : Query.Accepts c test)
    {r : Route} {q : Q} (asked : i.2.1 = some (question r c q)) :
    let pub := publication comp
    let a := entry (run p t) i
    let keep := fun reply => (watch pub).Permanent (history p) (history p t ++ [(a,reply)])
    (keep none ∧ ¬ Query.Found test (pub.parent r).rows q) ∨
      ∃ s l w, keep (some (encode w)) ∧ l <+: (pub.parent r).rows s ∧ test q l w := by
  intro pub a keep
  rcases poll comp clean ins with ⟨kept,no⟩ | ⟨s,j,kept,yes⟩
  · refine .inl ⟨kept,?_⟩
    rcases ok.reply_stable (pub.parent r).inc q with h|⟨s,l,w,_,_,hit⟩
    · exact h.1
    specialize no s
    rw [asked,supply_question] at no
    have := no.symm.trans (hit s le_rfl)
    contradiction
  · rw [asked,supply_question] at yes
    obtain ⟨l,w,pre,h,rfl⟩ := ok.reply_sound yes
    exact .inr ⟨s,l,w,kept,pre,h⟩

end LIS.Full.Machine
