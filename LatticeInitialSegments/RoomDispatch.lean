module
public import LatticeInitialSegments.RoomProgram

/-! A single handler dispatches recursive calls. The lower-level handler
takes precedence for every correction, at any depth. The surrounding
policy sees the final reply at tag j + 4. -/
@[expose] public section
namespace LIS.Full.Splitting.Cover
open Guess Dialogue Machine Encodable
set_option synthInstance.maxSize 4096

variable (M : Engine) (j : ℕ) (other : Policy)

noncomputable def drive : Policy := fun t x =>
  let v := top x.2
  let k := TrialJump.key v
  let a : Reply × Work := unpack k.2
  if k.1 = j then follow j (ticket v) (M.result v)
  else if k.1 = j+1 then visit j (unpack k.2) x.1.1
  else if k.1 = j+2 then M.invoke j (ticket v) []
  else if k.1 = j+3 then returning j a.1 a.2
  else if k.1 = j+5 then note (0,[]) (j+5) 0
  else other t x

noncomputable def policy : Policy := M.serve j (drive M j other)

theorem policy_comp (h : Computable₂ other) : Computable₂ (policy M j other) := by
  apply M.serve_comp
  let T := ℕ × Config
  have v : Primrec (fun z : T => top z.2.2) := top_pr.comp (.comp .snd .snd)
  have k := TrialJump.key_pr.comp v
  have d := (ticket_pr.comp v).to_comp
  have s := Primrec.snd.comp k
  have test (i : ℕ) := (Primrec.eq.comp (Primrec.fst.comp k) (.const i)).decide.to_comp
  have a := (unpack_pr (A := Reply × Work)).comp s
  have one := (follow_pr j).to_comp.comp d (M.result_comp.comp v.to_comp)
  have two := (visit_comp j).comp (unpack_pr.comp s).to_comp (.comp .fst (.comp .fst .snd))
  have three := (M.invoke_comp j).comp d (.const [])
  have four := (returning_pr j).to_comp.comp (.comp .fst a.to_comp) (.comp .snd a.to_comp)
  have five := Computable.cond (test (j+5)) (.const (note (0,[]) (j+5) 0))
    (show Computable (fun z : T => other z.1 z.2) from h)
  refine (Computable.cond (test j) one (Computable.cond (test (j+1)) two
    (Computable.cond (test (j+2)) three (Computable.cond (test (j+3)) four five)))).of_eq ?_
  intro z
  simp only [drive,Bool.cond_eq_ite,decide_eq_true_eq,ticket]

structure Handler (p : Policy) : Prop where
  yes : M.Handles j p
  exit : ∀ t x, (TrialJump.key (top x.2)).1 = j → (top x.2).2 = none →
    p t x = follow j (ticket (top x.2)) (M.result (top x.2))
  descend : ∀ t x (q : Packet), TrialJump.key (top x.2) = (j+1,encode q) →
    p t x = visit j q x.1.1
  start : ∀ t x (d : Ticket), TrialJump.key (top x.2) = (j+2,encode d) →
    p t x = M.invoke j d []
  ascend : ∀ t x (b : Reply) (w : Work), TrialJump.key (top x.2) = (j+3,encode (b,w)) →
    p t x = returning j b w

theorem handler : Handler M j (policy M j other) := by
  refine ⟨M.handles _ _,?_,?_,?_,?_⟩
  · intro t x h a
    simp [policy,Engine.serve,drive,h,a]
  · intro t x q h
    simp [policy,Engine.serve,drive,h]
  · intro t x d h
    simp [policy,Engine.serve,drive,ticket,h]
  · intro t x b w h
    simp only [policy,Engine.serve,drive,h,unpack_encode]
    simp

theorem deliver {t : ℕ} {x : Config} {b : Reply}
    (e : TrialJump.key (top x.2) = (j+4,encode b)) :
    policy M j other t x = other t x := by
  simp [policy,Engine.serve,drive,e]

end LIS.Full.Splitting.Cover
