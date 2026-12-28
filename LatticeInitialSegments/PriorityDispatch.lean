module
public import LatticeInitialSegments.PriorityComputable

/-! Verify all entry and return addresses on one protected policy.
The dispatcher itself never publishes. -/
@[expose] public section
namespace LIS.Full.Splitting.Priority
open Guess Machine Cover Encodable
set_option synthInstance.maxSize 4096

structure Drives (C : Routes) (e : ℕ) (c : Program) (M : Engine) (p : Policy)
    (B : Strategy := plain) : Prop where
  checked : Checked p
  handle : Handler M 3 p
  recover : Recovers 3 p
  mount : Mounts 3 p
  start : p 0 Machine.start = beginScan c initial
  retries : TrialJump.Retries p 1 c
  continues : Repair.Continues p 2
  scan : ∀ t x y (d : Job) n, top x.2 =
    (entry y (TrialJump.probe 1 c (encode d,encode (d.1,d.2.2.1)) n),none) →
    p t x = Repair.step 2 (lookup C (plan d (Diagram.readDecision e (top x.2)))) t x
  repair : ∀ t x (l : Plan) y (w : Word), top x.2 =
    (((none,([],Repair.active (lookup C l).2.2)),Repair.tag 2 (lookup C l),[encode w],y),none) →
    p t x = actOn C l w x.1.1.length B
  ok : ∀ t x (a : Task), TrialJump.key (top x.2) = (3+4,encode ((encode a,none) : Reply)) →
    p t x = delivered c a x
  exit : ∀ t x (b : Reply), TrialJump.key (top x.2) = (3+6,encode b) →
    p t x = exitCall C c b x.1.1.length
  answer : ∀ t x, (TrialJump.key (top x.2)).1 = 11 → p t x = B.answer (top x.2)

variable {C : Routes} {e : ℕ} {c : Program} {M : Engine} {T : TreeTest} {t : ℕ} {x : Config}

private theorem repair_safe (d : Repair.Target) : (Repair.step 2 d t x).1.1 ≠ 4 := by
  unfold Repair.step
  split
  · exact (by decide : (2 : ℕ) ≠ 4)
  · exact Nat.zero_ne_add_one 3

private theorem action_safe (B : Strategy) (l : Plan) (y : Word) (i : ℕ) : (actOn C l y i B).1.1 ≠ 4 := by
  simp only [actOn,Bool.cond_eq_ite]
  split
  · exact (by decide : (1 : ℕ) ≠ 4)
  · exact B.start_safe _

private theorem done_safe (d : Task) : (delivered c d x).1.1 ≠ 4 := by
  simp only [delivered,Bool.cond_eq_ite]
  split <;> exact Nat.zero_ne_add_one 3

private theorem exit_safe (b : Reply) (i : ℕ) : (exitCall C c b i).1.1 ≠ 4 := by
  simp only [exitCall,restartJob,restart,Bool.cond_eq_ite]
  split
  · split
    · exact (by decide : (1 : ℕ) ≠ 4)
    · exact Nat.zero_ne_add_one 3
  · exact Nat.zero_ne_add_one 3

private theorem early {q : Policy} {j : ℕ}
    (key : (TrialJump.key (top x.2)).1 = j) (lt : j < 3) :
    Cover.serve M 3 (mount 3 q) t x = q t x := by
  simp only [Cover.serve,policy,Engine.serve,drive,Cover.recover,mount,key]
  repeat' rw [ite_eq_right (by omega)]

theorem drives (C : Routes) (e : ℕ) (c : Program) (M : Engine) (T : TreeTest)
    (B : Strategy := plain) : Drives C e c M (scheduler C e c M T B) B := by
  let q := Repair.serve 2 (TrialJump.serve 1 c (dispatch C e c B))
  obtain ⟨safe,H,A,mounts⟩ := system_spec M T 3 q
  refine ⟨safe,H,A,mounts,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have key : (TrialJump.key (top Machine.start.2)).1 = 0 := by decide
    unfold scheduler system
    refine T.pass 3 (ins := beginScan c initial) ?_ (Nat.zero_ne_add_one 3)
    rw [early key (by decide)]
    simp [Repair.serve,Repair.waiting,TrialJump.serve,dispatch,key]
  · intro t x y d n i h
    have key : (TrialJump.key (top x.2)).1 = 1 := by
      simp only [h,TrialJump.key,entry,TrialJump.probe,TrialJump.tag,unpack_encode]
    refine T.pass 3 ?_ (Nat.zero_ne_add_one 3)
    rw [early key (by decide)]
    exact Repair.retries TrialJump.retries _ _ _ _ _ _ h
  · intro t x d name tape neg
    have key : (TrialJump.key (top x.2)).1 = 2 := by
      simp only [TrialJump.key,name,Repair.tag,unpack_encode]
    refine T.pass 3 ?_ (repair_safe d)
    rw [early key (by decide)]
    exact Repair.continues _ _ _ name tape neg
  · intro t x y d n h
    have key : (TrialJump.key (top x.2)).1 = 1 := by
      simp only [h,TrialJump.key,entry,TrialJump.probe,TrialJump.tag,unpack_encode]
    have old : data (top x.2) = d := by
      simp only [data,TrialJump.dataOf,TrialJump.key,h,entry,TrialJump.probe,TrialJump.tag,unpack_encode]
    have no : (top x.2).2 = none := by rw [h]
    refine T.pass 3 ?_ (repair_safe _)
    rw [early key (by decide)]
    simp [Repair.serve,Repair.waiting,TrialJump.serve,dispatch,key,no,old]
  · intro t x l y w h
    refine T.pass 3 ?_ (action_safe B _ _ _)
    have key : (TrialJump.key (top x.2)).1 = 2 := by
      simp only [h,TrialJump.key,Repair.tag,unpack_encode]
    rw [early key (by decide)]
    simp only [Repair.serve,Repair.waiting,TrialJump.serve,dispatch,Diagram.word,Repair.target,
      TrialJump.trialOf,h,TrialJump.key,Repair.tag,unpack_encode,lookup,
      show [encode w].getD 0 0 = encode w from rfl]
    simp
  · intro t x a h
    refine T.pass 3 ?_ (done_safe _)
    rw [passes _ _ _ h]
    simp only [mount,Repair.serve,Repair.waiting,TrialJump.serve,dispatch,reply,h,unpack_encode]
    simp
  · intro t x b h
    refine T.pass 3 ?_ (exit_safe _ _)
    rw [passes_exit _ _ _ h]
    simp [mount,Repair.serve,Repair.waiting,TrialJump.serve,dispatch,reply,h,unpack_encode]
  · intro t x h
    refine T.pass 3 ?_ (B.answer_safe _)
    simp [Cover.serve,policy,Engine.serve,drive,Cover.recover,mount,h,
      Repair.serve,Repair.waiting,TrialJump.serve,dispatch]

end LIS.Full.Splitting.Priority
