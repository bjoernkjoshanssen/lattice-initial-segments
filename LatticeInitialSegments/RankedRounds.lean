module
public import LatticeInitialSegments.AttemptRoutes

/-! From local round boundaries to the global splitting requirement.
Every finished round makes progress on the permanent output. Intermediate
repairs need not do so. Recurrence of individual writers, coherence of
routes and the existence of a limit real are consequences. -/
@[expose] public section
namespace LIS.Full.Splitting.Priority
open Guess Machine Cover
set_option synthInstance.maxSize 4096

variable {C : Routes} {R : Test} {p : Policy} {hp : Computable₂ p}

structure Rounds (C : Routes) (R : Test) (hp : Computable₂ p) where
  time : ℕ → ℕ
  entries : ℕ → Entries
  phase : ℕ → Bool
  input : ℕ → Word
  increasing : StrictMono time
  steps : Ranked.Run R rank entries phase
  valid : ∀ s, Valid C hp (entries s)
  positions : ∀ s, Position hp (time s) (chain C (entries s)) (bits (entries s)) (input s)
  progress : ∀ s, phase (s+1) = false → (out p (time s)).length < (out p (time (s+1))).length

private theorem atSlot {d : Slot} {T : Diagram.Trace R hp} {e n t : ℕ} {x : Word}
    (eq : d.node = path R n) (i : d.index = e) (why : Justified C hp d)
    (keep : Recurrent hp (d.chain C)) (ready : Ready hp t (d.chain C) (path R n) x)
    (route : C.route (d.chain C) = T.survivor n) : Settled C T e := by
  obtain ⟨o,g,f,a,k,_|j⟩ := d
  · obtain ⟨u,s,h,z,base,cause⟩ := why rfl
    subst e
    change a = u ++ s at base
    subst a
    exact .inl ⟨o,g,k,u,s,h,z,cause,keep⟩
  · change o = path R n at eq
    subst o
    subst e
    exact .inr ⟨n,g,k,j,a,keep,t,_,x,ready,List.suffix_refl _,route⟩

theorem Valid.settles {w : Entries} {T : Diagram.Trace R hp} {e t : ℕ} {x : Word}
    (valid : Valid C hp w) (len : w.length = e+1) (eq : bits w = path R (e+1))
    (keep : Recurrent hp (chain C w)) (ready : Ready hp t (chain C w) (bits w) x)
    (route : C.route (chain C w) = T.survivor w.length) : Settled C T e := by
  cases valid with
  | empty => simp at len
  | @push w _ b a d _ node index _ _ why =>
    rw [eq] at ready
    rw [len] at route
    rw [chain_snoc] at route ready keep
    have node' : d.node = path R (e+1) := by rw [← eq,node]; simp [bits,child]
    exact atSlot node' (index.trans (by simpa using len)) why keep ready route

namespace Rounds

variable (D : Rounds C R hp)

theorem growth (n : ℕ) : ∃ s, n < (out p (D.time s)).length := by
  induction n with
  | zero =>
    obtain ⟨_ | s,le,_,_,done⟩ := D.steps.depth 1
    · exact (Nat.not_succ_le_zero _ le).elim
    exact ⟨s+1,Nat.lt_of_le_of_lt (Nat.zero_le _) (D.progress s done)⟩
  | succ m ih =>
    obtain ⟨s,big⟩ := ih
    obtain ⟨k,bound⟩ := ((D.positions s).kept big).eventually
    obtain ⟨_ | u,le,_,_,done⟩ := D.steps.depth (k+1)
    · exact (Nat.not_succ_le_zero _ le).elim
    have pre : out p (D.time s) <+: out p (D.time u) :=
      bound _ ((Nat.le_of_succ_le_succ le).trans (D.increasing.id_le u))
    exact ⟨u+1,Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (big.trans_le pre.length_le))
      (D.progress u done)⟩

noncomputable def toTrace : Diagram.Trace R hp where
  time := D.time
  book s := book C (D.entries s)
  flag := D.phase
  increasing := D.increasing
  rounds := ⟨Slot,rank,saved C,D.entries,D.steps,fun _ => rfl⟩
  clean s := (D.positions s).clean
  aligned s := (D.valid s).aligned (D.positions s)
  growth := D.growth

theorem fuse : Nonempty (Diagram.Paths D.toTrace) :=
  D.toTrace.fuse (fun s => (D.valid s).joined (D.positions s).ready)

theorem recurrent {s : ℕ} (fixed : Ranked.Fixed D.entries s) :
    Recurrent hp (chain C (D.entries s)) := by
  intro m
  obtain ⟨t,le,big⟩ := D.toTrace.large m s
  exact ⟨_,_,_,_,((D.valid t).suffix (fixed t le)).2.1,D.positions t,big⟩

theorem route {s : ℕ} (fixed : Ranked.Fixed D.entries s) :
    C.route (chain C (D.entries s)) = D.toTrace.survivor (D.entries s).length := by
  obtain ⟨k,h⟩ := D.toTrace.stable (D.entries s).length
  exact (((D.valid (max s k)).suffix (fixed _ (le_max_left _ _))).2.2).symm.trans
    (h _ (le_max_right _ _)).2.2

theorem settled (e : ℕ) : Settled C D.toTrace e := by
  obtain ⟨s,_,eq,fixed,_⟩ := D.steps.depth (e+1)
  have len : (D.entries s).length = e+1 := by simpa [bits] using congrArg List.length eq
  exact (D.valid s).settles len eq (D.recurrent fixed) (D.positions s).ready (D.route fixed)

theorem splitting (P : Diagram.Paths D.toTrace) : P.Splitting :=
  Cover.splitting P D.settled

theorem initialSegment {L : Type} [SemilatticeSup L] [BoundedOrder L]
    (iso : Limit R ≃o L) (P : Diagram.Paths D.toTrace) (d : P.Diagonal) (avoid : P.Avoidance) :
    degree P.G < Post.degreeJump ⊥ ∧ Nonempty (L ≃o Set.Iic (degree P.G)) :=
  P.initialSegment iso d (D.splitting P) avoid

end Rounds
end LIS.Full.Splitting.Priority
