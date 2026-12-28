module
public import LatticeInitialSegments.JumpCall

/-! Termination on the permanent history. The bound used in the proof is
the number of a good trial, which need never be known to the scheduler. -/
@[expose] public section
namespace LIS.Full.TrialJump
open Machine Encodable
set_option synthInstance.maxSize 2048

variable {p : Policy} {e family : ℕ} {c : Program} {d : ℕ × ℕ}

/-- Requests for the lattice scan are made between batches, so there are
no pending writers to freeze. Other writers may have grown before return. -/
structure Returned (hp : Computable₂ p) (family : ℕ) (c : Program)
    (d : ℕ × ℕ) (t u n : ℕ) : Prop where
  later : t < u
  sound : (watch (publication hp)).Sound (history p u)
  event : top (history p u) = (entry (run p t) (probe family c d n),none)
  pile : (run p u).1.2 = (run p t).1.2
  stem : out p u = out p t

theorem finish (hp : Computable₂ p) (ok : Query.Accepts c (fails e))
    (handler : Retries p family c) {N : ℕ} (limit : Valid e (d.2,N))
    {t k : ℕ} (clean : (watch (publication hp)).Sound (history p t))
    (free : (run p t).1.2.1 = []) (ins : p t (run p t) = probe family c d k)
    (le : k ≤ N) :
    ∃ u n, k ≤ n ∧ n ≤ N ∧ Valid e (d.2,n) ∧ Returned hp family c d t u n := by
  have fuel : N ≤ k + (N-k) := by omega
  generalize N-k = m at fuel
  induction m using Nat.strong_induction_on generalizing t k with
  | ind m ih =>
    let a := entry (run p t) (probe family c d k)
    have asked : (probe family c d k).2.1 = some (question default c (d.2,k)) := rfl
    rcases poll_question hp clean ins ok asked with ⟨kept,no⟩ | ⟨s,l,w,kept,_,bad⟩
    · have valid : Valid e (d.2,k) := fun w h => no ⟨0,[],w,List.nil_prefix,h⟩
      rw [← ins] at kept
      obtain ⟨eq,sound,reg⟩ := final_step hp ins kept
      have last : top (history p (t+1)) = (a,none) := by rw [eq,top_snoc]
      refine ⟨t+1,k,le_rfl,le,valid,Nat.lt_succ_self _,sound,last,?_,?_⟩
      · rw [reg]
        change ([],(run p t).1.2.2) = (run p t).1.2
        exact Prod.ext free.symm rfl
      · unfold out
        rw [last]
        exact List.append_nil _
    · have lt : k < N := lt_of_le_of_ne le (fun eq => by
        subst k
        exact limit w bad)
      obtain ⟨v,tv,eq,sound,ctrl,_⟩ := resume (a := a) (c := hp) rfl kept
      have atTop : top (run p v).2 = (a,some (encode w)) := by
        change top (history p v) = _
        rw [eq,top_snoc]
      have go : p v (run p v) = probe family c d (k+1) :=
        handler v _ _ _ _ _ atTop
      have stay : out p v = out p t := by
        unfold out
        rw [show top (history p v) = _ from atTop]
        exact List.append_nil _
      obtain ⟨u,n,kn,b,valid,done⟩ := ih (m-1) (by omega) sound
        (by rw [ctrl,free]) go lt (by omega)
      refine ⟨u,n,by omega,b,valid,tv.trans done.later,done.sound,?_,
        done.pile.trans ctrl,done.stem.trans stay⟩
      rw [done.event]
      change stem (top (run p v).2) = stem (top (run p t).2) at stay
      unfold entry
      rw [ctrl,stay]

theorem Returned.output {hp : Computable₂ p} {t u n : ℕ}
    (h : Returned hp family c d t u n) (e : ℕ) :
    TrialJump.output e (top (history p u)) = (d.1,d.2,value e (d.2,n)) := by
  rw [h.event,output_eq]

variable {I : Type*} {A B : Type} [Primcodable A] [Primcodable B]
  {ix : I → A} {R : I → B → Prop}

/-- A single handler for all promised inputs of a possibly partial relative
action. Both the initial probe and the decoding of its reply are primitive
recursive. Only the verification uses the actual halting set. -/
theorem action (act : Action (Post.jump Post.zero) ix R) :
    ∃ (e : ℕ) (c : Program),
    ∀ (family : ℕ) (p : Policy) (hp : Computable₂ p), Retries p family c →
    ∀ (i : I) (caller t : ℕ), (watch (publication hp)).Sound (history p t) →
      (run p t).1.2.1 = [] →
      p t (run p t) = probe family c (caller,encode (ix i)) 0 →
      ∃ u n b, Returned hp family c (caller,encode (ix i)) t u n ∧
        output e (top (history p u)) = (caller,encode (ix i),encode b) ∧ R i b := by
  obtain ⟨e,good⟩ := program act
  obtain ⟨c,ok⟩ := monitor e
  refine ⟨e,c,?_⟩
  intro family p hp handler i caller t clean free ins
  obtain ⟨⟨N,v⟩,spec⟩ := good i
  obtain ⟨u,n,_,_,valid,h⟩ := finish (d := (caller,encode (ix i))) hp ok handler v
    clean free ins (Nat.zero_le _)
  obtain ⟨b,eq,hb⟩ := spec n valid
  exact ⟨u,n,b,h,by rw [h.output]; exact congrArg (fun y => (caller,encode (ix i),y)) eq,hb⟩

end LIS.Full.TrialJump
