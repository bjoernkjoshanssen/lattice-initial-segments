module
public import LatticeInitialSegments.DiagonalProgram

/-! The negative and positive continuations use the same checkpoint.
A later refutation restores the original active stack. The selected word
is still private until a successful recursive request for room. -/
@[expose] public section
namespace LIS.Full.Splitting.Priority.Diag
open Guess Machine Cover Encodable
set_option synthInstance.maxSize 4096

variable {C : Routes} {R : Test} {p : Policy} {hp : Computable₂ p} {M : Engine}
  {c : Program} {e t u s : ℕ} {w v : Entries} {x : Word} {b q : Bool}
variable {j : Program} {S : Selector}

noncomputable def call (C : Routes) (s : ℕ) (w : Entries) : Call :=
  (s+1,bits w,chain C w)

theorem answer (D : Drives C e c M p (strategy C S j)) (d : Call)
    {z : Config} {a : Option ℕ}
    (last : top (history p t) = (entry z (probe C S j d),a)) :
    p t (run p t) = askFor d (pick (problem S d.2.1).2.2 a) := by
  have hit : top (run p t).2 = _ := last
  have key : (TrialJump.key (top (run p t).2)).1 = 11 := by
    simp only [hit,TrialJump.key,entry,probe,unpack_encode]
  rw [D.answer _ _ key,hit]
  exact reply C S j d z a

private theorem restore {d : Call} {a : Option ℕ}
    (pos : Position hp t (chain C w) (bits w) []) (lt : t < u)
    (sound : (Machine.watch (publication hp)).Sound (history p u))
    (pile : (run p u).1.2 = (run p t).1.2)
    (last : top (history p u) = (entry (run p t) (probe C S j d),a)) :
    Position hp u (chain C w) (bits w) [] := by
  refine ⟨sound,pile.trans pos.pile,pos.ready.later lt.le,?_⟩
  rw [pos.ready.stable lt.le,← pos.aligned]
  unfold out
  rw [last]
  exact List.append_nil _

theorem poll (D : Drives C e c M p (strategy C S j)) (ok : Query.Accepts j TestAt)
    (pos : Position hp t (chain C w) (bits w) [])
    (ins : p t (run p t) = probe C S j (call C s w)) :
    ∃ u > t, ∃ y, Position hp u (chain C w) (bits w) [] ∧ Played C hp w y ∧
      p u (run p u) = askFor (call C s w) y := by
  let d := call C s w
  let a := entry (run p t) (probe C S j d)
  have asked : (probe C S j d).2.1 = some (question (addressed C d) j (problem S d.2.1)) := rfl
  rcases poll_question hp pos.clean ins ok asked with ⟨kept,no⟩|⟨k,l,v,kept,pre,yes⟩
  · rw [← ins] at kept
    obtain ⟨eq,sound,reg⟩ := final_step hp ins kept
    have last : top (history p (t+1)) = (a,none) := by rw [eq,top_snoc]
    have pile : (run p (t+1)).1.2 = (run p t).1.2 := by
      rw [reg]
      change ([],(run p t).1.2.2) = (run p t).1.2
      rw [pos.pile]
    refine ⟨t+1,Nat.lt_succ_self _,_,restore pos (Nat.lt_succ_self _) sound pile last,?_,
      answer D d last⟩
    exact ⟨_,S.spec _ _,.inl ⟨rfl,no⟩⟩
  · obtain ⟨u,lt,eq,sound,pile,_⟩ := Machine.resume (a := a) (c := hp) rfl kept
    have last : top (history p u) = (a,some (encode v)) := by rw [eq,top_snoc]
    refine ⟨u,lt,_,restore pos lt sound pile last,?_,answer D d last⟩
    exact ⟨_,S.spec _ _,.inr ⟨k,l,v,pre,yes,by simp only [pick,Option.isSome_some,
      Bool.cond_true,Option.getD_some,unpack_encode]; rfl⟩⟩

theorem fresh_input (d : Round C c hp s) (phase : d.phase = true)
    (lt : d.time < t) (same : out p t = out p d.time)
    (pos : Position hp t (chain C d.entries) (bits d.entries) x) : x = [] := by
  have old := d.pos
  rw [d.freshInput phase] at old
  apply Eq.symm
  apply (pos.ready.order List.nil_prefix).2
  rw [old.ready.stable lt.le,← old.aligned,← pos.aligned,same]

end LIS.Full.Splitting.Priority.Diag
