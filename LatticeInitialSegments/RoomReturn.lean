module
public import LatticeInitialSegments.RoomCommit

/-! One request for room across an arbitrary finite stack. The real
stage of return is existential. All actions of the policy, including
the choice of which interruption to commit, are computable. -/
@[expose] public section
namespace LIS.Full.Splitting.Cover
open Guess Machine Encodable
set_option synthInstance.maxSize 4096

variable {p : Policy} {hp : Computable₂ p} {M : Engine} {j t u n caller : ℕ}
  {f g : Chain} {o : Node} {x : Word}

def askRoom (j caller : ℕ) (f : Chain) (x : Word) (n : ℕ) :=
  down j (f,x,n,(caller,none),[])

theorem askRoom_pr (j : ℕ) : Primrec (fun z : ℕ × Chain × Word × ℕ =>
    askRoom j z.1 z.2.1 z.2.2.1 z.2.2.2) :=
  (down_pr _).comp ((Primrec.fst.comp .snd).pair
    ((Primrec.fst.comp (.comp .snd .snd)).pair
      ((Primrec.snd.comp (.comp .snd .snd)).pair
        ((Primrec.fst.pair (.const none)).pair (.const [])))))

def Granted (hp : Computable₂ p) (j caller t u : ℕ) (f : Chain) (o : Node)
    (x : Word) (n : ℕ) :=
  Position hp u f o x ∧ out p u = out p t ∧ Grant hp u f o x n ∧
    TrialJump.key (top (history p u)) = (j+4,encode ((caller,none) : Reply))

def Interrupted (hp : Computable₂ p) (j caller u : ℕ) (f : Chain) :=
  ∃ c, Stopped hp u f (rest c) c ∧
    Position hp u (rest c) (notice c).1.1 (target c) ∧
    TrialJump.key (top (history p u)) = (j+6,encode ((caller,some c) : Reply))

/-- A successful call keeps the physical stem and grants the whole
range. An interruption discards every unfinished writer and has already
committed the authorized word in the remaining older stack. -/
theorem Position.cover (atX : Position hp t f o x)
    (H : Handler M j p) (R : Recovers j p)
    (first : p t (run p t) = askRoom j caller f x n) :
    ∃ u > t, out p t <+: out p u ∧
      (Granted hp j caller t u f o x n ∨ Interrupted hp j caller u f) := by
  obtain ⟨s,lt,same,ok|bad⟩ :=
    atX.ready.run H le_rfl (b := (caller,none)) (w := []) (n := n)
      ⟨atX.clean,atX.pile,fun _ => first⟩
  · obtain ⟨grant,last⟩ := ok
    obtain ⟨clean,pile,eq,key⟩ := last.delivered
    have le : t ≤ s+1 := Nat.le_succ_of_le lt.le
    have aligned := (eq.trans same).trans (atX.aligned.trans (atX.ready.stable le).symm)
    exact ⟨s+1,lt.trans (Nat.lt_succ_self _),by rw [eq,same],.inl
      ⟨⟨clean,pile,atX.ready.later le,aligned⟩,eq.trans same,grant.later (Nat.le_succ _),key⟩⟩
  · obtain ⟨g,c,stop,pre,last⟩ := bad
    obtain ⟨rfl,ready⟩ := stop.position
    obtain ⟨clean,pile,eq,key⟩ := last.delivered
    have fromStart : out p t <+: image p (s+1) (rest c) (target c) := by
      rw [ready.stable (Nat.le_succ _),atX.aligned,← atX.ready.stable lt.le]
      exact pre
    obtain ⟨pos,written,final⟩ := (ready.later (Nat.le_succ s)).commit
      (by rw [eq,same]; exact fromStart) ⟨clean,pile,fun _ => R _ _ caller c key⟩
    exact ⟨s+1+1,by omega,by rw [written]; exact fromStart,
      .inr ⟨c,stop.later (by omega),pos,final⟩⟩

theorem Interrupted.fewer (h : Interrupted hp j caller u f) :
    ∃ c, (active (rest c)).length < (active f).length ∧
      Position hp u (rest c) (notice c).1.1 (target c) := by
  obtain ⟨c,s,pos,_⟩ := h
  exact ⟨c,s.fewer,pos⟩

theorem passes_exit (M : Engine) (j : ℕ) (other : Policy) {z : Config} {b : Reply}
    (k : TrialJump.key (top z.2) = (j+6,encode b)) :
    serve M j other t z = other t z := by
  simp [serve,policy,Engine.serve,drive,recover,k]

/-- One and the same total policy handles all nodes, caller addresses
and recursion depths. A caller can use tags outside j through j+6 for
its own work and inspect either return via the original policy. -/
theorem room_policy (j : ℕ) {other : Policy} (h : Computable₂ other) :
    ∃ p : Policy, ∃ hp : Computable₂ p, Checked p ∧
      ∀ (t caller : ℕ) (f : Chain) (o : Node) (x : Word) (n : ℕ), Position hp t f o x →
      p t (run p t) = askRoom j caller f x n →
      ∃ u > t, out p t <+: out p u ∧ Offers p u (run p u) (other u (run p u)) ∧
        (Granted hp j caller t u f o x n ∨ Interrupted hp j caller u f) := by
  obtain ⟨E⟩ := engine
  obtain ⟨T⟩ := treeTest
  let raw := serve E j other
  have H : Handler E j (T.protect j raw) :=
    handler_of_offers E j (recover j other) (T.offers j raw)
  refine ⟨T.protect j raw,T.protect_comp _ (serve_comp E j h),T.checked _ _,?_⟩
  intro t caller f o x n pos first
  obtain ⟨u,lt,pre,ok⟩ := pos.cover H ((recovers E j other).protect T) first
  refine ⟨u,lt,pre,?_,ok⟩
  have go := T.offers j raw u (run (T.protect j raw) u)
  unfold raw at go
  rcases ok with ok|⟨c,_,_,key⟩
  · rw [passes E j other ok.2.2.2] at go
    exact go
  · rw [passes_exit E j other key] at go
    exact go

end LIS.Full.Splitting.Cover
