module
public import LatticeInitialSegments.DiagramGrowth
public import LatticeInitialSegments.DiagramTrace

/-! A single ordinary computable policy traverses the changing diagram
and commits unboundedly many letters. The only work between switches
in this example is to grow. The degree requirements remain separate. -/
@[expose] public section
namespace LIS.Full.Diagram.Pilot
open Guess Machine
set_option synthInstance.maxSize 2048

variable {p : Policy} {gen : Switch.Description → Program} {base c : Program}
    {R : Test} {e : ℕ}

/-- A logical round begins at a sound stage of the real run. -/
structure Round (gen : Switch.Description → Program) (c : Program) (hp : Computable₂ p) where
  time : ℕ
  job : Job
  ready : Ready hp job time
  chain : Chain gen job.2.2
  scan : p time (run p time) = beginScan 0 c job
  size : job.2.2.1.length ≤ (out p time).length

variable {hp : Computable₂ (policy base gen e c)}

def firstRound (hp : Computable₂ (policy base gen e c))
    (id : Index base (Fixed.table (Tree.ident (Switch.space [])))) : Round gen c hp :=
  ⟨0,first base,first_ready hp id,.start id,start _ _ _ _,Nat.zero_le _⟩

def Advances {h : Computable₂ p} (R : Test) (d f : Round gen c h) :=
  d.time < f.time ∧ f.job.1 = d.job.1+1 ∧
    Transition R d.job.1 d.job.2.2.1 d.job.2.1 f.job.2.2.1 f.job.2.1

private theorem depth {w z : Stack Route} {q f : Bool} {s : ℕ}
    (step : Transition R s w q z f) : z.length ≤ w.length + (bif f then 1 else 0) := by
  rcases step with ⟨v,a,b,pre,_,_,rfl,rfl⟩|⟨_,_,j,b,_,rfl,rfl⟩|⟨_,_,rfl,rfl⟩
  · have le := pre.length_le
    simp at le ⊢
    omega
  · simp
  · simp

theorem advance (compiler : Switch.Compiles gen) (scans : Scans R e c)
    (d : Round gen c hp) : ∃ f, Advances R d f := by
  obtain ⟨u,done⟩ : ∃ u, Finished R gen hp (resume base gen c) d.job d.time u 1 :=
    Diagram.finish (j := 0) (other := resume base gen c) compiler scans hp d.ready d.scan
  let b := returned gen (top (history (policy base gen e c) u))
  have step : Transition R d.job.1 d.job.2.2.1 d.job.2.1 b.2.2.1 b.2.1 := done.step
  have size := depth step
  have ready : Ready hp b u := done.ready
  have chain : Chain gen b.2.2 := done.chain d.chain
  have go : policy base gen e c u (run (policy base gen e c) u) =
      (bif b.2.1 then grow b u (run (policy base gen e c) u) else beginScan 0 c b) := control done
  have old : d.job.2.2.1.length ≤ (out (policy base gen e c) u).length := by rw [done.same]; exact d.size
  cases flag : b.2.1 with
  | false =>
    rw [flag,Bool.cond_false] at go
    rw [flag,Bool.cond_false,Nat.add_zero] at size
    exact ⟨⟨u,b,ready,chain,go,size.trans old⟩,done.later,done.clock,step⟩
  | true =>
    rw [flag,Bool.cond_true] at go
    rw [flag,Bool.cond_true] at size
    obtain ⟨v,lt,ready',go',big⟩ := growth (c := c) after_note ready go
      (done.fresh compiler d.chain flag)
    have len := size.trans ((Nat.succ_le_succ old).trans big)
    exact ⟨⟨v,b,ready',chain,go',len⟩,done.later.trans lt,done.clock,step⟩

/-- The selection of sound times is external to the policy. Every
selected job and every finite output occur in its real execution. -/
theorem traversal (compiler : Switch.Compiles gen) (scans : Scans R e c)
    (hp : Computable₂ (policy base gen e c))
    (id : Index base (Fixed.table (Tree.ident (Switch.space [])))) :
    ∃ T : Trace R hp, ∀ s, Chain gen (T.book s) := by
  let step := fun d : Round gen c hp => Classical.choose (advance compiler scans d)
  let f : ℕ → Round gen c hp := Nat.rec (firstRound hp id) (fun _ d => step d)
  have inc (s : ℕ) : Advances R (f s) (f (s+1)) :=
    Classical.choose_spec (advance compiler scans (f s))
  have clock (s : ℕ) : (f s).job.1 = s := by
    induction s with
    | zero => rfl
    | succ s ih => rw [(inc s).2.1,ih]
  let books := fun s => (f s).job.2.2
  let flags := fun s => (f s).job.2.1
  have rounds : Guess.Run R (fun s => (books s).1) flags := by
    refine ⟨rfl,rfl,fun s => ?_⟩
    have g := (inc s).2.2
    rw [clock s] at g
    exact g
  refine ⟨⟨fun s => (f s).time,books,flags,strictMono_nat_of_lt_succ (fun s => (inc s).1),
    Ranked.Projects.of_run rounds,fun s => (f s).ready.clean,fun s => (f s).ready.positions,?_⟩,fun s => (f s).chain⟩
  intro n
  obtain ⟨s,bitsEq,_⟩ := rounds.lemma43 n
  have eq : (f s).job.2.2.1.length = n+1 := by
    simpa [bits,books] using congrArg List.length bitsEq
  exact ⟨s,(show n < (f s).job.2.2.1.length by omega).trans_le (f s).size⟩

theorem of_sigmaThree {L : Type} [SemilatticeSup L] [BoundedOrder L] [Nontrivial L]
    (S : SigmaThreePresentable (degree Post.zero) L) :
    ∃ (R : Test) (p : Policy) (hp : Computable₂ p) (T : Trace R hp)
      (gen : Switch.Description → Program), Nonempty (Limit R ≃o L) ∧
        Primrec gen ∧ Switch.Compiles gen ∧ ∀ s, Chain gen (T.book s) := by
  obtain ⟨R,e,c,iso,scans⟩ := Diagram.of_sigmaThree S
  obtain ⟨gen,hg,compiler⟩ := Switch.compiler
  obtain ⟨base,id⟩ := Fixed.exists_code (Tree.ident (Switch.space []))
  have hp : Computable₂ (policy base gen e c) := computable hg
  obtain ⟨T,h⟩ := traversal compiler scans hp id
  exact ⟨R,_,hp,T,gen,iso,hg,compiler,h⟩

end LIS.Full.Diagram.Pilot
