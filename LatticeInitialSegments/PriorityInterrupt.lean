module
public import LatticeInitialSegments.PriorityInstall

/-! Interruption closes the current round even when no new letter
has been committed. The rank of the actual issuer decreases. A new
writer receives the next fresh identifier, never the issuer's identifier. -/
@[expose] public section
namespace LIS.Full.Splitting.Priority
open Guess Machine Cover Encodable
set_option synthInstance.maxSize 4096

variable {B : Strategy} {C : Routes} {R : Test} {p : Policy} {hp : Computable₂ p} {M : Engine}
  {c : Program} {e t u s : ℕ} {w v : Entries} {x : Word} {b q : Bool}

variable {r : ℕ}

theorem Drives.restart (D : Drives C e c M p B) (valid : Valid C hp w)
    (stop : Stopped hp t (chain C w) (rest r) r)
    (pos : Position hp t (rest r) (nodeOf r) (target r))
    (go : p t (run p t) = Priority.restart C c s r (fresh p t)) :
    ∃ u ≥ t, Prepared c hp s u (nodeOf r) ((revised r (fresh p t)).chain C) := by
  unfold Priority.restart at go
  unfold revised Slot.chain
  cases ans : (notice r).2.2.1 with
  | none =>
    rw [ans] at go
    exact ⟨t,le_rfl,pos.cone,go⟩
  | some a =>
    rw [ans] at go
    obtain ⟨name,_,promise⟩ := stop.drop valid.wired ans
    refine ⟨t+4,Nat.le_add_right _ _,?_⟩
    apply D.install pos promise
    rw [name]
    exact go

theorem Drives.interrupt (D : Drives C e c M p B) (valid : Valid C hp w)
    (clean : Clean R s w) (stop : Stopped hp t (chain C w) (rest r) r)
    (pos : Position hp t (rest r) (nodeOf r) (target r))
    (go : p t (run p t) = Priority.restart C c (s+1) r (fresh p t)) :
    ∃ f : Round C c hp (s+1), t ≤ f.time ∧ f.phase = true ∧
      Ranked.Step R rank s w true f.entries f.phase := by
  obtain ⟨v,b,pre⟩ := valid.locate (stopped_writer stop)
  change v ++ [(b,original r)] <+: w at pre
  let d := revised r (fresh p t)
  obtain ⟨ok,node⟩ := (valid.suffix pre).1.replace d rfl rfl rfl pos.ready.legal
    (justified stop valid.wired _)
  obtain ⟨u,le,ready⟩ := D.restart valid stop pos go
  have h : Prepared c hp (s+1) u (bits (v ++ [(b,d)])) (chain C (v ++ [(b,d)])) := by
    rw [node,chain_snoc]
    exact ready
  exact ⟨⟨u,_,true,[],ok,h.1,h.2,fun _ => rfl⟩,le,rfl,.interrupt v b (original r) d pre rfl
    (Ranked.clean_replace clean pre d) (decrease stop valid.wired _)⟩

theorem Drives.aborted (D : Drives C e c M p B) (valid : Valid C hp w)
    (clean : Clean R s w) (y : Word)
    (bad : Cover.Interrupted hp 3 (encode ((job C (s+1) false w,y) : Task)) t (chain C w)) :
    ∃ f : Round C c hp (s+1), t ≤ f.time ∧ f.phase = true ∧
      Ranked.Step R rank s w true f.entries f.phase := by
  obtain ⟨r,stop,pos,key⟩ := bad
  have go := D.exit t (run p t) _ key
  simp only [exitCall,unpack_encode,Option.isSome_some,Bool.cond_true,Option.getD_some,restartJob] at go
  exact D.interrupt valid clean stop pos go

end LIS.Full.Splitting.Priority
