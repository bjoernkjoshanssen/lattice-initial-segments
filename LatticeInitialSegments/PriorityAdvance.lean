module
public import LatticeInitialSegments.PriorityInterrupt

/-! Each clean resume either commits one more source letter or takes
one ranked interruption. An intervening diagram correction has priority
over either action. -/
@[expose] public section
namespace LIS.Full.Splitting.Priority
open Guess Machine Cover Encodable
set_option synthInstance.maxSize 4096

variable {C : Routes} {R : Test} {p : Policy} {hp : Computable₂ p} {M : Engine}
  {c : Program} {e t u s : ℕ} {w v : Entries} {x : Word} {b q : Bool}

theorem Drives.choose {B : Strategy} {y : Word} (D : Drives C e c M p B) (valid : Valid C hp w)
    (legal : (Switch.space (bits w)).Legal y) (pre : x <+: y) (ne : x ≠ y)
    (ok : Granted hp 3 (encode ((job C (s+1) false w,y) : Task))
      u t (chain C w) (bits w) x y.length) :
    ∃ f : Round C c hp (s+1), f.time = t+1 ∧ f.phase = false ∧ f.entries = w ∧ f.input = y ∧
      (out p u).length < (out p f.time).length := by
  obtain ⟨pos,same,grant,key⟩ := ok
  let a : Task := (job C (s+1) false w,y)
  have go := D.ok t (run p t) a key
  have next : p t (run p t) = commit 3 (encode a,none) (chain C w) y (run p t) := go
  obtain ⟨ready,big,back⟩ := pos.choose grant legal pre le_rfl next
  have ins := D.exit (t+1) (run p (t+1)) _ back
  simp only [exitCall,unpack_encode,Option.isSome_none,Bool.cond_false] at ins
  refine ⟨⟨t+1,w,false,y,valid,ready,ins,by simp⟩,rfl,rfl,rfl,rfl,?_⟩
  rw [← same]
  exact big ne

theorem Drives.success (D : Drives C e c M p) (valid : Valid C hp w)
    (ok : Granted hp 3 (encode ((job C (s+1) false w,x ++ [0]) : Task))
      u t (chain C w) (bits w) x (x.length+1)) :
    ∃ f : Round C c hp (s+1), f.time = t+1 ∧ f.phase = false ∧ f.entries = w ∧
      (out p u).length < (out p f.time).length := by
  have legal := (Switch.space (bits w)).append_legal ok.1.ready.legal
    (show ((Switch.space (bits w)).shift x.length).Legal [0] from
      ((Switch.space (bits w)).shift x.length).zero_mem 1)
  obtain ⟨f,eq,q,z,_,big⟩ := D.choose valid legal (List.prefix_append _ _) (by simp)
    (by simpa only [List.length_append,List.length_singleton] using ok)
  exact ⟨f,eq,q,z,big⟩

theorem Drives.resume (D : Drives C e c M p) (d : Round C c hp s)
    (lt : d.time < t) (same : out p t = out p d.time) (phase : d.phase = true)
    (clean : Clean R s d.entries) (a : Action C hp s t d.entries none x) :
    ∃ f : Round C c hp (s+1), Advances R d f := by
  obtain ⟨pos,go⟩ := a
  let k : Task := (job C (s+1) false d.entries,x ++ [0])
  change p t (run p t) = askRoom 3 (encode k) (chain C d.entries) x (x.length+1) at go
  obtain ⟨u,gt,_,ok|bad⟩ := pos.cover D.handle D.recover go
  · obtain ⟨f,eq,b,z,big⟩ := D.success (s := s) d.valid ok
    refine ⟨f,by omega,.normal (b := false) (.inr (.inr ⟨clean,phase,z,rfl⟩)) (fun _ => b),?_⟩
    rw [same] at big
    exact fun _ => big
  · obtain ⟨f,le,b,step⟩ := D.aborted d.valid clean (x ++ [0]) bad
    exact ⟨f,by omega,phase.symm ▸ step,by simp [b]⟩

theorem Drives.advance (D : Drives C e c M p) (scans : Diagram.Scans R e c)
    (d : Round C c hp s) : ∃ f : Round C c hp (s+1), Advances R d f := by
  obtain ⟨a,t,y,lt,same,ok,act⟩ := D.prepare scans d
  rcases Diagram.select ok with ⟨cut,r,pre,clean,fail,_⟩|⟨le,clean,pass,_⟩
  · rw [chooseBit,ite_eq_left cut] at act
    obtain ⟨f,eq,b,z,entries⟩ := D.add (d.valid.suffix (List.take_prefix _ _)).1 act
    exact ⟨f,by omega,.normal (b := true) (.inl ⟨_,r,z,pre,clean,fail,entries,rfl⟩)
      (by simp),by simp [b]⟩
  rw [List.take_of_length_le le,chooseBit,ite_eq_right (Nat.not_lt.mpr le)] at act
  cases h : d.phase with
  | false =>
    rw [h,Bool.cond_false] at act
    obtain ⟨f,eq,b,z,entries⟩ := D.add d.valid act
    exact ⟨f,by omega,.normal (b := true) (.inr (.inl ⟨clean,h,_,z,pass,entries,rfl⟩))
      (by simp),by simp [b]⟩
  | true =>
    rw [h,Bool.cond_true] at act
    exact D.resume d lt same h clean act

end LIS.Full.Splitting.Priority
