module
public import LatticeInitialSegments.DiagonalPoll

/-! Every completed round has committed its diagonal choice.
A refusal leaves the phase unfinished and makes the original ranked
interruption step. Stabilization therefore applies without any change. -/
@[expose] public section
namespace LIS.Full.Splitting.Priority.Diag
open Guess Machine Cover Encodable
set_option synthInstance.maxSize 4096

variable {C : Routes} {R : Test} {p : Policy} {hp : Computable₂ p} {M : Engine}
  {c : Program} {e t u s : ℕ} {w v : Entries} {x : Word} {b q : Bool}
variable {j : Program} {S : Selector}

def AdvancesD (R : Test) (d : Round C c hp s) (f : Round C c hp (s+1)) :=
  Advances R d f ∧ (f.phase = false → Played C hp f.entries f.input)

theorem complete (D : Drives C e c M p (strategy C S j)) (ok : Query.Accepts j TestAt)
    (d : Round C c hp s)
    (lt : d.time < t) (same : out p t = out p d.time) (phase : d.phase = true)
    (clean : Clean R s d.entries)
    (a : Action C hp s t d.entries none x (strategy C S j)) :
    ∃ f : Round C c hp (s+1), AdvancesD R d f := by
  obtain ⟨pos,go⟩ := a
  obtain rfl := fresh_input d phase lt same pos
  obtain ⟨k,later,y,here,played,ins⟩ := poll (s := s) D ok pos go
  have stem : out p k = out p d.time := by
    rw [here.aligned,pos.ready.stable later.le,← pos.aligned,same]
  let task : Task := (job C (s+1) false d.entries,y)
  change p k (run p k) = askRoom 3 (encode task) (chain C d.entries) [] y.length at ins
  obtain ⟨u,gt,_,granted|bad⟩ := here.cover D.handle D.recover ins
  · obtain ⟨_,sep,choice⟩ := played
    obtain ⟨legal,ne⟩ := choice.legal sep
    obtain ⟨f,eq,q,z,input,big⟩ := D.choose (s := s) d.valid legal List.nil_prefix ne granted
    refine ⟨f,⟨by omega,.normal (b := false) (.inr (.inr ⟨clean,phase,z,rfl⟩))
      (fun _ => q),fun _ => stem ▸ big⟩,?_⟩
    intro _
    rw [z,input]
    exact ⟨_,sep,choice⟩
  · obtain ⟨f,le,b,step⟩ := D.aborted d.valid clean y bad
    exact ⟨f,⟨by omega,phase.symm ▸ step,by simp [b]⟩,by simp [b]⟩

theorem advance (D : Drives C e c M p (strategy C S j)) (ok : Query.Accepts j TestAt)
    (scans : Diagram.Scans R e c) (d : Round C c hp s) :
    ∃ f : Round C c hp (s+1), AdvancesD R d f := by
  obtain ⟨a,t,y,lt,same,g,act⟩ := D.prepare scans d
  rcases Diagram.select g with ⟨cut,r,pre,clean,fail,_⟩|⟨le,clean,pass,_⟩
  · rw [chooseBit,ite_eq_left cut] at act
    obtain ⟨f,eq,b,z,entries⟩ := D.add (d.valid.suffix (List.take_prefix _ _)).1 act
    exact ⟨f,⟨by omega,.normal (b := true) (.inl ⟨_,r,z,pre,clean,fail,entries,rfl⟩)
      (by simp),by simp [b]⟩,by simp [b]⟩
  rw [List.take_of_length_le le,chooseBit,ite_eq_right (Nat.not_lt.mpr le)] at act
  cases h : d.phase with
  | false =>
    rw [h,Bool.cond_false] at act
    obtain ⟨f,eq,b,z,entries⟩ := D.add d.valid act
    exact ⟨f,⟨by omega,.normal (b := true) (.inr (.inl ⟨clean,h,_,z,pass,entries,rfl⟩))
      (by simp),by simp [b]⟩,by simp [b]⟩
  | true =>
    rw [h,Bool.cond_true] at act
    exact complete D ok d lt same h clean act

theorem traversal (D : Drives C e c M p (strategy C S j)) (ok : Query.Accepts j TestAt)
    (scans : Diagram.Scans R e c) (hp : Computable₂ p) :
    ∃ H : Rounds C R hp, MeetsD H := by
  let start : Round C c hp 0 := ⟨0,[],false,[],.empty,Position.initial hp,D.start,by simp⟩
  let f : ∀ s, Round C c hp s := Nat.rec start fun _ d => (advance D ok scans d).choose
  have step (s : ℕ) : AdvancesD R (f s) (f (s+1)) := (advance D ok scans (f s)).choose_spec
  exact ⟨⟨fun s => (f s).time,fun s => (f s).entries,fun s => (f s).phase,
    fun s => (f s).input,strictMono_nat_of_lt_succ (fun s => (step s).1.1),
    ⟨rfl,rfl,fun s => (step s).1.2.1⟩,fun s => (f s).valid,fun s => (f s).pos,
    fun s => (step s).1.2.2⟩,fun s => (step s).2⟩

theorem scheduler_requirements (C : Routes) (M : Engine) (T : TreeTest)
    (S : Selector) (ok : Query.Accepts j TestAt) (scans : Diagram.Scans R e c) :
    ∃ (H : Rounds C R (scheduler_comp C e c M T (strategy C S j))) (P : Diagram.Paths H.toTrace),
      P.Diagonal ∧ P.Splitting := by
  obtain ⟨H,d⟩ := traversal (drives C e c M T (strategy C S j)) ok scans
    (scheduler_comp C e c M T (strategy C S j))
  obtain ⟨P⟩ := H.fuse
  exact ⟨H,P,diagonal H d P,H.splitting P⟩

end LIS.Full.Splitting.Priority.Diag
