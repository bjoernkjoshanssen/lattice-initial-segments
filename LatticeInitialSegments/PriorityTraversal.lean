module
public import LatticeInitialSegments.PriorityAdvance

/-! Run the interleaved diagram and splitting scheduler forever. Choice
selects the times of sound rounds in the proof only. The computable
machine does not inspect these times or the limiting diagram. -/
@[expose] public section
namespace LIS.Full.Splitting.Priority
open Guess Machine Cover Encodable
set_option synthInstance.maxSize 4096

variable {C : Routes} {R : Test} {p : Policy} {hp : Computable₂ p} {M : Engine}
  {c : Program} {e t u s : ℕ} {w v : Entries} {x : Word} {b q : Bool}

theorem Drives.traversal (D : Drives C e c M p) (scans : Diagram.Scans R e c)
    (hp : Computable₂ p) : Nonempty (Rounds C R hp) := by
  let start : Round C c hp 0 := ⟨0,[],false,[],.empty,Position.initial hp,D.start,by simp⟩
  let f : ∀ s, Round C c hp s := Nat.rec start fun _ d => (D.advance scans d).choose
  have step (s : ℕ) : Advances R (f s) (f (s+1)) := (D.advance scans (f s)).choose_spec
  exact ⟨⟨fun s => (f s).time,fun s => (f s).entries,fun s => (f s).phase,
    fun s => (f s).input,strictMono_nat_of_lt_succ (fun s => (step s).1),
    ⟨rfl,rfl,fun s => (step s).2.1⟩,fun s => (f s).valid,fun s => (f s).pos,
    fun s => (step s).2.2⟩⟩

/-- S holds for the actual scheduler, for every scan program satisfying
its bounded specification. No assumption about later publications,
stabilization, total parent trees or eventual success of attempts. -/
theorem scheduler_splitting (C : Routes) (M : Engine) (T : TreeTest)
    (scans : Diagram.Scans R e c) :
    ∃ (D : Rounds C R (scheduler_comp C e c M T)) (P : Diagram.Paths D.toTrace),
      P.Splitting := by
  obtain ⟨D⟩ := (drives C e c M T).traversal scans (scheduler_comp C e c M T)
  obtain ⟨P⟩ := D.fuse
  exact ⟨D,P,D.splitting P⟩

variable {L : Type} [SemilatticeSup L] [BoundedOrder L]

/-- The range is the entire lower cone. Injectivity is a different
requirement and is deliberately absent here. -/
theorem range_eq {T : Diagram.Trace R hp} (P : Diagram.Paths T) (split : P.Splitting)
    (iso : Limit R ≃o L) : Set.range (P.interpret iso) = Set.Iic (degree P.G) := by
  ext a
  constructor
  · rintro ⟨b,rfl⟩
    exact ((P.interpret iso).monotone le_top).trans (P.top iso).le
  · intro le
    obtain ⟨Y,rfl⟩ := Post.representative a
    obtain ⟨e,comp⟩ := FiniteUse.represents ((degree_le Y P.G).mp le)
    obtain ⟨n,k,h⟩ := split e Y comp
    exact ⟨iso (cell ⟨n,k⟩),(P.projection iso n k).trans h.symm⟩

/-- An end-to-end test of splitting on changing lattices. The image of
the actual projection map is exactly the initial segment. The bound is
weak and different labels may still have the same degree. -/
theorem projections [Nontrivial L] (S : SigmaThreePresentable (degree Post.zero) L) :
    ∃ (R : Test) (iso : Limit R ≃o L) (p : Policy) (hp : Computable₂ p)
      (T : Diagram.Trace R hp) (P : Diagram.Paths T) (f : L →o TotalDegree),
      (∀ n (k : Stage (path R n)), f (iso (cell ⟨n,k⟩)) = degree (Guess.project k (P.source n))) ∧
      f ⊥ = ⊥ ∧ f ⊤ = degree P.G ∧ degree P.G ≤ Post.degreeJump ⊥ ∧
      (∀ a b, f (a ⊔ b) = f a ⊔ f b) ∧ P.Splitting ∧ Set.range f = Set.Iic (degree P.G) := by
  obtain ⟨R,e,c,⟨iso⟩,scans⟩ := Diagram.of_sigmaThree S
  obtain ⟨C⟩ := routes
  obtain ⟨M⟩ := engine
  obtain ⟨T⟩ := treeTest
  obtain ⟨D,P,split⟩ := scheduler_splitting C M T scans
  refine ⟨R,iso,_,_,D.toTrace,P,P.interpret iso,P.projection iso,P.bottom iso,P.top iso,?_,
    P.join iso,split,range_eq P split iso⟩
  change degree P.G ≤ Post.degreeJump (degree Post.zero)
  rw [Post.degreeJump_degree]
  exact P.bound

end LIS.Full.Splitting.Priority
