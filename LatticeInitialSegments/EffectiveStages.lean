module
public import LatticeInitialSegments.StageBranches

/-! Assemble the scheduler and the three refinement procedures, then
iterate with the same oracle as the presentation. -/
@[expose] public section
namespace LIS.Guess
open Encodable
open scoped Computability

namespace Scheduler
variable {X : RealSeq} {R : Test} {s g : ℕ →. ℕ}

private theorem pull {I J : Type} {A B : Type} [Primcodable A] [Primcodable B]
    {k : I → A} {l : J → A} {P : I → B → Prop} {Q : J → B → Prop}
    (h : Action X k P) (f : J → I) (e : ∀ j, l j = k (f j))
    (d : ∀ j, P (f j) = Q j) : Action X l Q := by
  obtain ⟨u,hu,g⟩ := h
  refine ⟨u,hu,fun j => ?_⟩
  rw [e,← d]
  exact g (f j)

theorem dispatch (a : Action X Execute.ix (Execute.Result s g)) :
    Action X (@ix R) (Result (allReq s g)) := by
  let p := fun z : Data => decide (depth z < (stack z).length)
  have hp : Primrec p := (Primrec.nat_lt.comp depth_pr (.comp .list_length stack_pr)).decide
  have yes (i : {i : Frame R // p (ix i) = true}) : i.val.n < i.val.x.w.length := by
    simpa [p,depth,stack,ix,Config.code,books] using i.property
  have no (i : {i : Frame R // p (ix i) = false}) : i.val.x.w.length ≤ i.val.n := by
    simpa [p,depth,stack,ix,Config.code,books] using i.property
  apply Action.branch hp.to_comp
  · exact pull (fixAction (R := R) (X := X) (allReq s g))
      (fun i => ⟨i.val,yes i⟩) (fun _ => rfl) (fun _ => rfl)
  apply Action.branch flag_pr.to_comp
  · exact pull (runAction (R := R) a)
      (fun i => ⟨i.val.val,no i.val,i.property⟩) (fun _ => rfl) (fun _ => rfl)
  · exact pull (switchAction (R := R) (X := X) (allReq s g))
      (fun i => ⟨i.val.val,no i.val,i.property⟩) (fun _ => rfl) (fun _ => rfl)

abbrev Tick := ℕ × Config
def input (i : Tick) : Input := (i.1,i.2.code)
def out (R : Test) (req : Requirement) (i : Tick) (z : Description) :=
  ∃ y : Config, y.code = z ∧ Step R req i.1 i.2.state y.state

theorem advance (r : Relative X (fun z : Node × ℕ => R z.1 z.2))
    (a : Action X Execute.ix (Execute.Result s g)) :
    Action X input (out R (allReq s g)) := by
  let u := fun i : Tick => (i.1,i.2.now.E.o)
  have c : Computable (fun z : Input => (z.1,z.2.2.2.1)) :=
    Computable.fst.pair (.comp .fst (.comp .snd (.comp .snd .snd)))
  apply ((Control.control (R := R) r).pre (jx := input) c u (fun _ => rfl)).seq
  exact pull (dispatch (R := R) a)
    (fun i => ⟨i.val.1.1,i.val.1.2,i.val.2.1,i.val.2.2,i.property⟩) (fun _ => rfl) (fun _ => rfl)

def full (x : Config) := (x.now.E.root,x.code)

theorem attach (req : Requirement) (a : Action X input (out R req)) :
    Action X (fun i : Tick => (i.1,full i.2)) (fun i z =>
      ∃ y : Config, full y = z ∧ Step R req i.1 i.2.state y.state) := by
  have c : Computable (fun z : ℕ × Word × Description => (z.1,z.2.2)) :=
    Computable.fst.pair (.comp .snd .snd)
  let jx := fun i : Tick => (i.1,full i.2)
  apply (a.pre (jx := jx) c id (fun _ => rfl)).seq
  let I := Action.Next (out R req)
  let y := fun i : I => i.property.choose
  let k := Action.nextIx jx (out R req)
  have eq (i : I) : (y i).code = i.val.2 := i.property.choose_spec.1
  have code : Uniform k (fun i (_ : ℕ) => (y i).code) := by
    simp_rw [eq]
    exact .param .snd
  have node : Uniform k (fun i => (y i).now.E.tree.node) := by
    have cp : Computable (fun z : (ℕ × Word × Description) × Description =>
        z.2.2.2.2.2.1) :=
      .comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd .snd))))
    apply Uniform.fromIndex cp
    intro i
    change Index i.val.2.2.2.2.2.1 _
    rw [← eq i]
    exact (y i).now.ok.2.1
  exact Action.ordinary (ix := k) (f := fun i => full (y i))
    ((node.comp (Uniform.constant [])).pair code) (fun i => ⟨_,rfl,i.property.choose_spec.2⟩)

theorem implement (r : Relative X (fun z : Node × ℕ => R z.1 z.2))
    (a : Action X Execute.ix (Execute.Result s g)) :
    Nonempty (Implementation X R (allReq s g)) := by
  obtain ⟨step,recStep,h⟩ := attach _ (advance (R := R) r a)
  obtain ⟨p,hp⟩ := presents_exists Condition.start
  let x : Config := ⟨[],false,⟨_,p,hp⟩,initialState.fits,by simp⟩
  refine ⟨⟨fun u n => ∃ y : Config, y.state = u ∧ encode (full y) = n,
    ?_,encode (full x),⟨x,rfl,rfl⟩,step,recStep,?_⟩⟩
  · rintro _ _ ⟨y,rfl,rfl⟩
    simp [full,Config.state]
  · rintro t _ _ ⟨y,rfl,rfl⟩
    obtain ⟨_,m,z,rfl,d⟩ := h (t,y)
    exact ⟨_,_,m,⟨z,rfl,rfl⟩,d⟩

end Scheduler

theorem effectiveStages {X : RealSeq} (low : oracle tot ≤ᵀ oracle X) : EffectiveStages X := by
  intro test r
  obtain ⟨s,g,hs,d,hg,b,a⟩ := Execute.requirements low
  exact ⟨s,g,hs,d,hg,b,Scheduler.implement (R := fun o n => test o n = true) r a⟩

/-- The prescribed-bound initial segment theorem in relative Σ₂ normal form.
The totality set represents the second jump of the computable degree. -/
theorem initial_segment {X : RealSeq} {L : Type} [SemilatticeSup L] [BoundedOrder L]
    (low : oracle tot ≤ᵀ oracle X) (S : SigmaTwo X L) :
    ∃ G, degree G < degree X ∧ Nonempty (L ≃o Set.Iic (degree G)) :=
  initial_segment_of_stages low S (effectiveStages low)

end LIS.Guess
