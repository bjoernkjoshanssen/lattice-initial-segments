module
public import LatticeInitialSegments.DiagonalAction

/-! One TOT program for the entire requirement phase, given the current
condition and the saved condition at the depth selected by the request. -/
@[expose] public section
namespace LIS.Guess
open Encodable

def Programs.task (p : Programs) (e : ℕ) : AvoidanceSearch.Description :=
  (p.1,p.2.1,e,p.2.2)

theorem task_pr : Primrec₂ Programs.task :=
  (Primrec.fst.comp .fst).pair ((Primrec.fst.comp (.comp .snd .fst)).pair
    (Primrec.snd.pair (.comp .snd (.comp .snd .fst))))

def Presents.task {p : Programs} {E : Condition} (h : Presents p E) (e : ℕ) :
    AvoidanceSearch.Task := ⟨E,Programs.task p e,h.1,h.2.2,h.2.1⟩

namespace AvoidanceSearch

def Answered (g : ℕ →. ℕ) (i : Task) (o : Output) :=
  encode o ∈ g (encode i.ix) ∧ Realizes i o

def Result (g : ℕ →. ℕ) (i : Task) (p : Programs) :=
  ∃ F, Presents p F ∧ F.o = i.E.o ∧ i.E.Refines F ∧ i.E.root.length < F.root.length ∧
    ∀ w : History, i.ix.2.2.1 = w.length - 1 → numberedReq g w i.E F

theorem next_input : Primrec (fun z : Split.Input × Output =>
    (z.1.1,Programs.task z.2.2 z.1.2.2.2.1)) :=
  (Primrec.fst.comp .fst).pair (task_pr.comp (.comp .snd .snd)
    (.comp .fst (.comp .snd (.comp .snd (.comp .snd .fst)))))

theorem uniformNSE {g : ℕ →. ℕ} (hg : RecursiveIn {oracle tot} g) (ok : Procedure g) :
    Action tot Split.input (Result g) := by
  have first : Action tot Task.ix (Answered g) := by
    refine ⟨g,hg,fun i => ?_⟩
    obtain ⟨o,u,e⟩ := ok i
    exact ⟨o,u,u,e⟩
  have n : Action tot Split.input (Answered g) :=
    first.pre Computable.snd id (fun _ => rfl)
  apply n.seq
  obtain ⟨s,hs,d⟩ := Split.uniformSE
  have se : Action tot Split.input Split.Result := ⟨s,hs,d⟩
  let next := fun j : Action.Next (Answered g) =>
    let i := j.val.1
    let o := j.val.2
    let t := j.property.2.choose_spec
    let h : Presents o.2 (i.E.restrict o.1 j.property.2.choose 0) := t.2
    h.task i.ix.2.2.1
  have step := se.pre (jx := Action.nextIx Split.input (Answered g))
    next_input.to_comp next (fun _ => rfl)
  apply step.weaken
  intro j p h
  let i := j.val.1
  let o := j.val.2
  have l : i.E.src.Legal o.1 := j.property.2.choose
  have r := i.E.restrict_refines _ l 0
  obtain ⟨F,u,e,t,b,c⟩ := h
  refine ⟨F,u,e,r.trans t,lt_of_le_of_lt r.roots.length_le b,fun w eq =>
    ⟨i,o,rfl,eq,j.property.1,j.property.2,l,t,?_⟩⟩
  unfold splittingReq
  rw [← eq]
  exact c

end AvoidanceSearch

namespace Execute

def Result (s g : ℕ →. ℕ) (i : Task) (p : Programs) :=
  ∃ F, Presents p F ∧ F.o = i.E.o ∧ i.E.Refines F ∧ i.E.root.length < F.root.length ∧
    allReq s g i.w i.E F

theorem uniformReq {s g : ℕ →. ℕ} (hs : RecursiveIn {oracle halts} s) (d : Diagonal.Procedure s)
    (hg : RecursiveIn {oracle tot} g) (a : AvoidanceSearch.Procedure g) :
    Action tot ix (Result s g) := by
  have first := (diagonal hs d).lift halts_le_tot
  apply first.seq
  let next := fun j : Action.Next (doneD s) =>
    (show Presents j.val.2 j.property.choose from j.property.choose_spec.1).task
      (j.val.1.w.length - 1)
  have prep : Primrec (fun z : Input × Programs => (z.1.1.1,Programs.task z.2 z.1.2.1)) :=
    (Primrec.fst.comp (.comp .fst .fst)).pair (task_pr.comp .snd (.comp .fst (.comp .snd .fst)))
  have step := (AvoidanceSearch.uniformNSE hg a).pre (jx := Action.nextIx ix (doneD s))
    prep.to_comp next (by
      intro j
      exact Prod.ext j.property.choose_spec.2.1.symm rfl)
  apply step.weaken
  intro j p h
  obtain ⟨_,e,r,f⟩ := j.property.choose_spec
  obtain ⟨F,u,l,t,b,c⟩ := h
  exact ⟨F,u,l.trans e,r.trans t,lt_of_le_of_lt r.roots.length_le b,
    j.property.choose,e,r,f,t,c _ rfl⟩

open scoped Computability

/-- Use the same oracle X as the presentation, with TOT reducible to X. -/
theorem requirements {X : RealSeq} (low : oracle tot ≤ᵀ oracle X) :
    ∃ (s g : ℕ →. ℕ), RecursiveIn {oracle halts} s ∧ Diagonal.Procedure s ∧
      RecursiveIn {oracle tot} g ∧ AvoidanceSearch.Procedure g ∧ Action X ix (Result s g) := by
  obtain ⟨s,hs,d⟩ := Diagonal.uniform
  obtain ⟨g,hg,a⟩ := AvoidanceSearch.uniformN
  exact ⟨s,g,hs,d,hg,a,(uniformReq hs d hg a).lift low⟩

end Execute
end LIS.Guess
