module
public import LatticeInitialSegments.PriorityProgram

/-! Ordinary computability of the complete scan and splitting loop. -/
@[expose] public section
namespace LIS.Full.Splitting.Priority
open Guess Machine Cover Encodable
set_option synthInstance.maxSize 4096

theorem actOn_comp (C : Routes) (B : Strategy := plain) :
    Computable (fun z : Plan × Word × ℕ => actOn C z.1 z.2.1 z.2.2 B) := by
  let A := Plan × Word × ℕ
  have v : Primrec (fun z : A => z.1.2) := .comp .snd .fst
  have o := Primrec.fst.comp (.comp .snd v)
  have f := Primrec.snd.comp (.comp .snd v)
  have x : Primrec (fun z : A => z.2.1) := .comp .fst .snd
  have s : Primrec (fun z : A => z.1.1) := .comp .fst .fst
  have b := Primrec.option_getD.comp (.comp .fst v) (.const false)
  have u := child_pr.comp (o.pair b)
  have g := Primrec.list_cons.comp (o.pair (x.pair ((Primrec.option_some.comp b).pair
    (.const (none : Option (ℕ × Route × ℕ × ℕ)))))) f
  have args := (Primrec.list_length.comp o).pair (.const ([] : Word))
  have start := (install_pr C).to_comp.comp (s.to_comp.pair (u.to_comp.pair (g.to_comp.pair
    (args.to_comp.pair ((top_comp.comp u.to_comp).pair (.comp .snd .snd))))))
  exact Computable.cond (Primrec.option_isSome.comp (.comp .fst v)).to_comp start
    (B.start_comp.comp (s.pair (o.pair (f.pair x))).to_comp)

theorem restart_pr (C : Routes) (c : Program) :
    Primrec (restartJob C c) := by
  have r : Primrec (fun z : ℕ × ℕ × ℕ => z.2.1) := .comp .fst .snd
  have h := notice_pr.comp r
  have o := Primrec.fst.comp (.comp .fst h)
  have e := Primrec.fst.comp (.comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .fst h)))))
  have g := rest_pr.comp r
  have a := Primrec.fst.comp (.comp .snd (.comp .snd h))
  have x := target_pr.comp r
  have start := (install_pr C).comp (Primrec.fst.pair (o.pair (g.pair ((e.pair x).pair
    ((Primrec.option_getD.comp a (.const 0)).pair (.comp .snd .snd))))))
  have f := Primrec.list_cons.comp (o.pair (x.pair
    ((Primrec.const (none : Option Bool)).pair (.const (none : Option (ℕ × Route × ℕ × ℕ)))))) g
  exact Primrec.cond (Primrec.option_isSome.comp a) start
    ((beginScan_pr c).comp (Primrec.fst.pair ((Primrec.const true).pair (o.pair f))))

theorem delivered_comp (c : Program) : Computable₂ (delivered c) := by
  have d : Primrec (fun z : Task × Config => z.1.1) := .comp .fst .fst
  have b := (Primrec.encode.comp (Primrec.fst (α := Task) (β := Config))).pair
    (.const (none : Option ℕ))
  have go := (commit_comp 3).comp (b.pair ((Primrec.snd.comp (.comp .snd (.comp .snd d))).pair
    ((Primrec.snd.comp .fst).pair .snd))).to_comp
  exact Computable.cond (Primrec.fst.comp (.comp .snd d)).to_comp
    ((beginScan_pr c).comp d).to_comp go

theorem exitCall_pr (C : Routes) (c : Program) : Primrec₂ (exitCall C c) := by
  have a : Primrec (fun z : Reply × ℕ => z.1.2) := .comp .snd .fst
  have d := Primrec.fst.comp ((unpack_pr (A := Task)).comp
    (.comp .fst (Primrec.fst (α := Reply) (β := ℕ))))
  unfold Primrec₂ exitCall
  refine Primrec.cond (Primrec.option_isSome.comp a) ?_ ?_
  · exact (restart_pr C c).comp ((Primrec.fst.comp d).pair
      ((Primrec.option_getD.comp a (.const 0)).pair .snd))
  · exact (beginScan_pr c).comp d

theorem dispatch_comp (C : Routes) (e : ℕ) (c : Program) (B : Strategy := plain) :
    Computable₂ (dispatch C e c B) := by
  let A := ℕ × Config
  have v : Primrec (fun z : A => top z.2.2) := top_pr.comp (.comp .snd .snd)
  have k := Primrec.fst.comp (TrialJump.key_pr.comp v)
  have test (a : ℕ) := (Primrec.eq.comp k (.const a)).decide.to_comp
  have i : Primrec (fun z : A => z.2.1.1.length) :=
    Primrec.list_length.comp (.comp .fst (.comp .fst .snd))
  have b : Primrec (fun z : A => reply z.2) := reply_pr.comp .snd
  have d := (unpack_pr (A := Job)).comp (.comp .fst (TrialJump.data_pr.comp v))
  have l := plan_pr.comp d ((Diagram.read_pr e).comp v)
  have one := (Repair.step_comp 2).comp (((lookup_pr C).comp l).to_comp.pair Computable.id)
  have two := (actOn_comp C B).comp (((unpack_pr (A := Plan)).comp
    (.comp .fst (Repair.target_pr.comp v))).pair (((unpack_pr (A := Word)).comp
      (TrialJump.trial_pr.comp v)).pair i)).to_comp
  have ok := (delivered_comp c).comp (unpack_pr.comp (.comp .fst b)).to_comp .snd
  have done := ((exitCall_pr C c).comp b i).to_comp
  refine (Computable.cond (test 1) one (Computable.cond (test 2) two
    (Computable.cond (test (3+4)) ok
      (Computable.cond (test (3+6)) done
        (Computable.cond (test 11) (B.answer_comp.comp v.to_comp) (.const (beginScan c initial))))))).of_eq ?_
  intro z
  simp only [dispatch,data,Diagram.word,id,Bool.cond_eq_ite,decide_eq_true_eq]

theorem scheduler_comp (C : Routes) (e : ℕ) (c : Program) (M : Engine) (T : TreeTest)
    (B : Strategy := plain) : Computable₂ (scheduler C e c M T B) :=
  system_comp _ _ _ (Repair.serve_comp (TrialJump.serve_comp (dispatch_comp C e c B)))

end LIS.Full.Splitting.Priority
