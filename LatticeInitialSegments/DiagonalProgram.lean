module
public import LatticeInitialSegments.DiagonalReflection

/-! At a fresh attempt issue the diagonal question before asking for
room. Either reply chooses a nonempty word. The recursive calls will
then secure all the coverage needed for that exact word, or interrupt. -/
@[expose] public section
namespace LIS.Full.Splitting.Priority.Diag
open Guess Machine Cover Encodable
set_option synthInstance.maxSize 4096

abbrev Call := ℕ × Node × Chain

def problem (S : Selector) (o : Node) : Problem :=
  (o,o.length-1,S.pick o (o.length-1))

def addressed (C : Routes) (d : Call) :=
  route C d.2.1 d.2.2 (Guess.request (d.2.1.length-1)).1

def probe (C : Routes) (S : Selector) (j : Program) (d : Call) : Instruction :=
  ((0,[]),some (question (addressed C d) j (problem S d.2.1)),encode (11,encode d),[],[])

def pick (a : Pair) (reply : Option ℕ) : Word :=
  bif reply.isSome then a.2 ++ (unpack (reply.getD 0) : Query.Answer).1
  else a.1

def askFor (d : Call) (y : Word) :=
  let task : Task := ((d.1,false,d.2),y)
  Priority.request (encode task,d.2.2,[],y.length)

def resume (S : Selector) (a : Event) :=
  let d := (unpack (TrialJump.key a).2 : Call)
  askFor d (pick (problem S d.2.1).2.2 a.2)

theorem problem_comp (S : Selector) : Computable (problem S) := by
  have n : Primrec (fun o : Node => o.length - 1) := Primrec.nat_sub.comp .list_length (.const 1)
  exact Computable.id.pair (n.to_comp.pair (S.comp.comp .id n.to_comp))

theorem addressed_pr (C : Routes) : Primrec (addressed C) := by
  have o : Primrec (fun d : Call => d.2.1) := .comp .fst .snd
  have n := Primrec.nat_sub.comp (Primrec.list_length.comp o) (.const 1)
  exact (route_pr C).comp (o.pair ((Primrec.snd.comp .snd).pair
    (.comp .fst (Guess.request_pr.comp n))))

theorem probe_comp (C : Routes) (S : Selector) (j : Program) : Computable (probe C S j) := by
  have key : Primrec (fun d : Call => encode ((11 : ℕ),encode d)) :=
    Primrec.encode.comp ((Primrec.const _).pair .encode)
  have q := (addressed_pr C).to_comp.pair ((Computable.const false).pair
    ((Computable.const j).pair (Computable.encode.comp ((problem_comp S).comp
      (Computable.fst.comp .snd)))))
  exact (Computable.const _).pair ((Primrec.option_some.to_comp.comp q).pair
    (key.to_comp.pair (.const _)))

theorem pick_pr : Primrec₂ pick := by
  have i := Primrec.option_getD.comp (Primrec.snd (α := Pair) (β := Option ℕ)) (.const 0)
  exact Primrec.cond (Primrec.option_isSome.comp .snd)
    (Primrec.list_append.comp (.comp .snd .fst)
      (.comp .fst ((unpack_pr (A := Query.Answer)).comp i))) (.comp .fst .fst)

theorem askFor_pr : Primrec₂ askFor := by
  have d : Primrec (fun z : Call × Word => z.1) := .fst
  have job := (Primrec.fst.comp d).pair ((Primrec.const false).pair (.comp .snd d))
  have a := Primrec.encode.comp (job.pair .snd)
  exact (show Primrec Priority.request from askRoom_pr 3).comp (a.pair ((Primrec.snd.comp (.comp .snd d)).pair
    ((Primrec.const ([] : Word)).pair (.comp .list_length .snd))))

theorem resume_comp (S : Selector) : Computable (resume S) := by
  have d := (unpack_pr (A := Call)).comp (.comp .snd TrialJump.key_pr)
  have p := (problem_comp S).comp (Primrec.fst.comp (.comp .snd d)).to_comp
  exact askFor_pr.to_comp.comp d.to_comp
    (pick_pr.to_comp.comp (.comp .snd (.comp .snd p)) .snd)

def strategy (C : Routes) (S : Selector) (j : Program) : Strategy where
  start z := probe C S j (z.1,z.2.1,z.2.2.1)
  answer := resume S
  start_comp := (probe_comp C S j).comp
    (Computable.fst.pair ((Computable.fst.comp .snd).pair (.comp .fst (.comp .snd .snd))))
  answer_comp := resume_comp S
  start_safe _ := Nat.zero_ne_add_one 3
  answer_safe _ := Nat.zero_ne_add_one 3

theorem reply (C : Routes) (S : Selector) (j : Program) (d : Call) (z : Config)
    (a : Option ℕ) :
    resume S (entry z (probe C S j d),a) = askFor d (pick (problem S d.2.1).2.2 a) := by
  simp only [resume,TrialJump.key,entry,probe,unpack_encode]

end LIS.Full.Splitting.Priority.Diag
