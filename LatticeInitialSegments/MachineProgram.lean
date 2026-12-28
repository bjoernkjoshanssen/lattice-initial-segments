module
public import LatticeInitialSegments.MachineStep
public import LatticeInitialSegments.WriterProgram

/-! Compile one whole stage, including the scan of questions referring to
different routes. The instruction itself is an input to this program. -/
@[expose] public section
namespace LIS.Full.Machine
set_option synthInstance.maxSize 2048

theorem top_pr : Primrec top :=
  (Primrec.list_getD default).comp Primrec.list_reverse (.const 0)

theorem stem_pr : Primrec stem := by
  unfold stem
  exact Primrec.snd.comp (.comp .snd (.comp .snd .fst))

theorem entry_pr : Primrec₂ entry := by
  let T := Config × Instruction
  have a : Primrec (fun z : T => z.1.1.2) := .comp .snd (.comp .fst .fst)
  have p : Primrec (fun z : T => z.2.2) := .comp .snd .snd
  have n := Primrec.snd.comp p
  have ext := Primrec.list_append.comp ((stem_pr.comp top_pr).comp (.comp .snd .fst))
    (Primrec.snd.comp (Primrec.snd.comp n))
  exact ((Primrec.fst.comp p).pair a).pair ((Primrec.fst.comp n).pair
    ((Primrec.fst.comp (.comp .snd n)).pair ext))

theorem freeze_pr : Primrec freeze :=
  Primrec.fst.pair ((Primrec.const []).pair (.comp .snd .snd))

theorem execute_pr : Primrec (fun z : Reg × Op × Event => execute z.1 z.2.1 z.2.2) := by
  have e : Primrec (fun z : Reg × Op × Event => z.2.2) := .comp .snd .snd
  have has := Primrec.option_isSome.comp (Primrec.fst.comp (Primrec.fst.comp (.comp .fst e)))
  have result := Primrec.cond (pending_pr.comp e) (freeze_pr.comp .fst)
    (Primrec.cond has .fst (act_pr.comp .fst (.comp .fst .snd)))
  unfold execute
  exact result

theorem finish_pr : Primrec (fun z : Config × Op × List Event => finish z.1 z.2.1 z.2.2) := by
  let T := Config × Op × List Event
  have r : Primrec (fun z : T => z.1.1) := .comp .fst .fst
  have l : Primrec (fun z : T => z.2.2) := .comp .snd .snd
  have e := top_pr.comp l
  have yes := execute_pr.comp (r.pair ((Primrec.fst.comp .snd).pair e))
  have no := (Primrec.fst.comp r).pair (Primrec.snd.comp (.comp .fst (.comp .fst e)))
  have lt := Primrec.nat_lt.comp (Primrec.list_length.comp (.comp .snd .fst))
    (Primrec.list_length.comp l)
  have result := (Primrec.ite lt yes no).pair l
  unfold finish
  exact result

theorem tick_pr : Primrec (fun z : ℕ × Config × Instruction => tick z.1 z.2.1 z.2.2) := by
  let T := ℕ × Config × Instruction
  have x : Primrec (fun z : T => z.2.1) := .comp .fst .snd
  have i : Primrec (fun z : T => z.2.2) := .comp .snd .snd
  have m := Primrec.fst.comp (Primrec.fst.comp x)
  have k := entry_pr.comp x i
  have e := issue_pr.comp (m.pair (Primrec.fst.pair k))
  have l := scan_pr.comp (m.pair (Primrec.fst.pair (e.pair (.comp .snd x))))
  have result := finish_pr.comp (x.pair ((Primrec.fst.comp i).pair l))
  unfold tick cycle
  exact result

end LIS.Full.Machine
