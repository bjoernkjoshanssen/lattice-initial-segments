module
public import LatticeInitialSegments.WriterMachine

/-! Primitive recursive operations on the finite registers of the writer
machine. All functions are total on raw data, including empty stacks. -/
@[expose] public section
namespace LIS.Full.Machine
set_option synthInstance.maxSize 2048

theorem logs_pr : Primrec₂ logs := Primrec.list_getD []

theorem install_pr : Primrec install := by
  have a : Primrec (fun r : Reg => r.2.1) := .comp .fst .snd
  have b : Primrec (fun r : Reg => r.2.2) := .comp .snd .snd
  have m : Primrec (fun r : Reg => r.1) := .fst
  have update := (Primrec.list_concat.comp m (.const [])).pair
    ((Primrec.const ([] : List (ℕ × List Rows))).pair (Primrec.list_cons.comp (.comp .list_length m) b))
  exact Primrec.ite (Primrec.eq.comp a (.const [])) update .id

theorem retire_pr : Primrec retire :=
  Primrec.ite (Primrec.eq.comp (.comp .fst .snd) (.const []))
    (Primrec.fst.pair ((Primrec.const []).pair (Primrec.list_tail.comp (.comp .snd .snd)))) .id

theorem enter_pr : Primrec enter := by
  have a : Primrec (fun r : Reg => r.2.1) := .comp .fst .snd
  have b : Primrec (fun r : Reg => r.2.2) := .comp .snd .snd
  have i := (Primrec.list_getD 0).comp b (.const 0)
  have w := i.pair (logs_pr.comp Primrec.fst i)
  have update := Primrec.fst.pair ((Primrec.list_cons.comp w a).pair (Primrec.list_tail.comp b))
  exact Primrec.ite (Primrec.eq.comp b (.const [])) .id update

theorem publish_pr : Primrec₂ publish := by
  let T := Reg × List Rows
  have a : Primrec (fun z : T => z.1.2.1) := .comp .fst (.comp .snd .fst)
  have b : Primrec (fun z : T => z.1.2.2) := .comp .snd (.comp .snd .fst)
  have w := (Primrec.list_getD (0,[])).comp a (.const 0)
  have i := Primrec.fst.comp w
  have l := Primrec.list_append.comp (Primrec.snd.comp w) Primrec.snd
  have m := Primrec.list_set.comp (Primrec.fst.comp .fst) (i.pair l)
  have update := m.pair ((Primrec.list_tail.comp a).pair (Primrec.list_cons.comp i b))
  exact Primrec.ite (Primrec.eq.comp a (.const [])) .fst update

theorem act_pr : Primrec₂ act := by
  have key : Primrec (fun z : Reg × Op => z.2.1) := .comp .fst .snd
  exact Primrec.ite (Primrec.eq.comp key (.const 1)) (install_pr.comp .fst)
    (Primrec.ite (Primrec.eq.comp key (.const 2)) (retire_pr.comp .fst)
      (Primrec.ite (Primrec.eq.comp key (.const 3)) (enter_pr.comp .fst)
        (Primrec.ite (Primrec.eq.comp key (.const 4)) (publish_pr.comp .fst (.comp .snd .snd)) .fst)))

end LIS.Full.Machine
