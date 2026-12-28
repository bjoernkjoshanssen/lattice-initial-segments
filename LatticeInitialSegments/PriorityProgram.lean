module
public import LatticeInitialSegments.AttemptCut

/-! A scheduler for diagram changes and splitting. The proof payloads
are absent from the program. There are exactly two frames per switch,
so a scan can also truncate the chain at a specified depth. Tags 1 and
2 belong to the scan and repair loops. The recursive controller starts
at 3. The job clock advances once per logical round. -/
@[expose] public section
namespace LIS.Full.Splitting.Priority
open Guess Machine Cover Encodable
set_option synthInstance.maxSize 4096

abbrev Job := ℕ × Bool × Node × Chain
abbrev Plan := ℕ × Option Bool × Node × Chain
abbrev Task := Job × Word

def beginScan (c : Program) (d : Job) := Diagram.scan 1 c (encode d) (d.1,d.2.2.1)
def initial : Job := (0,false,[],[])

def plan (d : Job) (a : Diagram.Decision) : Plan :=
  let o := d.2.2.1
  let g := d.2.2.2.drop ((o.length - a.1) * 2)
  let b := if a.1 < o.length then some false else bif d.2.1 then none else some a.2
  (d.1+1,b,o.take a.1,g)

def lookup (C : Routes) (l : Plan) : Repair.Target :=
  (encode l,l.2.2.1,C.route l.2.2.2)

/-- Save the job for *after* allocation. The identifier is the current
length of the permanent memory. -/
def install (C : Routes) (s : ℕ) (o : Node) (f : Chain) (src : Query.Source) (a i : ℕ) :=
  let next : Job := (s,true,o,writer o i (C.route f) src a :: f)
  allocate 3 (encode ((next,[]) : Task)) o

def extended (z : ℕ × Node × Chain × Word) :=
  let d : Job := (z.1,false,z.2.1,z.2.2.1)
  let x := z.2.2.2
  (encode ((d,x ++ [0]) : Task),z.2.2.1,x,Nat.succ x.length)

def request (z : ℕ × Chain × Word × ℕ) := askRoom 3 z.1 z.2.1 z.2.2.1 z.2.2.2
def extend (s : ℕ) (o : Node) (f : Chain) (x : Word) := request (extended (s,o,f,x))

theorem extended_pr : Primrec extended := by
  let A := ℕ × Node × Chain × Word
  have g : Primrec (fun z : A => z.2.2.1) := .comp .fst (.comp .snd .snd)
  have x : Primrec (fun z : A => z.2.2.2) := .comp .snd (.comp .snd .snd)
  have d := Primrec.fst.pair ((Primrec.const false).pair ((Primrec.fst.comp .snd).pair g))
  have h : Primrec (fun z : A => encode ((((z.1,false,z.2.1,z.2.2.1),z.2.2.2 ++ [0])) : Task)) :=
    Primrec.encode.comp (d.pair (Primrec.list_append.comp x (.const ([0] : Word))))
  exact h.pair (g.pair (x.pair (.comp .succ (.comp .list_length x))))

theorem extend_pr : Primrec (fun z : ℕ × Node × Chain × Word =>
    extend z.1 z.2.1 z.2.2.1 z.2.2.2) :=
  (show Primrec request from askRoom_pr 3).comp extended_pr

/-- A strategy chooses the extension to request on a clean resume.
It may issue a monitored question and use tag 11 for the reply.
Only the recursive controller publishes. -/
structure Strategy where
  start : ℕ × Node × Chain × Word → Instruction
  answer : Event → Instruction
  start_comp : Computable start
  answer_comp : Computable answer
  start_safe : ∀ z, (start z).1.1 ≠ 4
  answer_safe : ∀ v, (answer v).1.1 ≠ 4

def plain : Strategy where
  start z := extend z.1 z.2.1 z.2.2.1 z.2.2.2
  answer _ := note (0,[]) 0 0
  start_comp := extend_pr.to_comp
  answer_comp := .const _
  start_safe _ := Nat.zero_ne_add_one 3
  answer_safe _ := Nat.zero_ne_add_one 3

noncomputable def actOn (C : Routes) (l : Plan) (x : Word) (i : ℕ)
    (A : Strategy := plain) :=
  let o := l.2.2.1
  let f := l.2.2.2
  let z := (o,l.2.1.getD false)
  bif l.2.1.isSome then
    install C l.1 (child z) (Cover.edge z x :: f) (o.length,[]) (num (⊤ : Stage (child z))) i
  else A.start (l.1,o,f,x)

def restart (C : Routes) (c : Program) (s r i : ℕ) :=
  let a := (notice r).2.2.1
  bif a.isSome then install C s (nodeOf r) (rest r) (newSource r) (a.getD 0) i
  else beginScan c (s,true,nodeOf r,restrict (nodeOf r) (target r) :: rest r)

noncomputable def delivered (c : Program) (d : Task) (z : Config) :=
  bif d.1.2.1 then beginScan c d.1
  else commit 3 (encode d,none) d.1.2.2.2 d.2 z

def restartJob (C : Routes) (c : Program) (z : ℕ × ℕ × ℕ) := restart C c z.1 z.2.1 z.2.2

def exitCall (C : Routes) (c : Program) (b : Reply) (i : ℕ) :=
  let d := (unpack b.1 : Task).1
  bif b.2.isSome then restartJob C c (d.1,b.2.getD 0,i) else beginScan c d

def data (v : Event) := (unpack (TrialJump.dataOf v).1 : Job)

noncomputable def dispatch (C : Routes) (e : ℕ) (c : Program) (A : Strategy := plain) : Policy := fun t z =>
  let v := top z.2
  let k := (TrialJump.key v).1
  let i := z.1.1.length
  if k = 1 then Repair.step 2 (lookup C (plan (data v) (Diagram.readDecision e v))) t z
  else if k = 2 then actOn C (unpack (Repair.target v).1) (Diagram.word v) i A
  else if k = 3+4 then delivered c (unpack (reply z).1) z
  else if k = 3+6 then exitCall C c (reply z) i
  else if k = 11 then A.answer v
  else beginScan c initial

noncomputable def scheduler (C : Routes) (e : ℕ) (c : Program) (M : Engine) (T : TreeTest)
    (A : Strategy := plain) :=
  system M T 3 (Repair.serve 2 (TrialJump.serve 1 c (dispatch C e c A)))

theorem beginScan_pr (c : Program) : Primrec (beginScan c) :=
  (Diagram.scan_pr 1 c).comp .encode (.pair .fst (.comp .fst (.comp .snd .snd)))

theorem plan_pr : Primrec₂ plan := by
  let A := Job × Diagram.Decision
  have o : Primrec (fun z : A => z.1.2.2.1) := .comp .fst (.comp .snd (.comp .snd .fst))
  have f : Primrec (fun z : A => z.1.2.2.2) := .comp .snd (.comp .snd (.comp .snd .fst))
  have n := Primrec.list_length.comp o
  have a : Primrec (fun z : A => z.2.1) := .comp .fst .snd
  have b := Primrec.ite (Primrec.nat_lt.comp a n) (.const (some false))
    (Primrec.cond (.comp .fst (.comp .snd (Primrec.fst (α := Job) (β := Diagram.Decision))))
      (.const none) (Primrec.option_some.comp (.comp .snd .snd)))
  have g := Primrec.list_drop.comp (Primrec.nat_mul.comp (Primrec.nat_sub.comp n a) (.const 2)) f
  exact (Primrec.succ.comp (.comp .fst .fst)).pair
    (b.pair ((Primrec.list_take.comp a o).pair g))

theorem lookup_pr (C : Routes) : Primrec (lookup C) :=
  Primrec.encode.pair ((Primrec.fst.comp (.comp .snd .snd)).pair
    (C.route_pr.comp (.comp .snd (.comp .snd .snd))))

theorem install_pr (C : Routes) :
    Primrec (fun z : ℕ × Node × Chain × Query.Source × ℕ × ℕ =>
      install C z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2) := by
  let A := ℕ × Node × Chain × Query.Source × ℕ × ℕ
  have n : Primrec (fun z : A => z.2.1) := .comp .fst .snd
  have g : Primrec (fun z : A => z.2.2.1) := .comp .fst (.comp .snd .snd)
  have a : Primrec (fun z : A => z.2.2.2) := .comp .snd (.comp .snd .snd)
  have info := (Primrec.snd.comp (.comp .snd a)).pair ((C.route_pr.comp g).pair
    ((Primrec.fst.comp (.comp .fst a)).pair (.comp .fst (.comp .snd a))))
  have f := Primrec.list_cons.comp (n.pair ((Primrec.snd.comp (.comp .fst a)).pair
    ((Primrec.const (none : Option Bool)).pair (Primrec.option_some.comp info)))) g
  have job := Primrec.fst.pair ((Primrec.const true).pair (n.pair f))
  exact (allocate_pr 3).comp (Primrec.encode.comp (job.pair (.const ([] : Word)))) n

end LIS.Full.Splitting.Priority
