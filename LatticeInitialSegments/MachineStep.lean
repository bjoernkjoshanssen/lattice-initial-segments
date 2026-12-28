module
public import LatticeInitialSegments.WriterMachine

/-! One real stage. The policy proposes an instruction or a question.
A refutation takes priority over both. The suspended stacks are read
directly from the negative answers still in the chronological history. -/
@[expose] public section
namespace LIS.Full.Machine

abbrev Config := Reg × List Event
abbrev Instruction := Op × Option Question × Note

def project (x : Config) := state x.1 (Monitor.stack saved x.2)

def top (l : List Event) : Event := l.reverse.getD 0 default

theorem top_snoc (l : List Event) (e : Event) : top (l ++ [e]) = e := by
  simp [top]

def stem (e : Event) := e.1.2.2.2

/-- The last field of an instruction is just the suffix to commit. Both
answers to a question have the same physical stem at that instruction. -/
def entry (x : Config) (i : Instruction) : Entry :=
  ((i.2.1,x.1.2),i.2.2.1,i.2.2.2.1,stem (top x.2) ++ i.2.2.2.2)

def start : Config := (([],[],[]),[])

def freeze (r : Reg) : Reg := (r.1,[],r.2.2)

/-- An immediate positive answer is already permanent relative to the
earlier instructions. A negative answer freezes *all* pending writers. -/
def execute (r : Reg) (op : Op) (e : Event) :=
  bif pending e then freeze r else bif e.1.1.1.isSome then r else act r op

/-- A clean scan increases the length by one. Otherwise the last retained
event is the corrected checkpoint, including its original writer stack. -/
def finish (x : Config) (op : Op) (l : List Event) : Config :=
  (if x.2.length < l.length then execute x.1 op (top l)
    else (x.1.1,(top l).1.1.2),l)

def cycle (v : Reader) (t : ℕ) (x : Config) (i : Instruction) : Config :=
  finish x i.1 (scan v t (issue v t (entry x i)) x.2)

def tick (t : ℕ) (x : Config) (i : Instruction) : Config :=
  cycle (view x.1.1 t) t x i

theorem clean_step {x : Config} (run : (project x).Reachable)
    {e : Event} (prior : e.1.1.2 = x.1.2) (op : Op) :
    Step (project x) (project (finish x op (x.2 ++ [e]))) := by
  have lt : x.2.length < (x.2 ++ [e]).length := by simp
  have eq : finish x op (x.2 ++ [e]) = (execute x.1 op e,x.2 ++ [e]) := by
    simp only [finish,lt,↓reduceIte,top_snoc]
  rw [eq]
  cases h : pending e with
  | false =>
    have a : Monitor.stack saved (x.2 ++ [e]) = Monitor.stack saved x.2 := by
      simp [Monitor.stack,saved,h]
    simp only [project,execute,h,Bool.cond_false,a]
    cases e.1.1.1.isSome
    · exact act_step run op
    · exact .idle
  | true =>
    have a : saved e = some (control x.1.2) := by simp [saved,h,prior]
    simp only [project,execute,h,Bool.cond_true,Monitor.stack_suspend a]
    exact .suspend

/-- Restoring one checkpoint discards every newer one, including nested
corrections, and leaves the current allocation counter and rows alone. -/
theorem restore_step (x : Config) (op : Op) {v : Reader} {t : ℕ} {p post : List Event}
    {e : Event} (eq : x.2 = p ++ e :: post) (hit : bad v t e = true) :
    Step (project x) (project (finish x op (p ++ [issue v t e.1]))) := by
  obtain ⟨old,new⟩ := saved_bad hit
  have short : ¬ x.2.length < (p ++ [issue v t e.1]).length := by simp [eq]
  have before : Monitor.stack saved x.2 =
      Monitor.stack saved post ++ control e.1.1.2 :: Monitor.stack saved p := by
    rw [eq]
    simp [Monitor.stack,old]
  have after : Monitor.stack saved (p ++ [issue v t e.1]) = Monitor.stack saved p := by
    simp [Monitor.stack,new]
  simp only [finish,short,↓reduceIte,top_snoc,project,before,after]
  exact .restore (Monitor.stack saved post)

theorem cycle_step {x : Config} (run : (project x).Reachable)
    (v : Reader) (t : ℕ) (i : Instruction) :
    Step (project x) (project (cycle v t x i)) := by
  unfold cycle
  rcases scan_cases v t (issue v t (entry x i)) x.2 with
    ⟨_,eq⟩ | ⟨p,e,post,old,_,hit,eq⟩
  · rw [eq]
    exact clean_step run rfl _
  · rw [eq]
    exact restore_step _ _ old hit

/-- The same finite publication state is used in the priority scan
and the proposed instruction. -/
theorem tick_step {x : Config} (run : (project x).Reachable) (t : ℕ) (i : Instruction) :
    Step (project x) (project (tick t x i)) :=
  cycle_step run _ _ _

end LIS.Full.Machine
