module
public import LatticeInitialSegments.MachineMonitor

/-! Finite registers for the writer stack. Installation allocates the
next array index. Entry retains the real base, and return writes the
saved base followed by the new levels, with no freshness test. -/
@[expose] public section
namespace LIS.Full.Machine
set_option synthInstance.maxSize 2048

abbrev Reg := Memory × Pile
abbrev Op := ℕ × List Rows

def logs (m : Memory) : Log Rows := fun i => m.getD i []

def state (r : Reg) (h : List (Control Rows)) : State Rows :=
  ⟨r.1.length,logs r.1,control r.2,h⟩

def install (r : Reg) : Reg :=
  if r.2.1 = [] then (r.1 ++ [[]],[],r.1.length :: r.2.2) else r

def retire (r : Reg) : Reg :=
  if r.2.1 = [] then (r.1,[],r.2.2.tail) else r

def enter (r : Reg) : Reg :=
  let i := r.2.2.getD 0 0
  if r.2.2 = [] then r else (r.1,(i,logs r.1 i) :: r.2.1,r.2.2.tail)

def publish (r : Reg) (more : List Rows) : Reg :=
  let w := r.2.1.getD 0 (0,[])
  if r.2.1 = [] then r else
    (r.1.set w.1 (w.2 ++ more),r.2.1.tail,w.1 :: r.2.2)

/-- Opcodes 1 through 4 allocate, retire, call and return respectively.
Other codes and operations on empty stacks stutter. -/
def act (r : Reg) (op : Op) : Reg :=
  if op.1 = 1 then install r else if op.1 = 2 then retire r else
  if op.1 = 3 then enter r else if op.1 = 4 then publish r op.2 else r

theorem logs_install (m : Memory) : logs (m ++ [[]]) = logs m := by
  funext i
  by_cases b : i < m.length
  · exact (getD_prefix (List.prefix_append _ _) b _).symm
  · have le := le_of_not_gt b
    simp only [logs,List.getD_eq_getElem?_getD,List.getElem?_append_right le,
      List.getElem?_eq_none le,Option.getD_none]
    cases i - m.length <;> rfl

theorem logs_publish {m : Memory} {i : ℕ} (b : i < m.length) (l more : List Rows) :
    logs (m.set i (l ++ more)) = Writer.publish ⟨i,l⟩ (logs m) more := by
  funext j
  by_cases e : i = j
  · subst j
    simp [logs,Writer.publish,List.getD_eq_getElem?_getD,List.getElem?_set_self b]
  · simp only [logs,Writer.publish,List.getD_eq_getElem?_getD,List.getElem?_set_ne e,
      ite_eq_right (Ne.symm e)]

variable {r : Reg} {h : List (Control Rows)}

theorem install_step (r : Reg) (h : List (Control Rows)) :
    Step (state r h) (state (install r) h) := by
  rcases r with ⟨m,_|⟨w,l⟩,a⟩
  · simp only [install,↓reduceIte,state,List.length_append,List.length_singleton,logs_install]
    exact .install
  · exact .idle

theorem retire_step (r : Reg) (h : List (Control Rows)) :
    Step (state r h) (state (retire r) h) := by
  rcases r with ⟨m,_|ps,_|a⟩
  · exact .idle
  · exact .retire
  · exact .idle
  · exact .idle

theorem enter_step (r : Reg) (h : List (Control Rows)) :
    Step (state r h) (state (enter r) h) := by
  rcases r with ⟨m,p,_|a⟩
  · exact .idle
  · exact .enter

theorem publish_step (run : (state r h).Reachable) (more : List Rows) :
    Step (state r h) (state (publish r more) h) := by
  rcases r with ⟨m,_|⟨⟨i,l⟩,p⟩,a⟩
  · exact .idle
  · have b : i < m.length :=
      run.safe.current.issued i (Control.key_mem (r := ⟨i,l⟩) List.mem_cons_self)
    simp only [publish,List.getD_cons_zero,reduceCtorEq,↓reduceIte,List.tail_cons,
      state,List.length_set,logs_publish b]
    exact .publish more

theorem act_step (run : (state r h).Reachable) (op : Op) :
    Step (state r h) (state (act r op) h) := by
  unfold act
  split
  · exact install_step _ _
  split
  · exact retire_step _ _
  split
  · exact enter_step _ _
  split
  · exact publish_step run _
  exact .idle

end LIS.Full.Machine
