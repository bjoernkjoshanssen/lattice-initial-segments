module
public import LatticeInitialSegments.MachineProgram

/-! Close the feedback loop. A single computable policy and the finite
transition determine both the permanent log and the revisable history.
In particular the monitor can be refuted by rows that the instruction
following the provisional exit helped produce. -/
@[expose] public section
namespace LIS.Full.Machine
set_option synthInstance.maxSize 2048

abbrev Policy := ℕ → Config → Instruction

def run (next : Policy) : ℕ → Config :=
  Nat.rec start fun t x => tick t x (next t x)

variable {next : Policy}

private theorem iterate_comp {A B : Type} [Primcodable A] [Primcodable B] (a : A)
    {policy : ℕ → A → B} (c : Computable₂ policy)
    {step : ℕ → A → B → A} (p : Primrec (fun z : ℕ × A × B => step z.1 z.2.1 z.2.2)) :
    Computable (fun n : ℕ => Nat.rec (motive := fun _ => A) a
      (fun t x => step t x (policy t x)) n) := by
  have stage := p.to_comp.comp (Computable.fst.pair (Computable.snd.pair (show
    Computable (fun z : ℕ × A => policy z.1 z.2) from c)))
  have h : Computable₂ (fun (_ : ℕ) (z : ℕ × A) => step z.1 z.2 (policy z.1 z.2)) :=
    stage.comp Computable.snd
  exact Computable.nat_rec Computable.id (Computable.const a) h

theorem run_comp (c : Computable₂ next) : Computable (run next) :=
  iterate_comp start c (step := tick) tick_pr

theorem reachable (next : Policy) (t : ℕ) : (project (run next t)).Reachable := by
  induction t with
  | zero => exact Relation.ReflTransGen.refl
  | succ t ih => exact ih.tail (tick_step ih t (next t (run next t)))

def publication (c : Computable₂ next) : Publication where
  state t := project (run next t)
  start := rfl
  step t := tick_step (reachable next t) t (next t (run next t))
  effective := by
    have m := Computable.fst.comp (Computable.fst.comp (run_comp c))
    have result := logs_pr.to_comp.comp (m.comp Computable.fst) Computable.snd
    exact result

theorem parent_rows (c : Computable₂ next) (t : ℕ) (r : Route) :
    ((publication c).parent r).rows t = view (run next t).1.1 t r := by
  obtain ⟨base,fs⟩ := r
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change composeRows (((publication c).parent (base,fs)).rows t)
      (((publication c).frame f).rows t) = _
    rw [ih]
    rcases f with ⟨i,_|p⟩ <;> rfl

def history (next : Policy) (t : ℕ) := (run next t).2

theorem advance {p : Policy} (t : ℕ) (i : Instruction)
    (ins : p t (run p t) = i)
    (clear : ∀ e ∈ history p t, bad (view (run p t).1.1 t) t e = false) :
    let a := issue (view (run p t).1.1 t) t (entry (run p t) i)
    (run p (t+1)).1 = execute (run p t).1 i.1 a ∧
    history p (t+1) = history p t ++ [a] := by
  intro a
  have h : scan (view (run p t).1.1 t) t a (history p t) = history p t ++ [a] := by
    rcases scan_cases (view (run p t).1.1 t) t a (history p t) with
      ⟨_,eq⟩ | ⟨l,e,r,eq,_,hit,_⟩
    · exact eq
    · rw [clear e (by rw [eq]; simp)] at hit
      contradiction
  have step : run p (t+1) = finish (run p t) i.1 (history p t ++ [a]) := by
    change tick t (run p t) (p t (run p t)) = _
    rw [ins,← h]
    rfl
  unfold history
  rw [step]
  simp [finish,history,top_snoc]

theorem synced (c : Computable₂ next) (t : ℕ) :
    ((publication c).state t).saved = Monitor.stack saved (history next t) := rfl

/-- This is the history of the same machine whose rows answer the
questions. Correctness is independent of how the policy picks instructions. -/
theorem monitored (c : Computable₂ next) : (watch (publication c)).Run (history next) := by
  refine ⟨rfl,?_⟩
  intro t
  let x := run next t
  let v := view x.1.1 t
  have same : (fun r => ((publication c).parent r).rows t) = v :=
    funext (parent_rows c t)
  let i := next t x
  refine ⟨issue v t (entry x i),?_⟩
  change scan v t _ x.2 = _
  apply scan_eq
  · intro e
    change bad _ _ e = _
    rw [same]
  · intro e
    change issue _ _ e.1 = _
    rw [same]

/-- An archived writer's original row list is still the live list under
its identifier. This includes nested suspensions and intervening returns. -/
theorem frozen (c : Computable₂ next) {t : ℕ} {e : Event}
    (kept : e ∈ history next t) (wait : pending e = true)
    {w : Writer Rows} (mem : w ∈ (control e.1.1.2).pending) :
    w.key ∉ ((publication c).state t).now.keys ∧ (publication c).rows w.key t = w.base := by
  apply ((publication c).reachable t).safe.frozen _ mem
  rw [synced,Monitor.stack,List.mem_reverse]
  exact List.mem_filterMap.mpr ⟨e,kept,by simp [saved,wait]⟩

end LIS.Full.Machine
