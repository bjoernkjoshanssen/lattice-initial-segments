module
public import LatticeInitialSegments.PublicationSafety

/-! Compile the finite publication test into a policy. A simultaneous
recursion carries the ordinary configuration and the registry. This
avoids any oracle for the past allocations, including erased ones.
The resulting policy still runs on the original machine. -/
@[expose] public section
namespace LIS.Full.Splitting.TreeTest
open Guess Machine Encodable
set_option synthInstance.maxSize 4096

variable (T : TreeTest) (j : ℕ) (p : Policy)

def accept (d : Registry) (r : Reg) (op : Op) :=
  let w := r.2.1.getD 0 (0,[])
  if op.1 = 4 then T.accepts (d.getD w.1 []) (w.2 ++ op.2) else true

theorem accept_iff (d : Registry) (r : Reg) (op : Op) :
    T.accept d r op = true ↔ Allowed d r op := by
  by_cases e : op.1 = 4 <;> simp only [accept,Allowed,e,T.spec,ite_true,ite_false,
    true_implies,false_implies]

theorem accept_comp :
    Computable (fun z : Registry × Reg × Op => T.accept z.1 z.2.1 z.2.2) := by
  let A := Registry × Reg × Op
  have op : Primrec (fun z : A => z.2.2) := .comp .snd .snd
  have pending : Primrec (fun z : A => z.2.1.2.1) :=
    .comp .fst (.comp .snd (.comp .fst .snd))
  have w := (Primrec.list_getD (0,[])).comp pending (.const 0)
  have o := (Primrec.list_getD ([] : Node)).comp .fst (.comp .fst w)
  have rows := Primrec.list_append.comp (Primrec.snd.comp w) (.comp .snd op)
  have test := Primrec.eq.comp (Primrec.fst.comp op) (.const 4)
  refine (Computable.cond test.decide.to_comp (T.comp.comp o.to_comp rows.to_comp)
    (.const true)).of_eq ?_
  intro z
  simp only [accept,Bool.cond_eq_ite,decide_eq_true_eq]

/-- The fallback tag is the room controller's wait for revision. -/
def screen (d : Registry) (x : Config) (ins : Instruction) : Instruction :=
  bif T.accept d x.1 ins.1 then ins else ((0,[]),none,encode (j+5,0),[],[])

theorem screen_comp :
    Computable (fun z : Registry × Config × Instruction => T.screen j z.1 z.2.1 z.2.2) :=
  Computable.cond (T.accept_comp.comp
    (Computable.fst.pair ((Computable.fst.comp (.comp .fst .snd)).pair (.comp .fst (.comp .snd .snd)))))
    (.comp .snd .snd) (.const _)

theorem screen_eq {d : Registry} {x : Config} {ins : Instruction}
    (ok : Allowed d x.1 ins.1) : T.screen j d x ins = ins := by
  rw [screen,(T.accept_iff _ _ _).mpr ok]
  rfl

theorem screen_ok (d : Registry) (x : Config) (ins : Instruction) :
    Allowed d x.1 (T.screen j d x ins).1 := by
  by_cases h : Allowed d x.1 ins.1
  · rwa [T.screen_eq j h]
  have no := Bool.eq_false_iff.mpr (mt (T.accept_iff _ _ _).mp h)
  rw [screen,no]
  exact fun e => (Nat.noConfusion e)

abbrev State := Config × Registry

def step (t : ℕ) (z : State) : State :=
  let ins := T.screen j z.2 z.1 (p t z.1)
  let y := tick t z.1 ins
  (y,record z.2 z.1 y ins)

def simulation : ℕ → State :=
  Nat.rec (start,[]) (fun t z => T.step j p t z)

def protect : Policy := fun t x => T.screen j (T.simulation j p t).2 x (p t x)

variable {p}

theorem step_comp (hp : Computable₂ p) : Computable₂ (T.step j p) := by
  let A := ℕ × State
  have x : Computable (fun z : A => z.2.1) := .comp .fst .snd
  have d : Computable (fun z : A => z.2.2) := .comp .snd .snd
  have ins := (T.screen_comp j).comp (d.pair (x.pair (hp.comp .fst x)))
  have y := tick_pr.to_comp.comp (Computable.fst.pair (x.pair ins))
  refine (y.pair (record_pr.to_comp.comp (d.pair (x.pair (y.pair ins))))).of_eq ?_
  intro z
  rfl

theorem simulation_comp (hp : Computable₂ p) : Computable (T.simulation j p) := by
  have h : Computable₂ (fun (_ : ℕ) (z : ℕ × State) => T.step j p z.1 z.2) :=
    (T.step_comp j hp).comp (.comp .fst .snd) (.comp .snd .snd)
  exact Computable.nat_rec Computable.id (Computable.const (start,[])) h

theorem protect_comp (hp : Computable₂ p) : Computable₂ (T.protect j p) := by
  have h := (T.screen_comp j).comp ((Computable.snd.comp ((T.simulation_comp j hp).comp .fst)).pair
    (Computable.snd.pair (show Computable (fun z : ℕ × Config => p z.1 z.2) from hp)))
  refine h.of_eq ?_
  intro z
  rfl

theorem simulation_eq (p : Policy) (t : ℕ) :
    T.simulation j p t = (run (T.protect j p) t,registry (T.protect j p) t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change T.step j p t (T.simulation j p t) = _
    rw [ih,registry]
    have a : (T.simulation j p t).2 = registry (T.protect j p) t := congrArg Prod.snd ih
    have e : T.screen j (registry (T.protect j p) t) (run (T.protect j p) t)
        (p t (run (T.protect j p) t)) = T.protect j p t (run (T.protect j p) t) := by
      rw [← a]
      rfl
    simp only [step,e]
    rfl

theorem checked (p : Policy) : Checked (T.protect j p) := by
  intro t x
  have d : registry (T.protect j p) t = (T.simulation j p t).2 :=
    (congrArg Prod.snd (T.simulation_eq j p t)).symm
  rw [d]
  exact T.screen_ok j _ x (p t x)

theorem offers (p : Policy) (t : ℕ) (x : Config) :
    Offers (T.protect j p) t x (p t x) := by
  intro ok
  change T.screen j (T.simulation j p t).2 x (p t x) = _
  rw [T.simulation_eq]
  exact T.screen_eq j ok

theorem pass {t : ℕ} {x : Config} {ins : Instruction}
    (e : p t x = ins) (other : ins.1.1 ≠ 4) : T.protect j p t x = ins := by
  rw [← e] at other ⊢
  exact (T.offers j p t x).eq other

end LIS.Full.Splitting.TreeTest
