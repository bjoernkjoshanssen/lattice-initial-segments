module
public import LatticeInitialSegments.TreeTest

/-! The diagram node of a growing tree is fixed by its allocation.
Keep one entry per real identifier, in allocation order. The table can
be reconstructed even after the allocation event has been erased from
the revisable history. A proposed allocation displaced by a correction
does not add an entry. -/
@[expose] public section
namespace LIS.Full.Splitting
open Guess Machine Encodable
set_option synthInstance.maxSize 4096

abbrev Registry := List Node

/-- Allocation tags contain the pair (node, caller) as their data. -/
def declared (ins : Instruction) : Node :=
  let key := (unpack ins.2.2.1 : ℕ × ℕ)
  (unpack key.2 : Node × ℕ).1

theorem declared_pr : Primrec declared :=
  Primrec.fst.comp ((unpack_pr (A := Node × ℕ)).comp
    (.comp .snd ((unpack_pr (A := ℕ × ℕ)).comp (.comp .fst (.comp .snd .snd)))))

def record (d : Registry) (x y : Config) (ins : Instruction) :=
  if x.1.1.length < y.1.1.length then d ++ [declared ins] else d

theorem record_pr : Primrec (fun z : Registry × Config × Config × Instruction =>
    record z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  let T := Registry × Config × Config × Instruction
  have x : Primrec (fun z : T => z.2.1) := .comp .fst .snd
  have y : Primrec (fun z : T => z.2.2.1) := .comp .fst (.comp .snd .snd)
  have len : Primrec (fun z : Config => z.1.1.length) :=
    .comp .list_length (.comp .fst .fst)
  exact Primrec.ite (Primrec.nat_lt.comp (len.comp x) (len.comp y))
    (Primrec.list_concat.comp .fst (declared_pr.comp (.comp .snd (.comp .snd .snd)))) .fst

def registry (p : Policy) : ℕ → Registry
  | 0 => []
  | t+1 => record (registry p t) (run p t) (run p (t+1)) (p t (run p t))

def owner (p : Policy) (t i : ℕ) := (registry p t).getD i []

variable {p : Policy} {t u i : ℕ}

theorem registry_length (p : Policy) (t : ℕ) :
    (registry p t).length = (run p t).1.1.length := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have step := tick_step (reachable p t) t (p t (run p t))
    have inc : ∀ {a b : State Rows}, Step a b → a.fresh ≤ b.fresh := by
      intro a b h
      cases h <;> simp
    have lo : (run p t).1.1.length ≤ (run p (t+1)).1.1.length := inc step
    have hi : (run p (t+1)).1.1.length ≤ (run p t).1.1.length + 1 := step.fresh_bound
    rw [registry,record]
    split <;> simp only [List.length_append,List.length_singleton,ih] <;> omega

theorem registry_prefix (p : Policy) (le : t ≤ u) : registry p t <+: registry p u := by
  induction le with
  | refl => exact List.prefix_refl _
  | step _ ih =>
    rw [registry,record]
    split
    · exact ih.trans (List.prefix_append _ _)
    · exact ih

theorem owner_stable (hi : i < (run p t).1.1.length) (le : t ≤ u) :
    owner p u i = owner p t i :=
  (getD_prefix (registry_prefix p le) (by rwa [registry_length]) []).symm

theorem owner_new (inc : (run p t).1.1.length < (run p (t+1)).1.1.length) :
    owner p (t+1) (run p t).1.1.length = declared (p t (run p t)) := by
  rw [owner,registry,record,ite_eq_left inc,← registry_length]
  simp [List.getD_eq_getElem?_getD]

/-- The check looks at the actual top writer, its saved prefix and
the proposed suffix. Other instructions never need permission to run. -/
def Allowed (d : Registry) (r : Reg) (op : Op) :=
  let w := r.2.1.getD 0 (0,[])
  op.1 = 4 → Good (table (d.getD w.1 [])) (w.2 ++ op.2)

def Checked (p : Policy) :=
  ∀ t x, Allowed (registry p t) x.1 (p t x).1

/-- Agreement with a proposed instruction when its finite test passes.
Only the two dispatch clauses that can publish need this qualification. -/
def Offers (p : Policy) (t : ℕ) (x : Config) (ins : Instruction) :=
  Allowed (registry p t) x.1 ins.1 → p t x = ins

theorem Offers.eq {x : Config} {ins : Instruction} (h : Offers p t x ins)
    (idle : ins.1.1 ≠ 4) : p t x = ins := h fun e => (idle e).elim

end LIS.Full.Splitting
