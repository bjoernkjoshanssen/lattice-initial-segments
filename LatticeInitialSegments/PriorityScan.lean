module
public import LatticeInitialSegments.PriorityDispatch

/-! Return to a covered input at the current physical stem. In particular,
a repaired negative edge never starts at the old choice of stem. -/
@[expose] public section
namespace LIS.Full.Splitting.Priority
open Guess Machine Cover Encodable
set_option synthInstance.maxSize 4096

variable {B : Strategy} {C : Routes} {R : Test} {p : Policy} {hp : Computable₂ p} {M : Engine}
  {c : Program} {e t u s : ℕ} {w v : Entries} {x : Word} {b q : Bool}

theorem Valid.size (h : Valid C hp w) : (chain C w).length = w.length * 2 := by
  induction h with
  | empty => rfl
  | @push w old b a d _ _ _ parent _ _ ih =>
    rw [chain_snoc,Slot.chain]
    cases d.live <;> simp [occurrence,parent,ih,Nat.add_mul]

theorem Valid.trim (h : Valid C hp w) (i : ℕ) :
    (chain C w).drop (((bits w).length - i) * 2) = chain C (w.take i) := by
  obtain ⟨valid,⟨l,eq⟩,_⟩ := h.suffix (List.take_prefix i w)
  have len : l.length = ((bits w).length - i) * 2 := by
    have size := congrArg List.length eq
    rw [List.length_append,valid.size,h.size,List.length_take] at size
    simp only [bits,List.length_map]
    omega
  rw [← len,← eq,List.drop_left]

noncomputable def job (C : Routes) (s : ℕ) (q : Bool) (w : Entries) : Job :=
  (s,q,bits w,chain C w)

structure Round (C : Routes) (c : Program) (hp : Computable₂ p) (s : ℕ) where
  time : ℕ
  entries : Entries
  phase : Bool
  input : Word
  valid : Valid C hp entries
  pos : Position hp time (chain C entries) (bits entries) input
  next : p time (run p time) = beginScan c (job C s phase entries)
  freshInput : phase = true → input = []

def Advances (R : Test) (d : Round C c hp s) (f : Round C c hp (s+1)) :=
  d.time < f.time ∧ Ranked.Step R rank s d.entries d.phase f.entries f.phase ∧
    (f.phase = false → (out p d.time).length < (out p f.time).length)

def chooseBit (q : Bool) (n : ℕ) (a : Diagram.Decision) :=
  if a.1 < n then some false else bif q then none else some a.2

theorem Valid.plan (h : Valid C hp w) (s : ℕ) (q : Bool) (a : Diagram.Decision) :
    Priority.plan (job C s q w) a =
      (s+1,chooseBit q w.length a,bits (w.take a.1),chain C (w.take a.1)) := by
  simp only [Priority.plan,job,h.trim]
  simp only [chooseBit,bits,List.length_map,List.map_take]

def Action (C : Routes) (hp : Computable₂ p) (s t : ℕ) (w : Entries) (b : Option Bool)
    (x : Word) (B : Strategy := plain) :=
  Position hp t (chain C w) (bits w) x ∧
    p t (run p t) = actOn C (s+1,b,bits w,chain C w) x (fresh p t) B

private theorem scanned (D : Drives C e c M p B) (scans : Diagram.Scans R e c)
    (d : Round C c hp s) :
    ∃ (a : Diagram.Decision) (k : ℕ), d.time < k ∧
      (Machine.watch (publication hp)).Sound (history p k) ∧ out p k = out p d.time ∧
      (run p k).1.2 = (run p d.time).1.2 ∧ Guess.Control.Good R (s,bits d.entries) a ∧
      p k (run p k) = Repair.step 2 (lookup C (plan (job C s d.phase d.entries) a)) k (run p k) := by
  let w := d.entries
  let j := job C s d.phase w
  obtain ⟨k,n,ret,ok⟩ := scans 1 p hp D.retries (j.1,j.2.2.1) (encode j) d.time d.pos.clean
    (by rw [d.pos.pile]) d.next
  let a := Diagram.readDecision e (top (history p k))
  exact ⟨a,k,ret.later,ret.sound,ret.stem,ret.pile,ok,D.scan k (run p k) (run p d.time) j n ret.event⟩

theorem Drives.prepare (D : Drives C e c M p B) (scans : Diagram.Scans R e c)
    (d : Round C c hp s) :
    ∃ (a : Diagram.Decision), ∃ u x, d.time < u ∧ out p u = out p d.time ∧
      Guess.Control.Good R (s,bits d.entries) a ∧
      Action C hp s u (d.entries.take a.1) (chooseBit d.phase d.entries.length a) x B := by
  obtain ⟨a,k,lt,sound,stem,pile,ok,first⟩ := scanned D scans d
  let w := d.entries
  let v := w.take a.1
  let b := chooseBit d.phase w.length a
  let l : Plan := (s+1,b,bits v,chain C v)
  have go : p k (run p k) = Repair.step 2 (lookup C l) k (run p k) := by
    rw [d.valid.plan] at first
    exact first
  obtain ⟨_,⟨f,eq⟩,_⟩ := d.valid.suffix (List.take_prefix a.1 w)
  have move : Repair.Moving hp 2 (lookup C l) (out p d.time) (active f) k := by
    refine ⟨sound,stem,?_,go⟩
    rw [pile,d.pos.pile]
    change ([],active (chain C w)) = ([],active f ++ Repair.active (C.route (chain C v)))
    rw [active_route,← eq]
    simp [Cover.active,v]
  obtain ⟨y,ready,same⟩ := d.valid.focus (List.take_prefix a.1 w) d.pos.ready
  obtain ⟨φ,laws⟩ := ready.laws C
  have aligned := d.pos.aligned.trans same.symm
  have seen := ready.maps C
  rw [← aligned] at seen
  obtain ⟨u,later,done⟩ := move.finish D.continues (φ := φ) laws ready.legal seen
  have gt := lt.trans_le ((Nat.le_add_right _ _).trans later.le)
  refine ⟨a,u,y,gt,done.stem,ok,⟨done.clean,?_,ready.later gt.le,?_⟩,
    D.repair u (run p u) l _ y done.event⟩
  · have pile : (run p u).1.2 = ([],Repair.active (C.route (chain C v))) := done.pile
    rwa [active_route] at pile
  · exact done.stem.trans (aligned.trans (ready.stable gt.le).symm)

end LIS.Full.Splitting.Priority
