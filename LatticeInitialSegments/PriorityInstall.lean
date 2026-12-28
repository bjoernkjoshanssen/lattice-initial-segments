module
public import LatticeInitialSegments.PriorityScan

/-! Starting the next splitting attempt after a push or a genuine
diagram correction. The caller data computed before allocation are
the job that the dispatcher actually receives four stages later. -/
@[expose] public section
namespace LIS.Full.Splitting.Priority
open Guess Machine Cover Encodable
set_option synthInstance.maxSize 4096

variable {B : Strategy} {C : Routes} {R : Test} {p : Policy} {hp : Computable₂ p} {M : Engine}
  {c : Program} {e t u s : ℕ} {w v : Entries} {x : Word} {b q : Bool}

def Prepared (c : Program) (hp : Computable₂ p) (s t : ℕ)
    (o : Node) (f : Chain) :=
  Position hp t f o [] ∧ p t (run p t) = beginScan c (s,true,o,f)

theorem Drives.install {o : Node} {f : Chain} {src : Query.Source} {k : Stage o}
    (D : Drives C e c M p B) (pos : Position hp t f o src.2)
    (promise : Respects (table o) [] k (observations hp (C.route f) src))
    (go : p t (run p t) = Priority.install C s o f src (num k) (fresh p t)) :
    Prepared c hp s (t+4) o (occurrence C f (fresh p t) src k) := by
  let a : Task := ((s,true,o,occurrence C f (fresh p t) src k),[])
  change p t (run p t) = allocate 3 (encode a) o at go
  obtain ⟨ready,_,key⟩ := pos.launch promise D.handle D.mount go D.checked
  exact ⟨ready,D.ok _ _ a key⟩

noncomputable def newSlot (C : Routes) (w : Entries) (b : Bool) (x : Word) (i : ℕ) : Slot :=
  ⟨child (bits w,b),Cover.edge (bits w,b) x :: chain C w,w.length,[],⊤,some i⟩

theorem Drives.add (D : Drives C e c M p B) (valid : Valid C hp w)
    (a : Action C hp s t w (some b) x B) :
    ∃ f : Round C c hp (s+1), f.time = t+4 ∧ f.phase = true ∧
      ∃ r, f.entries = w ++ [(b,r)] := by
  obtain ⟨pos,go⟩ := a
  let d := newSlot C w b x (fresh p t)
  have ok : Valid C hp (w ++ [(b,d)]) :=
    .push valid b x d pos.ready.legal rfl rfl rfl ((Switch.space _).zero_mem 0) (by
      intro eq; cases eq)
  have good : bits (w ++ [(b,d)]) = child (bits w,b) := by simp [bits,child]
  have put := pos.switch b
  have h : Prepared c hp (s+1) (t+4) (child (bits w,b)) (d.chain C) := by
    apply D.install put (put.ready.top C w.length)
    have length : w.length = (bits w).length := by simp [bits]
    rw [length]
    exact go
  have ready : Prepared c hp (s+1) (t+4) (bits (w ++ [(b,d)])) (chain C (w ++ [(b,d)])) := by
    rwa [good,chain_snoc]
  exact ⟨⟨t+4,_,true,[],ok,ready.1,ready.2,fun _ => rfl⟩,rfl,rfl,d,rfl⟩

end LIS.Full.Splitting.Priority
