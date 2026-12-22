module
public import LatticeInitialSegments.RelativePost

/-! A total function is recursive in an oracle exactly when its graph
is c.e. in that oracle. Dovetail the output and the simulation stage. -/
@[expose] public section
namespace LIS.Post

def graph (f : RealSeq) (n : ℕ) := f n.unpair.1 = n.unpair.2

variable {X f : RealSeq}

theorem graph_ce (h : Rec X f) : CE X (graph f) := by
  let cmp := fun n : ℕ => if n.unpair.1 = n.unpair.2 then 0 else 1
  have c : Primrec cmp :=
    Primrec.ite (Primrec.eq.comp Code.size_pr Code.bits_pr) (.const _) (.const _)
  have t := Oracle.comp (Oracle.liftComp c.to_comp)
    (Oracle.pair (Oracle.comp h (Oracle.liftComp Code.size_pr.to_comp))
      (Oracle.liftComp Code.bits_pr.to_comp))
  apply exists_ce (Oracle.comp t (Oracle.liftComp Code.size_pr.to_comp))
  intro i
  simp [Code.size,Code.bits,cmp,graph]

theorem of_graph_ce (h : CE X (graph f)) : Rec X f := by
  obtain ⟨e,d⟩ := h.index
  let arg := fun n : ℕ => Nat.pair e (Nat.pair n.unpair.1 n.unpair.2.unpair.1)
  have c : Primrec arg := Primrec₂.natPair.comp (.const e)
    (Primrec₂.natPair.comp Code.size_pr (Code.size_pr.comp Code.bits_pr))
  let g := fun n : ℕ => hit (arg n) (initial X n.unpair.2.unpair.2)
  have hg : Rec X g := recPrefix c.to_comp (Code.bits_pr.comp Code.bits_pr).to_comp hit_pr.to_comp X
  let search := fun i => Nat.rfind fun n =>
    (fun m => decide (m = 0)) <$> oracle g (Nat.pair i n)
  have hs : Nat.RecursiveIn {oracle X} search := hg.rfind
  refine ((Oracle.liftComp Code.size_pr.to_comp).comp hs).of_eq ?_
  intro i
  have ok (a : ℕ) : f i = a ↔ Halt X (Nat.pair e (Nat.pair i a)) := by
    simpa [graph] using d (Nat.pair i a)
  obtain ⟨k,t⟩ := (ok _).mp rfl
  have dom : (search i).Dom := by
    apply Nat.rfind_dom.mpr
    exact ⟨Nat.pair (f i) k,by simp [oracle,g,arg,t],fun _ => trivial⟩
  obtain ⟨n,hn⟩ := Part.dom_iff_mem.mp dom
  have eq : f i = n.unpair.1 := by
    apply (ok _).mpr
    exact ⟨n.unpair.2,by simpa [oracle,g,arg] using Nat.rfind_spec hn⟩
  rw [Part.eq_some_iff.mpr hn]
  exact (Part.bind_some n (oracle Code.size)).trans (congrArg Part.some eq.symm)

theorem graph_iff : CE X (graph f) ↔ Rec X f := ⟨of_graph_ce,graph_ce⟩

end LIS.Post
