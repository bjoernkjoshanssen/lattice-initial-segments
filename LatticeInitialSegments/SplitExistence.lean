module
public import LatticeInitialSegments.SplitLaws

/-! Use the fixed-lattice theorem only to show that a certificate exists. -/
@[expose] public section
namespace LIS.Guess.Split
open Encodable Code.Presentation RestrictionTask

theorem outcome_exists (i : Task) :
    ∃ (s : Schedule) (Q : Tree (alphabet i.E.o s) i.E.src (Map.ident (Stage i.E.o)))
      (a : Answer), Outcome i s Q a := by
  let _ := labelCoding (Stage i.E.o)
  let _ : Inhabited (Stage i.E.o) := ⟨⊥⟩
  let t : RestrictionTask (table i.E.o) i.E.c base (Stage.transition List.nil_prefix) :=
    ⟨i.E.tree,i.Ψ,(i.ix.2.1,(index_exists i.Ψ.comp).choose),i.nodes,
      (index_exists i.Ψ.comp).choose_spec⟩
  obtain ⟨a,h⟩ := ready_exists t
  let r := a.1.2.1
  cases flag : a.1.1 with
  | false =>
    obtain ⟨hr,d⟩ := h.1.2 flag
    refine ⟨_,(table i.E.o).restriction i.E.c r.1 hr r.2,(false,a.1.2.2,[]),?_,by simp⟩
    intro _ x hx
    exact Classical.byContradiction fun v => d x ⟨hx,v⟩
  | true =>
    obtain ⟨pos,hr,st,mem⟩ := h.2 flag
    let p : Plan (table i.E.o) i.E.c base (Stage.transition List.nil_prefix) :=
      ⟨t,r,hr,a.2,pos,hereditary_total (h.1.1.mp flag) hr,st,
        fun j => (mem j).symm.trans (mem_upper j a.2)⟩
    let Q := ((table i.E.o).restriction i.E.c r.1 hr r.2).comp p.splittingTree
    refine ⟨p.schedule,Q,(true,0,a.2.rep),by simp,fun _ => ?_⟩
    change (i.E.tree.comp Q).Splitting i.Ψ (label i.E.o a.2.rep)
    rw [label_rep]
    exact p.lemma315

theorem pack (s : Schedule) {q : Word → Word} (hq : Computable q) :
    ∃ u : TotalProgram, stage u = s.stage ∧ node u = q := by
  let f := fun n => Nat.pair (s.stage n) (encode (q (unpack n)))
  have c : Computable f := Primrec₂.natPair.to_comp.comp s.comp
    (Computable.encode.comp (hq.comp unpack_pr.to_comp))
  obtain ⟨p,h⟩ := index_exists c
  refine ⟨⟨p,f,h⟩,funext fun n => ?_,funext fun x => ?_⟩
  · simp [stage,f]
  · simp [node,f]

theorem exists_ready (i : Task) : ∃ u a, Ready (i,u,a) := by
  obtain ⟨s,Q,a,h⟩ := outcome_exists i
  obtain ⟨u,g,e⟩ := pack s Q.computable
  refine ⟨u,a,(ready_iff _).mpr ?_⟩
  have eq : src (i,u,a) = alphabet i.E.o s := by
    unfold src alphabet Code.Presentation.alphabet
    simp only [g]
  simp only [eq,g,e]
  exact ⟨s.mono,s.cofinal,laws_of_tree i s Q a h⟩

theorem ready_sound (i : Job) (h : Ready i) :
    ∃ F : Condition, F.o = i.1.E.o ∧ i.1.E.Refines F ∧ F.Captures i.1.Ψ ∧
      F.c.stage = stage i.2.1 ∧ F.src.width = (src i).width ∧
      F.tree.node = i.1.E.tree.node ∘ node i.2.1 := by
  obtain ⟨m,c,l⟩ := (ready_iff i).mp h
  let s : Schedule := ⟨_,stage_comp _,m,c⟩
  obtain ⟨Q,e,out⟩ := tree_of_laws i.1 s _ (node_comp _) _ l
  let F : Condition := ⟨i.1.E.o,s,i.1.E.tree.comp Q⟩
  have r : i.1.E.Refines F := ⟨List.prefix_refl _,Q.relabel _
    (fun a => (Condition.move_self (List.prefix_refl _) a).symm),fun _ => rfl⟩
  exact ⟨F,rfl,r,captures i.1 s Q _ out,rfl,rfl,congrArg (i.1.E.tree.node ∘ ·) e⟩

end LIS.Guess.Split
