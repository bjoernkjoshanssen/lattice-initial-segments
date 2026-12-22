module
public import LatticeInitialSegments.SwitchCompiler

/-! On injury, locate the current root in the saved tree before switching
to the false successor. The search uses only ordinary computation. -/
@[expose] public section
namespace LIS.Guess.Repair

structure Task where
  A : Condition
  E : Condition
  refines : A.Refines E
  a : Programs
  p : Programs
  old : Presents a A
  present : Presents p E

def ix (i : Task) := ((i.A.o,i.a),(i.E.o,i.p))

def Result (i : Task) (p : Programs) :=
  ∃ F, Presents p F ∧ F.o = i.A.o ++ [false] ∧ i.A.Refines F ∧ i.E.root <+: F.root

theorem repair (X : RealSeq) : Action X ix Result := by
  have w : Uniform ix (fun i => i.A.src.width) :=
    .fromIndex (.comp .fst (.comp .snd .fst)) (fun i => i.old.1)
  have lev : Uniform ix (fun i => i.A.src.level) := w.levels
  have old : Uniform ix (fun i => i.A.tree.node) :=
    .fromIndex (.comp .fst (.comp .snd (.comp .snd .fst))) (fun i => i.old.2.1)
  have now : Uniform ix (fun i => i.E.tree.node) :=
    .fromIndex (.comp .fst (.comp .snd (.comp .snd .snd))) (fun i => i.present.2.1)
  let R := fun (i : Task) (_ : ℕ) (x : Word) => i.A.src.Legal x ∧ i.A.tree.node x = i.E.root
  have x : Uniform ix (fun _ => @Prod.snd ℕ Word) := .fixed .snd
  have test : Checks ix (fun i (z : ℕ × Word) => R i z.1 z.2) :=
    (Checks.member x (lev.comp (Uniform.apply₁ Computable.list_length x))).conj
      (Checks.eq (old.comp x) (now.comp (Uniform.constant [])))
  obtain ⟨u,hu,e⟩ := Checks.search (R := R) test (fun i _ => i.refines.preimage.exists)
  obtain ⟨r,hr,spec⟩ := restrict_programs
  obtain ⟨f,hf,t⟩ := Push.compile
  have book : Uniform ix (fun i (_ : ℕ) => (i.A.o,i.a)) := .param .fst
  have cut := Uniform.apply₁ hr.to_comp (book.right.pair (hu.comp (Uniform.constant 0)))
  have unif := (Uniform.apply₁ hf.to_comp
    ((book.left.pair cut).pair (Uniform.constant false)))
  apply Action.ordinary (f := fun i => f ((i.A.o,r (i.a,u i 0)),false)) unif
  intro i
  obtain ⟨l,d⟩ := e i 0
  have h := (i.A.restrict _ l 0).switch_refines false
  refine ⟨_,t _ _ (spec _ _ i.old _ l) false,rfl,(i.A.restrict_refines _ l 0).trans h,?_⟩
  simpa only [Condition.restrict_root,d] using h.roots

end LIS.Guess.Repair
