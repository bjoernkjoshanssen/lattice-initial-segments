module
public import LatticeInitialSegments.RequirementAction

/-! Compile the switch itself from the parent guess, its ordinary
programs and the bit chosen by the scheduler. -/
@[expose] public section
namespace LIS.Guess.Push
open Code

noncomputable def vector (z : Node × Bool) :=
  switch (table z.1) (table (child z)) (arrow z)

theorem vector_comp : Computable₂ vector := by
  have seq : Computable (fun z : Node × ℕ => (table z.1).seq z.2) :=
    (run_partrec.comp (recursiveDiagram.1.comp Computable.fst)
      Computable.snd).of_eq_tot (fun z => (table z.1).seq_mem z.2)
  apply (seek_partrec.comp ((recursiveDiagram.1.comp (Computable.fst.comp .fst)).pair
    ((seq.comp ((child_pr.to_comp.comp .fst).pair .snd)).pair
      (recursiveDiagram.2.comp .fst)))).of_eq_tot
  intro z
  exact (seek_total (table z.1.1) (table (child z.1)) (arrow z.1) (a := edgeCode z.1)
    (by intro k; simp [edgeCode,mapCode]) ((table (child z.1)).valid z.2)).choose_spec.1

structure Task where
  E : Condition
  p : Programs
  valid : Presents p E
  b : Bool

def ix (i : Task) := ((i.E.o,i.p),i.b)
def edgeOf (i : Task) := (i.E.o,i.b)
noncomputable def start (i : Task) := i.E.c.wait (size (vector (edgeOf i) 0))
noncomputable def next (i : Task) := i.E.switch i.b

theorem edgeU {A : Type} [Primcodable A] : Uniform ix (fun i (_ : A) => edgeOf i) :=
  .param ((Computable.fst.comp .fst).pair .snd)

theorem stageU : Uniform ix (fun i => i.E.c.stage) :=
  .fromIndex (.comp .snd (.comp .snd (.comp .snd .fst))) (fun i => i.valid.2.2)

theorem waitU : Uniform ix (fun i => i.E.c.wait) := by
  have v : Uniform ix (fun i (z : ℕ × ℕ) => decide (z.1 ≤ i.E.c.stage z.2)) :=
    Uniform.apply₂ Primrec.nat_le.decide.to_comp Uniform.input.left
      (stageU.comp Uniform.input.right)
  obtain ⟨u,hu,e⟩ := v
  let t := fun z : (Execute.Book × Bool) × ℕ => fun n => u (z.1,z.2,n)
  have ht : Partrec₂ t := hu.comp ((Computable.fst.comp .fst).pair
    ((Computable.snd.comp .fst).pair .snd))
  refine ⟨_,Partrec.rfind ht,fun i k => Part.eq_some_iff.mpr (Nat.mem_rfind.mpr ⟨?_,?_⟩)⟩
  · simp [t,e,Schedule.ready]
  · intro n l
    have b : ¬ k ≤ i.E.c.stage n := Nat.find_min (i.E.c.cofinal k) l
    simp [t,e,b]

theorem startU {A : Type} [Primcodable A] : Uniform ix (fun i (_ : A) => start i) :=
  waitU.comp (Uniform.apply₁ size_pr.to_comp
    (Uniform.apply₂ vector_comp edgeU (Uniform.constant 0)))

theorem nextU : Uniform ix (fun i => (next i).c.stage) := by
  have z : Uniform ix (fun _ => @id (ℕ × ℕ × ℕ)) := .input
  have m := Uniform.apply₁ Computable.succ z.right.right
  have a := Uniform.apply₁ size_pr.to_comp (Uniform.apply₂ vector_comp edgeU m)
  have b := stageU.comp (Uniform.apply₂ Primrec.nat_add.to_comp startU
    (Uniform.apply₁ Computable.succ z.right.left))
  let step := fun (i : Task) (_ n v : ℕ) =>
    if size (vector (edgeOf i) (v+1)) ≤ i.E.c.stage (start i + (n+1)) then v+1 else v
  have choose : Computable (fun z : (ℕ × ℕ) × ℕ =>
      if z.1.1 ≤ z.1.2 then z.2+1 else z.2) :=
    (Primrec.ite (Primrec.nat_le.comp (.comp .fst .fst) (.comp .snd .fst))
      (.comp .succ .snd) .snd).to_comp
  have h := Uniform.iterate (f := fun _ (_ : ℕ) => 0) (step := step)
    (Uniform.constant _) (Uniform.apply₁ choose ((a.pair b).pair z.right.right))
  exact h.comp (Uniform.input.pair Uniform.input)

theorem widthU : Uniform ix (fun i => (next i).src.width) := by
  have h := Uniform.apply₁ Split.width_comp
    ((Uniform.apply₁ child_pr.to_comp edgeU).pair nextU)
  exact h

noncomputable def letter (i : Task) (k a : ℕ) :=
  get (Code.bits (vector (edgeOf i) ((next i).c.stage k))) a

theorem letterU : Uniform ix (fun i (z : ℕ × ℕ) => letter i z.1 z.2) :=
  Uniform.apply₂ get_pr.to_comp (Uniform.apply₁ bits_pr.to_comp
    (Uniform.apply₂ vector_comp edgeU (nextU.comp Uniform.input.left))) Uniform.input.right

theorem mapIdxU {I : Type} {P : Type} [Primcodable P] {ix : I → P}
    {letter : I → ℕ → ℕ → ℕ} (letterU : Uniform ix (fun i (z : ℕ × ℕ) => letter i z.1 z.2)) : Uniform ix (fun i => List.mapIdx (letter i)) := by
  let step := fun (i : I) (xs : Word) (n : ℕ) (l : Word) =>
    l ++ [letter i n (xs.getD n 0)]
  have z : Uniform ix (fun _ => @id (Word × ℕ × Word)) := .input
  have h := Uniform.iterate (step := step) (f := fun _ (_ : Word) => [])
    (Uniform.constant _) (Uniform.apply₂ Computable.list_concat z.right.right
      (letterU.comp (z.right.left.pair
        (Uniform.apply₂ (Primrec.list_getD 0).to_comp z.left z.right.left))))
  obtain ⟨g,hg,e⟩ := h.comp (Uniform.input.pair (.fixed Computable.list_length))
  refine ⟨g,hg,fun i xs => ?_⟩
  rw [e]
  suffices ∀ n ≤ xs.length, Nat.rec ([] : Word) (step i xs) n =
      (xs.take n).mapIdx (letter i) by simpa using congrArg Part.some (this xs.length le_rfl)
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    have b : n < xs.length := hn
    rw [List.take_succ_eq_append_getElem b,List.mapIdx_append]
    simp only [ih (by omega)]
    simp [step,List.getD,b,min_eq_left b.le]

theorem nodeU : Uniform ix (fun i => (next i).tree.node) := by
  have old : Uniform ix (fun i => i.E.tree.node) :=
    .fromIndex (.comp .fst (.comp .snd (.comp .snd .fst))) (fun i => i.valid.2.1)
  have pad : Computable (fun n => initial (fun _ => 0) n) :=
    (map_computable (Computable.const 0)).comp Primrec.list_range.to_comp
  exact old.comp (Uniform.apply₂ Computable.list_append (Uniform.apply₁ pad startU) (mapIdxU (letter := letter) letterU))

theorem compile : ∃ f : Execute.Book × Bool → Programs, Primrec f ∧
    ∀ E p, Presents p E → ∀ b, Presents (f ((E.o,p),b)) (E.switch b) := by
  obtain ⟨_,w,h⟩ := widthU.compile
  obtain ⟨_,n,g⟩ := nodeU.compile
  obtain ⟨_,s,e⟩ := nextU.compile
  exact ⟨_,w.pair (n.pair s),fun E p a b =>
    ⟨h ⟨E,p,a,b⟩,g ⟨E,p,a,b⟩,e ⟨E,p,a,b⟩⟩⟩

end LIS.Guess.Push
