module
public import LatticeInitialSegments.BoundedChecks
public import LatticeInitialSegments.SplittingLevel

/-! Uniformly find the blocks for one level by testing finite candidates.
The restriction is already stable, total and past the first positive stage. -/
@[expose] public section
namespace LIS
open Code.Presentation
abbrev Packet := ℕ × List Word
def Packet.read (p : Packet) (a : ℕ) := p.2.getD a []

variable {L M : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  [Lattice M] [BoundedOrder M] {d : ℕ} (P : Code.Presentation L d) (c : Schedule)
  (D : Space M) (φ : Map M L)

structure Plan extends RestrictionTask P c D φ where
  r : Cut
  hr : (P.alphabet c).Legal r.1
  k : L
  positive : 1 ≤ (c.after r.1.length r.2).stage 0
  total : (subtree T r hr).Total Ψ
  stable : Stable T Ψ r
  least : ∀ j, j ∈ K T Ψ r ↔ k ≤ j

namespace Plan
variable {P c D φ}
local notation "Job" => Plan P c D φ
variable (i : Plan P c D φ)

def desc := (i.ix,i.r,i.k)
noncomputable abbrev src := P.tailSpace c i.r
noncomputable abbrev tree := subtree i.T i.r i.hr
def stage (m : ℕ) := (c.after i.r.1.length i.r.2).stage m - 1
noncomputable def count (m : ℕ) := Code.size (P.seq (i.stage m))

theorem bound (m : ℕ) : i.stage m + 1 ≤ (c.after i.r.1.length i.r.2).stage m :=
  le_of_eq (Nat.sub_add_cancel (i.positive.trans ((c.after _ _).mono (Nat.zero_le m))))

def Valid (m N : ℕ) (p : Packet) :=
  0 < p.1 ∧
  (∀ a ∈ List.range (i.count m), (p.read a).length = p.1) ∧
  (∀ x ∈ i.src.level m, ∀ a ∈ List.range (i.count m),
    i.src.Legal (x ++ p.read a) ∧
    ∀ y ∈ List.range N, i.Ψ.eval (y,i.tree.node (x ++ p.read a)) ≠ none) ∧
  (∀ a ∈ List.range (i.count m), ∀ b ∈ List.range (i.count m), ∀ j : L,
    P.unionTable.project j (p.read a) = P.unionTable.project j (p.read b) ↔
    P.unionTable.rel j a b) ∧
  (∀ x ∈ i.src.level m, ∀ z ∈ i.src.level m, ∀ a ∈ List.range (i.count m),
    ∀ b ∈ List.range (i.count m), ¬ P.unionTable.rel i.k a b →
    i.tree.Conflict i.Ψ (x ++ p.read a) (z ++ p.read b))

theorem exists_valid (m N : ℕ) : ∃ p, i.Valid m N p := by
  obtain ⟨R,h,g⟩ := splittingLevel i.hr i.total i.stable i.least (i.bound m) N
  let p : Packet := (R.width,List.ofFn R.block)
  have eq (a : ℕ) (ha : a ∈ List.range (i.count m)) :
      p.read a = R.block ⟨a,List.mem_range.mp ha⟩ := by
    have h' : a < Code.size (P.seq (i.stage m)) := List.mem_range.mp ha
    simp [p,Packet.read,List.getD,h']
  refine ⟨p,R.positive,?_,?_,?_,?_⟩
  · intro a ha
    rw [eq a ha]
    exact R.len _
  · intro x hx a ha
    rw [eq a ha]
    exact ⟨R.legal x hx _,fun y hy => h y (List.mem_range.mp hy) x hx _⟩
  · intro a ha b hb j
    rw [eq a ha,eq b hb]
    exact R.exact_rel _ _ _
  · intro x hx z hz a ha b hb diff
    rw [eq a ha,eq b hb]
    exact g x hx z hz _ _ diff

variable [Primcodable L]
local notation "idx" => (@desc L M _ _ _ _ _ _ d P c D φ)

theorem stage_uniform : Uniform idx (fun i => i.stage) := by
  have r : Uniform idx (fun i (_ : ℕ) => i.r) :=
    ⟨_,(Computable.fst.comp (Computable.snd.comp Computable.fst)).partrec,fun _ _ => rfl⟩
  exact Uniform.apply₂ Primrec.nat_sub.to_comp
    (Uniform.apply₂ Primrec.nat_sub.to_comp (Uniform.apply₁ c.comp
    (Uniform.apply₂ Primrec.nat_add.to_comp (Uniform.apply₁ Computable.list_length r.left)
      Uniform.input)) r.right) (.constant 1)

theorem count_uniform : Uniform idx (fun i => i.count) :=
  Uniform.apply₁ (Code.size_pr.to_comp.comp P.seq_computable) stage_uniform

theorem level_uniform : Uniform idx (fun i => i.src.level) := by
  have r : Uniform idx (fun i (_ : ℕ) => i.r) :=
    ⟨_,(Computable.fst.comp (Computable.snd.comp Computable.fst)).partrec,fun _ _ => rfl⟩
  exact Uniform.apply₂ (f := fun a m => (P.tailSpace c a).level m) (tailLevels P c) r Uniform.input

theorem node_uniform : Uniform idx (fun i => i.tree.node) := by
  have node : Uniform idx (fun i => i.T.node) :=
    .fromIndex (.comp .fst .fst) (fun i => i.nodes)
  have r : Uniform idx (fun i (_ : Word) => i.r) :=
    ⟨_,(Computable.fst.comp (Computable.snd.comp Computable.fst)).partrec,fun _ _ => rfl⟩
  exact node.comp (Uniform.apply₂ Computable.list_append r.left Uniform.input)

theorem eval_uniform : Uniform idx (fun i => i.Ψ.eval) :=
  .fromIndex (.comp .snd .fst) (fun i => i.functional)

theorem label_uniform {A : Type} [Primcodable A] : Uniform idx (fun i (_ : A) => i.k) :=
  ⟨_,(Computable.snd.comp (Computable.snd.comp Computable.fst)).partrec,fun _ _ => rfl⟩

theorem agreement {A : Type} [Primcodable A] {j : Job → A → L} {a b : Job → A → ℕ}
    (hj : Uniform idx j) (ha : Uniform idx a) (hb : Uniform idx b) :
    Checks idx (fun i x => P.unionTable.rel (j i x) (a i x) (b i x)) := by
  have one : Computable (fun a : ℕ => [a]) := (Primrec.list_cons.comp Primrec.id (.const [])).to_comp
  have h := Checks.eq (Uniform.apply₁ (allProjects P) (hj.pair (Uniform.apply₁ one ha)))
    (Uniform.apply₁ (allProjects P) (hj.pair (Uniform.apply₁ one hb)))
  simpa [Table.project,Table.rep_eq] using h

theorem project {A : Type} [Primcodable A] {j : Job → A → L} {a : Job → A → Word}
    (hj : Uniform idx j) (ha : Uniform idx a) :
    Uniform idx (fun i x => P.unionTable.project (j i x) (a i x)) :=
  Uniform.apply₂ (f := P.unionTable.project) (allProjects P) hj ha

theorem legal {A : Type} [Primcodable A] {a : Job → A → Word} (h : Uniform idx a) :
    Checks idx (fun i x => i.src.Legal (a i x)) :=
  Checks.member h (level_uniform.comp (Uniform.apply₁ Computable.list_length h))

theorem conflict : Checks idx (fun i (z : Word × Word) => i.tree.Conflict i.Ψ z.1 z.2) := by
  let f := fun (i : Job) (z : Word × Word) y => i.Ψ.eval (y,i.tree.node z.1) ≠ none ∧
    i.Ψ.eval (y,i.tree.node z.2) ≠ none ∧
    i.Ψ.eval (y,i.tree.node z.1) ≠ i.Ψ.eval (y,i.tree.node z.2)
  have a : Uniform idx (fun i (z : (Word × Word) × ℕ) => i.Ψ.eval (z.2,i.tree.node z.1.1)) :=
    eval_uniform.comp (Uniform.input.right.pair (node_uniform.comp Uniform.input.left.left))
  have b : Uniform idx (fun i (z : (Word × Word) × ℕ) => i.Ψ.eval (z.2,i.tree.node z.1.2)) :=
    eval_uniform.comp (Uniform.input.right.pair (node_uniform.comp Uniform.input.left.right))
  have g := Checks.any (R := f) (Uniform.apply₁ Primrec.list_range.to_comp
    (Uniform.apply₁ Computable.list_length (node_uniform.comp Uniform.input.left)))
    ((Checks.eq a (.constant none)).neg.conj
    ((Checks.eq b (.constant none)).neg.conj (Checks.eq a b).neg))
  obtain ⟨u,hu,e⟩ := g
  refine ⟨u,hu,fun i z => (e i z).trans ?_⟩
  constructor
  · rintro ⟨y,_,hy⟩
    exact ⟨y,hy⟩
  · rintro ⟨y,hy⟩
    refine ⟨y,List.mem_range.mpr ?_,hy⟩
    cases q : i.Ψ.eval (y,i.tree.node z.1) with
    | none => exact (hy.1 q).elim
    | some _ => exact i.Ψ.bound q

theorem conflictPair {A : Type} [Primcodable A] {a b : Job → A → Word}
    (ha : Uniform idx a) (hb : Uniform idx b) :
    Checks idx (fun i x => i.tree.Conflict i.Ψ (a i x) (b i x)) := conflict.comp (ha.pair hb)

variable [Inhabited L]
theorem allLabels {A : Type} [Primcodable A] [Inhabited A] {R : Job → A → L → Prop}
    (h : Checks idx (fun i (z : A × L) => R i z.1 z.2)) :
    Checks idx (fun i a => ∀ j, R i a j) := by
  let _ := Fintype.ofFinite L
  simpa using Checks.each (R := R) (.constant (Finset.univ : Finset L).toList) h

local macro "row_check" : tactic => `(tactic|
  with_reducible repeat' first
    | exact Uniform.input
    | exact Uniform.constant _
    | exact label_uniform
    | apply Uniform.left
    | apply Uniform.right
    | apply Checks.conj
    | apply Checks.neg
    | apply Checks.imp
    | apply Checks.iff
    | apply Checks.eq
    | apply Checks.lt
    | apply Checks.each
    | apply allLabels
    | apply legal
    | apply agreement
    | apply conflictPair
    | apply Uniform.pair
    | apply project
    | apply Uniform.comp level_uniform
    | apply Uniform.comp count_uniform
    | apply Uniform.comp eval_uniform
    | apply Uniform.comp node_uniform
    | apply Uniform.apply₁ Primrec.list_range.to_comp
    | apply Uniform.apply₁ Computable.list_length
    | apply Uniform.apply₂ Computable.list_append
    | apply Uniform.apply₂ (Primrec.list_getD ([] : Word)).to_comp)

set_option maxHeartbeats 1200000 in
theorem valid_check : Checks idx (fun i (z : (ℕ × ℕ) × Packet) => i.Valid z.1.1 z.1.2 z.2) := by
  unfold Valid Packet.read
  row_check

end Plan
end LIS
