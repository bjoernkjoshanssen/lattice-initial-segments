module
public import LatticeInitialSegments.RowSearch

/-! Recursive heights and blocks of Lemma 3.15. -/
@[expose] public section
namespace LIS

variable {L M : Type} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]

theorem Space.parent (S : Space L) {n : ℕ} {w : Word} (hw : w ∈ S.level (n+1)) :
    ∃ x ∈ S.level n, ∃ a < S.width n, w = x ++ [a] := by
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hw
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  exact ⟨x,hx,a,List.mem_range.mp ha,rfl⟩

theorem Space.ancestor (S : Space L) {m n : ℕ} {w : Word} (hw : w ∈ S.level n) (le : m ≤ n) :
    ∃ x ∈ S.level m, x <+: w := by
  induction n,le using Nat.le_induction generalizing w with
  | base => exact ⟨w,hw,List.prefix_refl _⟩
  | succ n _ ih =>
    obtain ⟨v,hv,a,_,rfl⟩ := S.parent hw
    obtain ⟨x,hx,e⟩ := ih hv
    exact ⟨x,hx,e.trans (List.prefix_append _ _)⟩

namespace Plan
variable [Finite L] [Nontrivial L] {d : ℕ} {P : Code.Presentation L d} {c : Schedule}
  {D : Space M} {φ : Map M L} [Primcodable L] [Inhabited L]
local notation "idx" => (@desc L M _ _ _ _ _ _ d P c D φ)

theorem search : ∃ f : Plan P c D φ → ℕ × ℕ → Packet, Uniform idx f ∧ ∀ (i : Plan P c D φ) (z : ℕ × ℕ), i.Valid z.1 z.2 (f i z) :=
  Checks.search (R := fun (i : Plan P c D φ) (z : ℕ × ℕ) p => i.Valid z.1 z.2 p) valid_check
    (fun i _ => i.exists_valid _ _)

variable (i : Plan P c D φ)
noncomputable def pick := (search (P := P) (c := c) (D := D) (φ := φ)).choose i

theorem pick_uniform : Uniform idx (fun i => i.pick) :=
  (search (P := P) (c := c) (D := D) (φ := φ)).choose_spec.1

noncomputable def height : ℕ → ℕ :=
  Nat.rec 0 fun n m => m + (i.pick (m,n+1)).1

noncomputable def row (n : ℕ) := i.pick (i.height n,n+1)

theorem valid (n : ℕ) : i.Valid (i.height n) (n+1) (i.row n) :=
  (search (P := P) (c := c) (D := D) (φ := φ)).choose_spec.2 i _

theorem height_succ (n : ℕ) : i.height (n+1) = i.height n + (i.row n).1 := rfl

theorem strict : StrictMono i.height :=
  strictMono_nat_of_lt_succ (fun n => by rw [height_succ]; exact Nat.lt_add_of_pos_right (i.valid n).1)

theorem height_uniform : Uniform idx (fun i => i.height) := by
  have h := Uniform.iterate (ix := idx) (f := fun _ (_ : ℕ) => 0)
    (step := fun i _ n m => m + (i.pick (m,n+1)).1) (.constant 0)
    (Uniform.apply₂ Primrec.nat_add.to_comp Uniform.input.right.right
      (pick_uniform.comp (Uniform.input.right.right.pair
        (Uniform.apply₁ Computable.succ Uniform.input.right.left))).left)
  exact h.comp (Uniform.input.pair Uniform.input)

theorem row_uniform : Uniform idx (fun i => i.row) :=
  pick_uniform.comp (height_uniform.pair (Uniform.apply₁ Computable.succ Uniform.input))

theorem schedule_uniform : Uniform idx (fun i n => i.stage (i.height n)) :=
  stage_uniform.comp height_uniform

noncomputable def schedule : Schedule where
  stage n := i.stage (i.height n)
  comp := schedule_uniform.compute i
  mono := fun _ _ le => Nat.sub_le_sub_right
    ((c.after i.r.1.length i.r.2).mono (i.strict.monotone le)) _
  cofinal := by
    intro k
    obtain ⟨j,hj⟩ := (c.after i.r.1.length i.r.2).cofinal (k+1)
    exact ⟨j,Nat.le_sub_of_add_le (hj.trans ((c.after _ _).mono (i.strict.id_le j)))⟩

noncomputable abbrev domain := P.alphabet i.schedule

noncomputable def partialNode (w : Word) : ℕ → Word :=
  Nat.rec [] fun n v => v ++ (i.row n).read (w.getD n 0)

noncomputable def node (w : Word) := i.partialNode w w.length

theorem node_program : Uniform idx (fun i => i.node) := by
  have h := Uniform.iterate (ix := idx) (f := fun _ (_ : Word) => ([] : Word))
    (step := fun i w n v => v ++ (i.row n).read (w.getD n 0)) (.constant [])
    (Uniform.apply₂ Computable.list_append Uniform.input.right.right
      (Uniform.apply₂ (Primrec.list_getD ([] : Word)).to_comp
        (row_uniform.comp Uniform.input.right.left).right
        (Uniform.apply₂ (Primrec.list_getD 0).to_comp Uniform.input.left Uniform.input.right.left)))
  exact h.comp (Uniform.input.pair (Uniform.apply₁ Computable.list_length Uniform.input))

theorem partial_eq {x y : Word} (e : x <+: y) {n : ℕ} (h : n ≤ x.length) :
    i.partialNode x n = i.partialNode y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change i.partialNode x n ++ (i.row n).read (x.getD n 0) =
      i.partialNode y n ++ (i.row n).read (y.getD n 0)
    rw [ih (by omega),prefix_get e h]

theorem node_snoc (x : Word) (a : ℕ) :
    i.node (x ++ [a]) = i.node x ++ (i.row x.length).read a := by
  unfold node
  rw [List.length_append,List.length_singleton]
  change i.partialNode (x ++ [a]) x.length ++
    (i.row x.length).read ((x ++ [a]).getD x.length 0) = _
  rw [← i.partial_eq (List.prefix_append x [a]) (le_refl _)]
  simp [List.getD]

theorem node_prefix {x y : Word} (h : x <+: y) : i.node x <+: i.node y := by
  obtain ⟨w,rfl⟩ := h
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    rw [← List.append_assoc,node_snoc]
    exact ih.trans (List.prefix_append _ _)

theorem level {n : ℕ} {w : Word} (h : w ∈ i.domain.level n) :
    i.node w ∈ i.src.level (i.height n) ∧ (i.node w).length = i.height n := by
  induction n generalizing w with
  | zero =>
    have : w = [] := List.length_eq_zero_iff.mp (i.domain.length_of_mem h)
    subst w
    exact ⟨List.mem_cons_self,rfl⟩
  | succ n ih =>
    obtain ⟨x,hx,a,ha,rfl⟩ := i.domain.parent h
    obtain ⟨g,l⟩ := ih hx
    have v := i.valid n
    have mem : a ∈ List.range (i.count (i.height n)) := List.mem_range.mpr ha
    rw [node_snoc,i.domain.length_of_mem hx]
    have len := v.2.1 a mem
    have eq : (i.node x ++ (i.row n).read a).length = i.height (n+1) := by
      rw [List.length_append,l,len,height_succ]
    refine ⟨?_,eq⟩
    rw [← eq]
    exact (v.2.2.1 _ g a mem).1

end Plan
end LIS
