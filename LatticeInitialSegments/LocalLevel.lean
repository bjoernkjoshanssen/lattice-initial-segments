module
public import LatticeInitialSegments.LocalPair

/-! Separate a whole cone by successive extensions of a tentative last
level. A block can read an old coordinate even when every new source
letter agrees. Its effect on all other branches preserves every projection. -/
@[expose] public section
namespace LIS.Full
variable {L : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  {d : ℕ} (P : Code.Presentation L d)

/-- All words on the level have tentative images, including those which
are outside the cone that requested splitting. -/
structure Trial (H : ℕ) where
  node : Word → Word
  width : ℕ
  slack : H+2 ≤ width
  legal : ∀ ⦃x⦄, x ∈ (product P).level H → (product P).Legal (node x)
  len : ∀ ⦃x⦄, x ∈ (product P).level H → (node x).length = width
  transfer : ∀ k ⦃x y⦄, x ∈ (product P).level H → y ∈ (product P).level H →
    (P.unionTable.project k (node x) = P.unionTable.project k (node y) ↔
      P.unionTable.project k x = P.unionTable.project k y)

variable {P} {H j : ℕ} {o p : Word} {k : L}

namespace Trial

def Extends (A B : Trial P H) :=
  ∀ ⦃x⦄, x ∈ (product P).level H → A.node x <+: B.node x

theorem refl (A : Trial P H) : A.Extends A := fun _ _ => List.prefix_refl _

theorem Extends.trans {A B C : Trial P H} (a : A.Extends B) (b : B.Extends C) :
    A.Extends C := fun _ h => (a h).trans (b h)

def Above (A : Trial P H) (p o : Word) :=
  ∀ ⦃x⦄, x ∈ (product P).level H → p <+: x → o <+: A.node x

theorem Above.extend {A B : Trial P H} (a : A.Above p o) (g : A.Extends B) :
    B.Above p o := fun _ h e => (a h e).trans (g h)

/-- Only the value on legal inputs is used. -/
noncomputable def letter (P : Code.Presentation L d) (j : ℕ) (x : Word) : P.Letter j :=
  if h : x.getD j 0 < Code.size (P.seq j) then ⟨_,h⟩
  else ⟨0,lt_of_lt_of_le (by decide : 0 < 2) (P.two_letters _)⟩

theorem letter_eq {x : Word} (hx : x ∈ (product P).level H) (hj : j < H) :
    (letter P j x).val = x.getD j 0 := by
  have b : x.getD j 0 < Code.size (P.seq j) := (product P).legal hx j hj
  simp only [letter,dite_eq_left b]

theorem coordinate {x y : Word} (hx : x ∈ (product P).level H)
    (hy : y ∈ (product P).level H)
    (ne : P.unionTable.project k x ≠ P.unionTable.project k y) :
    ∃ j < H, ¬ P.unionTable.rel k (letter P j x).val (letter P j y).val := by
  by_contra! h
  apply ne
  have lx := (product P).length_of_mem hx
  refine (P.unionTable.project_eq _ _ _).mpr
    ⟨lx.trans ((product P).length_of_mem hy).symm,?_⟩
  intro i hi
  rw [lx] at hi
  simpa only [letter_eq hx hi,letter_eq hy hi] using h i hi

/-- Append a block depending on the j-th source coordinate. There is no
lower bound on j in terms of the height reached before this request. -/
theorem append (A : Trial P H) (hj : j < H) {f : P.Letter j → Word}
    (hf : P.Prolongs (product P) j A.width f) :
    ∃ B : Trial P H, A.Extends B ∧ ∀ x, B.node x = A.node x ++ f (letter P j x) := by
  refine ⟨⟨fun x => A.node x ++ f (letter P j x),
    A.width + (f (letter P j [])).length,le_trans A.slack (Nat.le_add_right _ _),?_,?_,?_⟩,
    fun _ _ => List.prefix_append _ _,fun _ => rfl⟩
  · intro x hx
    exact hf.2.1 _ (A.legal hx) (A.len hx) _
  · intro x hx
    rw [List.length_append,A.len hx,hf.1 _ (letter P j [])]
  · intro l x y hx hy
    rw [P.unionTable.project_append_iff l ((A.len hx).trans (A.len hy).symm),
      A.transfer l hx hy]
    refine ⟨And.left,fun e => ⟨e,hf.2.2 l _ _ ?_⟩⟩
    rw [letter_eq hx hj,letter_eq hy hj]
    exact ((P.unionTable.project_eq _ _ _).mp e).2 _ (by rwa [(product P).length_of_mem hx])

def Need (P : Code.Presentation L d) (H : ℕ) (p : Word) (k : L) (pair : Word × Word) :=
  pair.1 ∈ (product P).level H ∧ pair.2 ∈ (product P).level H ∧
    p <+: pair.1 ∧ p <+: pair.2 ∧
    P.unionTable.project k pair.1 ≠ P.unionTable.project k pair.2

def Split (E : Evidence) (pair : Word × Word) (A : Trial P H) :=
  E.Clash (A.node pair.1) (A.node pair.2)

theorem one (A : Trial P H) (a : A.Above p o) (k : L) (pair : Word × Word) :
    Protocol P o k (fun E B => A.Extends B ∧ (Need P H p k pair → Split E pair B))
      7 (fun _ => True) := by
  classical
  by_cases yes : Need P H p k pair
  · obtain ⟨hx,hy,px,py,ne⟩ := yes
    obtain ⟨i,hi,diff⟩ := coordinate hx hy ne
    have room : i+2 ≤ (A.node pair.1).length := by
      rw [A.len hx]
      exact le_trans (Nat.add_le_add_right hi.le 2) A.slack
    have step := pair_protocol (A.legal hx) (A.legal hy) (a hx px) (a hy py)
      ((A.len hy).trans (A.len hx).symm) room _ _ diff
    apply Protocol.bind (m := 0) step
    intro f
    by_cases good : P.Prolongs (product P) i (A.node pair.1).length f
    · rw [A.len hx] at good
      obtain ⟨B,ext,e⟩ := A.append hi good
      apply Protocol.done B
      intro E h
      refine ⟨ext,fun _ => ?_⟩
      unfold Split
      rw [e,e]
      exact h.2.2
    · exact .done A fun _ h => (good h.2.1).elim
  · exact .done A fun _ _ => ⟨A.refl,fun e => (yes e).elim⟩

def Finished (A : Trial P H) (p : Word) (k : L) (pairs : List (Word × Word))
    (E : Evidence) (B : Trial P H) :=
  A.Extends B ∧ ∀ pair ∈ pairs, Need P H p k pair → Split E pair B

theorem finish (A : Trial P H) (a : A.Above p o) (k : L) (pairs : List (Word × Word)) :
    Protocol P o k (A.Finished p k pairs) (7 * pairs.length) (fun _ => True) := by
  induction pairs generalizing A with
  | nil => exact .done A fun _ _ => ⟨A.refl,by simp⟩
  | cons pair pairs ih =>
    rw [List.length_cons,Nat.mul_succ]
    apply Protocol.bind (A.one a k pair)
    intro B
    by_cases ext : A.Extends B
    · have after := ih B (a.extend ext)
      rw [← Nat.zero_add (7 * pairs.length)]
      apply Protocol.bind (after.weaken (fun _ e => e.1))
      intro C
      apply Protocol.done C
      rintro E ⟨⟨_,_,hit⟩,bc,tail⟩
      refine ⟨ext.trans bc,?_⟩
      intro v hv valid
      rcases List.mem_cons.mp hv with rfl | old
      · exact (hit valid).extend (bc valid.1) (bc valid.2.1)
      · exact tail _ old valid
    · exact .done A fun _ h => (ext h.2.1).elim

def Separated (p : Word) (k : L) (E : Evidence) (B : Trial P H) :=
  ∀ ⦃x y⦄, x ∈ (product P).level H → y ∈ (product P).level H →
    p <+: x → p <+: y → P.unionTable.project k x ≠ P.unionTable.project k y →
    E.Clash (B.node x) (B.node y)

/-- Every successful answer supplies a single level working for the whole
cone. Negative answers are still confined to extensions of o. -/
theorem level_protocol (A : Trial P H) (a : A.Above p o) (k : L) :
    Protocol P o k (fun E B => A.Extends B ∧ Separated p k E B)
      (7 * ((product P).level H).length ^ 2) (fun _ => True) := by
  let xs := (product P).level H
  have all := A.finish a k (xs.product xs)
  have size : (xs.product xs).length = xs.length ^ 2 := by
    rw [pow_two]
    exact List.length_product xs xs
  rw [size] at all
  rw [← Nat.zero_add (7 * _)]
  apply Protocol.bind all
  intro B
  refine .done B fun E h => ⟨h.2.1,?_⟩
  intro x y hx hy px py ne
  exact h.2.2 (x,y) (List.mem_product.mpr ⟨hx,hy⟩) ⟨hx,hy,px,py,ne⟩

end Trial
end LIS.Full
