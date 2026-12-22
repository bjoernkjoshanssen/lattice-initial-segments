module
public import LatticeInitialSegments.Prolongation

/-! The finite step of Lemma 3.15. We handle pairs of distinct stems
directly, since the alternating argument only needs equal lengths. -/
@[expose] public section
namespace LIS
variable {L M : Type} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]
  {S : Space L} {D : Space M} {φ : Map M L}

def Tree.Conflict (U : Tree S D φ) (Ψ : Functional) (x z : Word) :=
  ∃ y, Ψ.eval (y,U.node x) ≠ none ∧ Ψ.eval (y,U.node z) ≠ none ∧
    Ψ.eval (y,U.node x) ≠ Ψ.eval (y,U.node z)

theorem Tree.conflict_mono {U : Tree S D φ} {Ψ : Functional} {x z a b : Word}
    (conf : U.Conflict Ψ x z) (hx : S.Legal x) (hz : S.Legal z)
    (ha : S.Legal a) (hb : S.Legal b) (e : x <+: a) (g : z <+: b) :
    U.Conflict Ψ a b := by
  obtain ⟨y,l,r,ne⟩ := conf
  obtain ⟨u,rfl⟩ := e
  obtain ⟨v,rfl⟩ := g
  refine ⟨y,?_⟩
  rw [U.persists Ψ hx ha l,U.persists Ψ hz hb r]
  exact ⟨l,r,ne⟩

namespace Code.Presentation
variable [Finite L] [Nontrivial L] {d : ℕ} {P : Presentation L d} {c : Schedule}
  {T : Tree (P.alphabet c) D φ} {Ψ : Functional} {r : Cut} {n m : ℕ}

structure Row (P : Presentation L d) (S : Space L) (n m : ℕ) where
  width : ℕ
  block : P.Letter n → Word
  len : ∀ a, (block a).length = width
  positive : 0 < width
  legal : ∀ x ∈ S.level m, ∀ a, S.Legal (x ++ block a)
  exact_rel : ∀ j (a b : P.Letter n), P.unionTable.project j (block a) =
    P.unionTable.project j (block b) ↔ P.unionTable.rel j a.val b.val

namespace Row
variable (R : P.Row S n m)

def Extends (Q : P.Row S n m) := ∀ a, R.block a <+: Q.block a

theorem length (x : Word) (hx : x ∈ S.level m) (a : P.Letter n) :
    (x ++ R.block a).length = m + R.width := by simp [S.length_of_mem hx,R.len]

theorem prefix_of {Q : P.Row S n m} (h : R.Extends Q) (x : Word) (a : P.Letter n) :
    x ++ R.block a <+: x ++ Q.block a := (List.prefix_append_right_inj x).mpr (h a)

theorem append {f : P.Letter n → Word} (h : P.Prolongs S n (m + R.width) f) :
    ∃ Q : P.Row S n m, ∀ a, Q.block a = R.block a ++ f a := by
  let a₀ : P.Letter n := ⟨0,lt_of_lt_of_le (by decide : 0 < 2) (P.two_letters _)⟩
  refine ⟨⟨R.width + (f a₀).length,fun a => R.block a ++ f a,?_,?_,?_,?_⟩,fun _ => rfl⟩
  · intro a
    rw [List.length_append,R.len,h.1 a a₀]
  · exact lt_of_lt_of_le R.positive (Nat.le_add_right _ _)
  · intro x hx a
    rw [← List.append_assoc]
    exact h.2.1 _ (R.legal x hx a) (R.length x hx a) a
  · intro j a b
    constructor
    · intro e
      apply (R.exact_rel j a b).mp
      have g := congrArg (List.take R.width) e
      simp only [Table.project,List.map_append] at g ⊢
      have part (w : P.Letter n) :
          ((R.block w).map (P.unionTable.rep j) ++ (f w).map (P.unionTable.rep j)).take
            R.width = (R.block w).map (P.unionTable.rep j) := by
        conv => lhs; arg 1; rw [← R.len w,← List.length_map (f := P.unionTable.rep j)]
        exact List.take_left
      rwa [part,part] at g
    · intro e
      have g := (R.exact_rel j a b).mpr e
      have u := h.2.2 j a b e
      simp only [Table.project,List.map_append] at g u ⊢
      rw [g,u]

/-- A finite list of requirements can be met by successive extensions. -/
theorem finish {A : Type} (req : A → P.Row S n m → Prop)
    (mono : ∀ a (B C : P.Row S n m), B.Extends C → req a B → req a C)
    (dense : ∀ a (B : P.Row S n m), ∃ C, B.Extends C ∧ req a C)
    (xs : List A) : ∃ Q, R.Extends Q ∧ ∀ a ∈ xs, req a Q := by
  induction xs with
  | nil => exact ⟨R,fun _ => ⟨[],by simp⟩,by simp⟩
  | cons a xs ih =>
    obtain ⟨B,hB,g⟩ := ih
    obtain ⟨C,hC,f⟩ := dense a B
    refine ⟨C,fun p => (hB p).trans (hC p),fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl|hb
    · exact f
    · exact mono b B C hC (g b hb)

end Row

theorem firstRow (bound : n + 1 ≤ (c.after r.1.length r.2).stage m) :
    Nonempty (P.Row (P.tailSpace c r) n m) := by
  refine ⟨⟨1,fun a => [a.val],fun _ => rfl,by decide,?_,?_⟩⟩
  · intro x hx a
    let S := P.tailSpace c r
    apply S.append_legal (S.legal_of_mem hx)
    rw [Space.legal_iff]
    intro i hi
    have : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    subst i
    rw [S.length_of_mem hx]
    exact lt_of_lt_of_le a.isLt (P.grows (Nat.le_of_succ_le bound))
  · intro j a b
    simp [Table.project,Table.rep_eq]

def Row.Converged (R : P.Row S n m) (U : Tree S D φ) (Ψ : Functional) (y : ℕ) :=
  ∀ x ∈ S.level m, ∀ a, Ψ.eval (y,U.node (x ++ R.block a)) ≠ none

theorem Row.converge {U : Tree S D φ} (ht : U.Total Ψ) (R : P.Row S n m) (N : ℕ) :
    ∃ Q, R.Extends Q ∧ ∀ y < N, Q.Converged U Ψ y := by
  have mono (y : ℕ) (B C : P.Row S n m) (h : B.Extends C)
      (g : B.Converged U Ψ y) : C.Converged U Ψ y := by
    intro x hx a
    obtain ⟨v,e⟩ := B.prefix_of h x a
    have l := C.legal x hx a
    rw [← e] at l ⊢
    rw [U.persists Ψ (B.legal x hx a) l (g x hx a)]
    exact g x hx a
  have dense (y : ℕ) (B : P.Row S n m) : ∃ C, B.Extends C ∧ C.Converged U Ψ y := by
    obtain ⟨v,g⟩ := Tree.commonLevel ht y (m+B.width)
    have h : P.Prolongs S n (m+B.width) (fun _ => v) :=
      ⟨fun _ _ => rfl,fun w hw l _ => (g w hw l).1,fun _ _ _ _ => rfl⟩
    obtain ⟨C,e⟩ := B.append h
    refine ⟨C,fun a => ⟨v,(e a).symm⟩,fun x hx a => ?_⟩
    rw [e,← List.append_assoc]
    exact (g _ (B.legal x hx a) (B.length x hx a)).2.1
  obtain ⟨Q,h,g⟩ := R.finish (fun y B => B.Converged U Ψ y) mono dense (List.range N)
  exact ⟨Q,h,fun y hy => g y (List.mem_range.mpr hy)⟩

def Row.Separates (R : P.Row S n m) (U : Tree S D φ) (Ψ : Functional) (k : L) :=
  ∀ x ∈ S.level m, ∀ z ∈ S.level m, ∀ a b : P.Letter n,
    ¬ P.unionTable.rel k a.val b.val →
    U.Conflict Ψ (x ++ R.block a) (z ++ R.block b)

/-- One level works simultaneously for every possible parent on level m.
N bounds the inputs on which convergence is required. -/
theorem splittingLevel (hr : (P.alphabet c).Legal r.1)
    (ht : (subtree T r hr).Total Ψ) (stable : Stable T Ψ r)
    {k : L} (least : ∀ j, j ∈ K T Ψ r ↔ k ≤ j)
    (bound : n + 1 ≤ (c.after r.1.length r.2).stage m) (N : ℕ) :
    ∃ R : P.Row (P.tailSpace c r) n m,
      (∀ y < N, R.Converged (subtree T r hr) Ψ y) ∧ R.Separates (subtree T r hr) Ψ k := by
  classical
  let S := P.tailSpace c r
  let U := subtree T r hr
  let A := Word × Word × P.Letter n × P.Letter n
  let valid := fun w : A => w.1 ∈ S.level m ∧ w.2.1 ∈ S.level m ∧
    ¬ P.unionTable.rel k w.2.2.1.val w.2.2.2.val
  let req := fun (w : A) (B : P.Row S n m) => valid w →
    U.Conflict Ψ (w.1 ++ B.block w.2.2.1) (w.2.1 ++ B.block w.2.2.2)
  have mono : ∀ w B C, Row.Extends B C → req w B → req w C := by
    intro w B C h g v
    exact Tree.conflict_mono (g v) (B.legal _ v.1 _) (B.legal _ v.2.1 _)
      (C.legal _ v.1 _) (C.legal _ v.2.1 _) (B.prefix_of h _ _) (B.prefix_of h _ _)
  have dense : ∀ w (B : P.Row S n m), ∃ C, B.Extends C ∧ req w C := by
    rintro ⟨x,z,a,b⟩ B
    by_cases h : valid (x,z,a,b)
    · obtain ⟨hx,hz,diff⟩ := h
      have lx := B.length x hx a
      have lz := B.length z hz b
      have le : n+1 ≤ (c.after r.1.length r.2).stage (x ++ B.block a).length := by
        rw [lx]
        exact bound.trans ((c.after _ _).mono (Nat.le_add_right _ _))
      obtain ⟨f,y,hf,g⟩ := splitting_prolongation hr ht stable least
        (B.legal x hx a) (B.legal z hz b) (lz.trans lx.symm) le a b diff
      rw [lx] at hf
      obtain ⟨C,e⟩ := B.append hf
      refine ⟨C,fun p => ⟨f p,(e p).symm⟩,fun _ => ⟨y,?_⟩⟩
      simp only [e,← List.append_assoc]
      exact g
    · exact ⟨B,fun _ => ⟨[],by simp⟩,fun g => (h g).elim⟩
  let letters := (Finset.univ : Finset (P.Letter n)).toList
  let xs := (S.level m).product ((S.level m).product (letters.product letters))
  obtain ⟨B⟩ := firstRow (P := P) bound
  obtain ⟨C,_,g⟩ := B.finish req mono dense xs
  obtain ⟨R,h,conv⟩ := C.converge ht N
  refine ⟨R,conv,fun x hx z hz a b diff => ?_⟩
  have mem : (x,z,a,b) ∈ xs := by simp [xs,letters,S,hx,hz]
  exact mono _ C R h (g _ mem) ⟨hx,hz,diff⟩

end Code.Presentation
end LIS
