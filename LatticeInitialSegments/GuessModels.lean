module
public import LatticeInitialSegments.FiniteInjury
public import LatticeInitialSegments.Reduction

/-! A finite semantic presentation of the quotients in Proposition 2.34.
A model lists the generators sent to zero by a map to the two-element
bounded join semilattice. -/
@[expose] public section
namespace LIS.Guess
open Code
abbrev Node := List Bool

def A (i : ℕ) := size i
def B (i : ℕ) := size (Code.bits i)
def C (i : ℕ) := size (Code.bits (Code.bits i))
def witness (i : ℕ) := Code.bits (Code.bits (Code.bits i))

theorem bounds (i : ℕ) : A i ≤ i ∧ B i ≤ i ∧ C i ≤ i := by
  have l (n : ℕ) : size n ≤ n := by simpa [size] using Nat.left_le_pair n.unpair.1 n.unpair.2
  have r (n : ℕ) : Code.bits n ≤ n := by simpa [Code.bits] using Nat.right_le_pair n.unpair.1 n.unpair.2
  exact ⟨l _,(l _).trans (r i),(l _).trans ((r _).trans (r i))⟩

abbrev equation (i : ℕ) (m : Word) := (A i ∈ m ∧ B i ∈ m ↔ C i ∈ m)

def expand (n : ℕ) (ms : List Word) :=
  ms ++ ms.map (fun m => (n+2) :: m)

def advance (n : ℕ) (b : Bool) (ms : List Word) :=
  let all := expand n ms
  let ok := all.filter (fun m => decide (equation n m))
  if b = true ∧ ok ≠ [] then ok else all

def models (o : Node) :=
  (o.foldl (fun p b => (p.1+1,advance p.1 b p.2)) (0,[[0]])).2

theorem models_succ (o : Node) (b : Bool) :
    models (o ++ [b]) = advance o.length b (models o) := by
  have len (v : Node) :
      (v.foldl (fun p b => (p.1+1,advance p.1 b p.2)) (0,[[0]])).1 = v.length := by
    induction v using List.reverseRecOn with
    | nil => rfl
    | append_singleton v a ih => simp [List.foldl_append,ih]
  simp only [models,List.foldl_append,List.foldl_cons,List.foldl_nil,len]

theorem models_ne (o : Node) : models o ≠ [] := by
  induction o using List.reverseRecOn with
  | nil => simp [models]
  | append_singleton o b ih =>
    rw [models_succ]
    simp only [advance]
    split
    · exact And.right (by assumption)
    · simp [expand,ih]

theorem parent {o : Node} {b : Bool} {m : Word} (h : m ∈ models (o ++ [b])) :
    ∃ v ∈ models o, m = v ∨ m = (o.length+2) :: v := by
  rw [models_succ] at h
  have g : m ∈ expand o.length (models o) := by
    simp only [advance] at h
    split at h
    · exact (List.mem_filter.mp h).1
    · exact h
  rcases List.mem_append.mp g with e|e
  · exact ⟨m,e,.inl rfl⟩
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp e
  exact ⟨v,hv,.inr rfl⟩

theorem constants {o : Node} {m : Word} (h : m ∈ models o) : 0 ∈ m ∧ 1 ∉ m := by
  induction o using List.reverseRecOn generalizing m with
  | nil =>
    have : m = [0] := by simpa [models] using h
    simp [this]
  | append_singleton o b ih =>
    obtain ⟨v,hv,rfl|rfl⟩ := parent h
    · exact ih hv
    · simp [(ih hv).1,(ih hv).2]

def Small (o : Node) (x : Word) := ∀ a ∈ x, a < o.length+2

def Holds (x m : Word) := ∀ a ∈ x, a ∈ m

def Below (o : Node) (x y : Word) := ∀ m ∈ models o, Holds y m → Holds x m

theorem small_next {o : Node} {x : Word} (h : Small o x) (b : Bool) : Small (o ++ [b]) x :=
  fun a ha => by have := h a ha; simp; omega

theorem below_next {o : Node} {x y : Word} (hy : Small o y) (h : Below o x y) (b : Bool) :
    Below (o ++ [b]) x y := by
  intro m hm e
  obtain ⟨v,hv,rfl|rfl⟩ := parent hm
  · exact h _ hv e
  · have g : Holds y v := fun a ha => (List.mem_cons.mp (e a ha)).resolve_left (ne_of_lt (hy a ha))
    exact fun a ha => List.mem_cons_of_mem _ (h v hv g a ha)

variable {L : Type} [SemilatticeSup L] [BoundedOrder L] [Nontrivial L]

/-- Normal form with names for the bounds and a Σ₂ test for equality
of the join with the element named by c. -/
structure Names (L : Type) [SemilatticeSup L] [BoundedOrder L] where
  val : ℕ → L
  onto : Function.Surjective val
  zero : val 0 = ⊥
  one : val 1 = ⊤
  test : ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  spec : ∀ a b c, val a ⊔ val b = val c ↔ ∃ n, ∀ z, test a b c n z

namespace Names
variable (N : Names L)
def R (o : Node) (z : ℕ) := N.test (A o.length) (B o.length) (C o.length) (witness o.length) z
noncomputable abbrev atStage (i : ℕ) := path N.R i

def eval : Word → L
  | [] => ⊥
  | a :: w => N.val a ⊔ eval w

omit [Nontrivial L] in
theorem eval_le (x : Word) (u : L) : N.eval x ≤ u ↔ ∀ a ∈ x, N.val a ≤ u := by
  induction x with
  | nil => simp [eval]
  | cons a x ih => simp [eval,sup_le_iff,ih]

open scoped Classical
omit [Nontrivial L] in
theorem truth {i : ℕ} (h : bit N.R (N.atStage i) = true) :
    N.val (A i) ⊔ N.val (B i) = N.val (C i) := by
  apply (N.spec _ _ _).mpr
  exact ⟨witness i,by simpa [R,atStage] using (of_decide_eq_true h)⟩

omit [Nontrivial L] in
theorem threshold (i : ℕ) (u : L) (ne : u ≠ ⊤) :
    ∃ m ∈ models (N.atStage i), ∀ a < i+2, a ∈ m ↔ N.val a ≤ u := by
  induction i with
  | zero =>
    refine ⟨[0],List.mem_cons_self,fun a ha => ?_⟩
    have : a = 0 ∨ a = 1 := by omega
    rcases this with rfl|rfl <;> simp [N.zero,N.one,ne]
  | succ i ih =>
    obtain ⟨v,hv,g⟩ := ih
    classical
    let m := if N.val (i+2) ≤ u then (i+2) :: v else v
    have mem : m ∈ expand i (models (N.atStage i)) := by
      unfold m
      split
      · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨v,hv,rfl⟩))
      · exact List.mem_append.mpr (.inl hv)
    have small (o : Node) (w : Word) (h : w ∈ models o) : Small o w := by
      induction o using List.reverseRecOn generalizing w with
      | nil =>
        have : w = [0] := by simpa [models] using h
        simp [this,Small]
      | append_singleton o b ih =>
        obtain ⟨v,hv,rfl|rfl⟩ := parent h
        · exact small_next (ih _ hv) _
        · intro a ha
          rcases List.mem_cons.mp ha with rfl|ha
          · simp
          · exact small_next (ih _ hv) b a ha
    have fresh : i+2 ∉ v := by
      intro h
      have := small _ _ hv _ h
      simp [atStage] at this
    have eq (a : ℕ) (ha : a < i+1+2) : a ∈ m ↔ N.val a ≤ u := by
      by_cases e : a = i+2
      · subst a
        unfold m; split <;> simp [*]
      · unfold m; split <;> simp [e,g a (by omega)]
    refine ⟨m,?_,eq⟩
    rw [atStage,path_succ,models_succ,length_path]
    simp only [advance]
    split
    · rename_i h
      apply List.mem_filter.mpr
      refine ⟨mem,decide_eq_true ?_⟩
      obtain ⟨ha,hb,hc⟩ := bounds i
      unfold equation
      rw [eq _ (by omega),eq _ (by omega),eq _ (by omega),← sup_le_iff,N.truth h.1]
    · exact mem

end Names
end LIS.Guess
