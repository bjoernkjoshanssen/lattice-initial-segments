module
public import LatticeInitialSegments.FiniteInjury

/-! The two kinds of injury on the permanent history. A switch
correction changes a positive guess to a negative one. A splitting
interruption keeps the bit and strictly lowers the rank of its payload.
Either may discard arbitrarily much younger work. -/
@[expose] public section
namespace LIS.Guess.Ranked
variable {A : Type} {R : Test} {rank : A → ℕ} {s : ℕ} {w z u v : Stack A}
  {p q j : Bool} {a : A}

/-- A successful push or correction may already have done its progress
step. A successful resume must mark that step complete. If an older
frame interrupts instead, all the retained switches passed this scan. -/
inductive Step (R : Test) (rank : A → ℕ) (s : ℕ) (w : Stack A) (p : Bool)
    (z : Stack A) (q : Bool) : Prop where
  | normal {b : Bool} (move : Transition R s w p z b) (done : b = false → q = false)
  | interrupt (v : Stack A) (j : Bool) (a b : A)
      (atFrame : v ++ [(j,a)] <+: w) (cut : z = v ++ [(j,b)])
      (clean : Clean R s z) (decrease : rank b < rank a)

structure Run (R : Test) (rank : A → ℕ) (w : ℕ → Stack A) (p : ℕ → Bool) : Prop where
  start : w 0 = []
  phase : p 0 = false
  next : ∀ s, Step R rank s (w s) (p s) (w (s+1)) (p (s+1))

private theorem before (x : u <+: w) (y : v <+: w) (len : u.length ≤ v.length) :
    u <+: v := by
  rcases List.prefix_or_prefix_of_prefix x y with e|e
  · exact e
  · rw [e.eq_of_length_le len]

private theorem snoc (clean : Clean R s w) (ok : j = true → Pass R s w) (a : A) :
    Clean R s (w ++ [(j,a)]) := by
  intro v b here
  by_cases len : v.length < w.length
  · exact clean v b (before here (List.prefix_append _ _) (by simp; omega))
  have lim := here.length_le
  have eq : v.length = w.length := by simp at lim; omega
  obtain ⟨rfl,e⟩ := List.append_inj (here.eq_of_length (by simp [eq])) eq
  exact ok (congrArg Prod.fst (List.cons.inj e.symm).1)

theorem clean_replace (clean : Clean R s w) (pre : v ++ [(j,a)] <+: w) (b : A) :
    Clean R s (v ++ [(j,b)]) := by
  refine snoc (fun u x e => clean u x (e.trans ((List.prefix_append _ _).trans pre))) ?_ b
  intro eq
  subst j
  exact clean v a pre

theorem Step.clean (h : Step R rank s w p z q) : Clean R s z := by
  cases h with
  | interrupt _ _ _ _ _ _ clean => exact clean
  | normal move =>
    rcases move with ⟨_,_,_,_,c,_,rfl,_⟩|⟨c,_,_,_,pass,rfl,_⟩|⟨c,_,rfl,_⟩
    · exact snoc c (by simp) _
    · exact snoc c pass.mp _
    · exact c

/-- If a step replaces one entry with the same older prefix, it must
have acted at that very depth. -/
private theorem exact_depth {d e : Bool × A}
    (old : u ++ [(j,a)] <+: w) (new : u <+: z)
    (lost : ¬ u ++ [(j,a)] <+: z) (here : v ++ [d] <+: w) (cut : z = v ++ [e]) (ne : d ≠ e) :
    u = v ∧ (j,a) = d := by
  subst z
  have le : v.length ≤ u.length := by
    by_contra! lt
    have uv := before old ((List.prefix_append _ _).trans here) (by simp; omega)
    exact lost (uv.trans (List.prefix_append _ _))
  have rev : u.length ≤ v.length := by
    have b := new.length_le
    by_contra! lt
    have eq := new.eq_of_length (by simp at b ⊢; omega)
    have prior : v ++ [e] <+: w := eq ▸ (List.prefix_append _ _).trans old
    have same := (before here prior (by simp)).eq_of_length (by simp)
    exact ne (List.cons.inj (List.append_inj same rfl).2).1
  have len := le_antisymm rev le
  have eq := (before old here (by simp [len])).eq_of_length (by simp [len])
  exact ⟨(List.append_inj eq len).1,(List.cons.inj (List.append_inj eq len).2).1⟩

def Honest (R : Test) (u : Stack A) (j : Bool) :=
  j = false → ¬ ∀ y, R (bits u) y

theorem Step.loss (h : Step R rank s w p z q)
    (old : u ++ [(j,a)] <+: w) (new : u <+: z) (lost : ¬ u ++ [(j,a)] <+: z)
    (honest : Honest R u j) :
    ∃ d b, z = u ++ [(d,b)] ∧ Honest R u d ∧
      ((j = true ∧ d = false) ∨ (d = j ∧ rank b < rank a)) := by
  cases h with
  | interrupt v d m b here cut _ lt =>
    obtain ⟨rfl,e⟩ := exact_depth old new lost here cut
      (by intro eq; obtain rfl := (Prod.mk.inj eq).2; exact (lt_irrefl _ lt))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨_,_,cut,honest,.inr ⟨rfl,lt⟩⟩
  | normal move =>
    rcases move with ⟨_,_,b,here,_,bad,cut,_⟩|⟨_,_,_,_,_,rfl,_⟩|⟨_,_,rfl,_⟩
    · obtain ⟨rfl,e⟩ := exact_depth old new lost here cut (by simp)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨_,b,cut,fun _ all => bad (fun y _ => all y),.inl ⟨rfl,rfl⟩⟩
    · exact (lost (old.trans (List.prefix_append _ _))).elim
    · exact (lost old).elim

/-- A permanent payload rules out any correction or rank drop inside
it. At its exact depth the next transition has only the phase choice. -/
theorem Step.intact (h : Step R rank s w p z q) (pre : w <+: z) :
    (p = true ∧ z = w ∧ q = false) ∨
    (p = false ∧ ∃ d b, z = w ++ [(d,b)] ∧ Honest R w d) := by
  cases h with
  | interrupt v d m b here cut _ lt =>
    rw [cut] at pre
    have eq := (here.trans pre).eq_of_length (by simp)
    have same := congrArg Prod.snd (List.cons.inj (List.append_inj eq rfl).2).1
    exact (lt_irrefl _ (show rank b < rank b from (show m = b from same) ▸ lt)).elim
  | normal move done =>
    rcases move with ⟨_,_,_,here,_,_,rfl,_⟩|⟨_,phase,d,b,pass,rfl,_⟩|⟨_,phase,eq,b⟩
    · have eq := (here.trans pre).eq_of_length (by simp)
      simp at eq
    · refine .inr ⟨phase,d,b,rfl,fun no all => ?_⟩
      have yes := pass.mpr (fun y _ => all y)
      simp [yes] at no
    · exact .inl ⟨phase,eq,done b⟩

end LIS.Guess.Ranked
