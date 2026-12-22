module
public import LatticeInitialSegments.FiniteInjury

/-! A scheduler for the three cases of Section 4. Only the oracle test
and the data saved at a switch are parameters. -/
@[expose] public section
namespace LIS.Guess
variable {A : Type*} (test : List Bool → ℕ → Bool)

def check (s : ℕ) (w : Stack A) :=
  (List.range (s+1)).all (test (bits w))

theorem check_iff (s : ℕ) (w : Stack A) :
    check test s w = true ↔ Pass (fun o y => test o y = true) s w := by
  simp [check,List.all_eq_true,Pass,Nat.lt_succ_iff]

def scan (s : ℕ) (v : Stack A) : Stack A → Option (Stack A)
  | [] => none
  | (j,a) :: w =>
    if j = true ∧ check test s v ≠ true then some v
    else scan s (v ++ [(j,a)]) w

private theorem clean_snoc {R : Test} {s : ℕ} {v : Stack A} (h : Clean R s v)
    (j : Bool) (a : A) (g : j = true → Pass R s v) : Clean R s (v ++ [(j,a)]) := by
  intro w b e
  have l := e.length_le
  simp only [List.length_append,List.length_singleton] at l
  by_cases eq : w.length = v.length
  · obtain ⟨p,q⟩ := List.append_inj (e.eq_of_length (by simp [eq])) eq
    rw [p]
    exact g (congrArg Prod.fst (List.cons.inj q.symm).1)
  · have f : w ++ [(true,b)] <+: v := by
      rcases List.prefix_or_prefix_of_prefix e (List.prefix_append _ _) with k|k
      · exact k
      · rw [k.eq_of_length_le (by simp; omega)]
    exact h _ _ f

local notation "R" => (fun o y => test o y = true)

theorem scan_spec (s : ℕ) (v w : Stack A) (clean : Clean R s v) :
    (scan test s v w = none ∧ Clean R s (v ++ w)) ∨
    ∃ u a, scan test s v w = some u ∧ u ++ [(true,a)] <+: v ++ w ∧
      Clean R s u ∧ ¬ Pass R s u := by
  induction w generalizing v with
  | nil => exact .inl ⟨rfl,by simpa⟩
  | cons p w ih =>
    obtain ⟨j,a⟩ := p
    rw [scan]
    split
    · rename_i h
      obtain ⟨rfl,g⟩ := h
      exact .inr ⟨v,a,rfl,⟨w,by simp⟩,clean,fun e => g ((check_iff _ _ _).mpr e)⟩
    · rename_i h
      have ok := clean_snoc clean j a (fun e => (check_iff _ _ _).mp
        (by_contra fun f => h ⟨e,f⟩))
      simpa only [List.append_assoc,List.singleton_append] using ih _ ok

/-- Arguments to save are stage, old stack, retained prefix, new bit.
A true phase flag means a requirement is pending. -/
def next (save : ℕ → Stack A → Stack A → Bool → A) (s : ℕ) (z : Stack A × Bool) :
    Stack A × Bool :=
  match scan test s [] z.1 with
  | some v => (v ++ [(false,save s z.1 v false)],true)
  | none =>
    if z.2 then (z.1,false)
    else
      let j := check test s z.1
      (z.1 ++ [(j,save s z.1 z.1 j)],true)

def states (save : ℕ → Stack A → Stack A → Bool → A) : ℕ → Stack A × Bool :=
  Nat.rec ([],false) (next test save)

theorem run (save : ℕ → Stack A → Stack A → Bool → A) :
    Run R (fun s => (states test save s).1) (fun s => (states test save s).2) := by
  refine ⟨rfl,rfl,fun s => ?_⟩
  let z := states test save s
  change Transition R s z.1 z.2 (next test save s z).1 (next test save s z).2
  have h : Clean R s ([] : Stack A) := by
    intro v a e
    have := e.length_le
    simp at this
  rcases scan_spec test s [] z.1 h with ⟨e,g⟩|⟨v,a,e,f,g,bad⟩
  · cases q : z.2 with
    | false =>
      exact .inr (.inl ⟨g,rfl,check test s z.1,save s z.1 z.1 (check test s z.1),
        check_iff _ _ _,by simp [next,e,q],by simp [next,e,q]⟩)
    | true => exact .inr (.inr ⟨g,rfl,by simp [next,e,q],by simp [next,e,q]⟩)
  · exact .inl ⟨v,a,save s z.1 v false,f,g,bad,by simp [next,e],by simp [next,e]⟩

end LIS.Guess
