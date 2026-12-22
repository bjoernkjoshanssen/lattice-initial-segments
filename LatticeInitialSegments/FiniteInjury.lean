module
public import LatticeInitialSegments.Table

/-! Definition 2.33 and Lemma 4.3. The payload at each switch can contain
the entire saved condition, including its schedule and stem. -/
@[expose] public section
namespace LIS.Guess
open scoped Classical

abbrev Test := List Bool → ℕ → Prop
variable (R : Test)

noncomputable def bit (o : List Bool) := decide (∀ y, R o y)

noncomputable def path : ℕ → List Bool :=
  Nat.rec [] fun _ o => o ++ [bit R o]

theorem path_succ (n : ℕ) : path R (n+1) = path R n ++ [bit R (path R n)] := rfl

@[simp] theorem length_path (n : ℕ) : (path R n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [path_succ,ih]

variable {A : Type*}
abbrev Stack (A : Type*) := List (Bool × A)
def bits (w : Stack A) := w.map Prod.fst

def Pass (s : ℕ) (w : Stack A) := ∀ y ≤ s, R (bits w) y

def Clean (s : ℕ) (w : Stack A) :=
  ∀ (v : Stack A) a, v ++ [(true,a)] <+: w → Pass R s v

/-- The flag is true in the requirement phase. Cleanliness of v makes
the failed switch in the first clause the least failed switch. -/
def Transition (s : ℕ) (w : Stack A) (p : Bool) (z : Stack A) (q : Bool) :=
  (∃ v a b, v ++ [(true,a)] <+: w ∧ Clean R s v ∧ ¬ Pass R s v ∧
    z = v ++ [(false,b)] ∧ q = true) ∨
  (Clean R s w ∧ p = false ∧ ∃ j b, (j = true ↔ Pass R s w) ∧
    z = w ++ [(j,b)] ∧ q = true) ∨
  (Clean R s w ∧ p = true ∧ z = w ∧ q = false)

private theorem before {x y w : List A} (hx : x <+: w) (hy : y <+: w)
    (le : x.length ≤ y.length) : x <+: y := by
  rcases List.prefix_or_prefix_of_prefix hx hy with h|h
  · exact h
  · rw [h.eq_of_length_le le]

theorem path_clean (n s : ℕ) {w : Stack A} (h : bits w = path R n) : Clean R s w := by
  intro v a e
  have g : bits v ++ [true] <+: path R n := by
    rw [← h]
    simpa [bits] using e.map Prod.fst
  clear h e
  induction n with
  | zero => simp [path] at g
  | succ n ih =>
    rw [path_succ] at g
    have le := g.length_le
    simp only [List.length_append,List.length_singleton,length_path] at le
    by_cases eq : (bits v).length = n
    · have same := g.eq_of_length (by simp [eq])
      obtain ⟨f,t⟩ := List.append_inj same (by simp [eq])
      have b : ∀ y, R (path R n) y := by simpa [bit] using t.symm
      exact fun y _ => f.symm ▸ b y
    · exact ih (before g (List.prefix_append _ _) (by simp; omega))

variable {R} {w : ℕ → Stack A} {p : ℕ → Bool}

structure Run (R : Test) (w : ℕ → Stack A) (p : ℕ → Bool) : Prop where
  start : w 0 = []
  phase : p 0 = false
  next : ∀ s, Transition R s (w s) (p s) (w (s+1)) (p (s+1))

namespace Run
variable (H : Run R w p)
include H

private theorem retain {s : ℕ} {u : Stack A} (e : u <+: w s) (g : Clean R s u) :
    u <+: w (s+1) ∧ (p (s+1) = true → u.length < (w (s+1)).length) := by
  rcases H.next s with ⟨v,a,b,h,_,bad,f,_⟩|⟨_,_,j,b,_,f,_⟩|⟨_,_,f,q⟩
  · have le : u.length ≤ v.length := by
      by_contra ng; have gt := Nat.lt_of_not_ge ng
      exact bad (g v a (before h e (by simp; omega)))
    rw [f]
    exact ⟨(before e ((List.prefix_append _ _).trans h) le).trans (List.prefix_append _ _),
      fun _ => by simp; omega⟩
  · rw [f]
    exact ⟨e.trans (List.prefix_append _ _),fun _ => by simp; exact Nat.lt_succ_of_le e.length_le⟩
  · rw [f]
    exact ⟨e,by simp [q]⟩

theorem permanent {s n : ℕ} (g : bits (w s) = path R n) :
    ∀ t ≥ s, w s <+: w t := by
  intro t le
  induction t,le using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ t _ ih => exact (H.retain ih (path_clean R n t g)).1

private theorem settledSwitch {s n : ℕ} (g : bits (w s) = path R n) (phase : p s = false) :
    ∃ t > s, bits (w t) = path R (n+1) ∧ p t = true := by
  have clean := path_clean R n s g
  rcases H.next s with ⟨v,a,_,e,_,bad,_⟩|⟨_,_,j,b,hj,f,q⟩|⟨_,q,_⟩
  · exact (bad (clean v a e)).elim
  · by_cases eq : j = bit R (path R n)
    · exact ⟨s+1,by omega,by simp [f,path_succ,bits,eq,show (w s).map Prod.fst = _ from g],q⟩
    have wrong : j = true ∧ bit R (path R n) = false := by
      have fwd (hb : bit R (path R n) = true) : j = true := by
        have h : ∀ y, R (path R n) y := by simpa [bit] using hb
        exact hj.mpr (fun y _ => by rw [g]; exact h y)
      cases hb : bit R (path R n) with
      | true => exact (eq ((fwd hb).trans hb.symm)).elim
      | false => exact ⟨by cases j with | false => exact (eq hb.symm).elim | true => rfl,rfl⟩
    obtain ⟨jt,no⟩ := wrong
    have bad : ¬ ∀ y, R (path R n) y := by simpa [bit] using no
    obtain ⟨y,hy⟩ := not_forall.mp bad
    subst j
    have ex : ∃ t, s+1 ≤ t ∧ ¬ Pass R t (w s) :=
      ⟨s+1+y,by omega,fun h => hy (g ▸ h y (by omega))⟩
    let t := Nat.find ex
    obtain ⟨le,fail⟩ := Nat.find_spec ex
    change s+1 ≤ t at le
    change ¬ Pass R t (w s) at fail
    have stays : ∀ u ≥ s+1, u ≤ t → w s ++ [(true,b)] <+: w u := by
      intro u low
      induction u,low using Nat.le_induction with
      | base => intro _; rw [f]
      | succ u low ih =>
        intro high
        have pass : Pass R u (w s) := by
          by_contra bad'
          exact Nat.find_min ex high ⟨low,bad'⟩
        apply (H.retain (ih (by omega)) _).1
        intro v a hv
        have l := hv.length_le
        simp only [List.length_append,List.length_singleton] at l
        by_cases eq : v.length = (w s).length
        · have e := hv.eq_of_length (by simp [eq])
          rw [(List.append_inj e eq).1]
          exact pass
        · exact path_clean R n u g _ _ (before hv (List.prefix_append _ _) (by simp; omega))
    have e := stays t le le_rfl
    rcases H.next t with ⟨v,a,d,h,good,err,z,r⟩|⟨cl,_⟩|⟨cl,_⟩
    · have l : (w s).length ≤ v.length := by
        by_contra ng
        exact err (path_clean R n t g v a (before h (H.permanent g t (by omega)) (by simp; omega)))
      have rle : v.length ≤ (w s).length := by
        by_contra ng
        exact fail (good _ b (before e ((List.prefix_append _ _).trans h) (by simp; omega)))
      have ve := (before (H.permanent g t (by omega)) ((List.prefix_append _ _).trans h) l).eq_of_length
        (Nat.le_antisymm l rle)
      refine ⟨t+1,by omega,?_,r⟩
      rw [z,← ve,path_succ,no]
      simp [bits]
      exact g
    · exact (fail (cl _ _ e)).elim
    · exact (fail (cl _ _ e)).elim
  · simp [phase] at q

private theorem perform {s n : ℕ} (g : bits (w s) = path R n) (q : p s = true) :
    w (s+1) = w s ∧ p (s+1) = false := by
  rcases H.next s with ⟨v,a,_,e,_,bad,_⟩|⟨_,f,_⟩|⟨_,_,h,f⟩
  · exact (bad (path_clean R n s g v a e)).elim
  · simp [q] at f
  · exact ⟨h,f⟩

/-- At the end of stage s the last switch at n has occurred. The next
transition executes Req(n), and no later stage can execute it again. -/
theorem lemma43 (n : ℕ) :
    ∃ s, bits (w s) = path R (n+1) ∧ p s = true ∧
      (∀ t ≥ s, w s <+: w t) ∧ w (s+1) = w s ∧ p (s+1) = false ∧
      ∀ t > s, p t = true → n+1 < (w t).length := by
  have ready (k : ℕ) : ∃ s, bits (w s) = path R k ∧ p s = false := by
    induction k with
    | zero => exact ⟨0,by rw [H.start]; rfl,H.phase⟩
    | succ k ih =>
      obtain ⟨s,h,g⟩ := ih
      obtain ⟨t,_,e,q⟩ := H.settledSwitch h g
      obtain ⟨a,b⟩ := H.perform e q
      exact ⟨t+1,a.symm ▸ e,b⟩
  obtain ⟨u,h,g⟩ := ready n
  obtain ⟨s,_,e,q⟩ := H.settledSwitch h g
  obtain ⟨a,b⟩ := H.perform e q
  refine ⟨s,e,q,H.permanent e,a,b,?_⟩
  rintro (_|t) gt flag
  · omega
  have l := (H.retain (H.permanent e t (by omega)) (path_clean R _ t e)).2 flag
  have len : (w s).length = n+1 := by simpa [bits] using congrArg List.length e
  exact len ▸ l

end Run
end LIS.Guess
