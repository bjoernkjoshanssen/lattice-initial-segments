module
public import LatticeInitialSegments.RankedInjury

/-! Stabilization by depth. After the older prefix has settled, prefer
an actual negative switch to a positive one, then take the least rank
ever reached there. The resulting prefix can never again be injured.
This argument selects stages in the proof only. -/
@[expose] public section
namespace LIS.Guess.Ranked
open scoped Classical
variable {A : Type} {R : Test} {rank : A → ℕ} {s : ℕ} {w : ℕ → Stack A} {p : ℕ → Bool}

def Fixed (w : ℕ → Stack A) (s : ℕ) := ∀ t ≥ s, w s <+: w t

private theorem best (r : A → ℕ) (seen : Bool → A → Prop) (ex : ∃ j a, seen j a) :
    ∃ j a, seen j a ∧ (∀ b, seen false b → j = false) ∧
      ∀ b, seen j b → r a ≤ r b := by
  have pick : ∃ j, (∃ a, seen j a) ∧ ∀ b, seen false b → j = false := by
    by_cases h : ∃ a, seen false a
    · exact ⟨false,h,fun _ _ => rfl⟩
    obtain ⟨j,a,e⟩ := ex
    exact ⟨j,⟨a,e⟩,fun b hb => (h ⟨b,hb⟩).elim⟩
  obtain ⟨j,⟨a,h⟩,prior⟩ := pick
  have has : ∃ n, ∃ b, seen j b ∧ r b = n := ⟨_,a,h,rfl⟩
  obtain ⟨b,hb,eq⟩ := Nat.find_spec has
  exact ⟨j,b,hb,prior,fun y hy => eq.trans_le (Nat.find_min' has ⟨y,hy,rfl⟩)⟩

namespace Run
variable (H : Run R rank w p)
include H

/-- Once the older slots persist, some extension by one full slot
persists. The bit is genuine even if the winning slot was a restart. -/
theorem extend (fixed : Fixed w s) (done : p s = false) :
    ∃ t > s, Fixed w t ∧ ∃ a, w t = w s ++ [(bit R (bits (w s)),a)] := by
  let seen (j : Bool) (a : A) :=
    Honest R (w s) j ∧ ∃ t > s, w t = w s ++ [(j,a)]
  have ex : ∃ j a, seen j a := by
    rcases (H.next s).intact (fixed _ (Nat.le_succ s)) with ⟨yes,_⟩|⟨_,j,a,e,h⟩
    · simp [done] at yes
    · exact ⟨j,a,h,_,Nat.lt_succ_self _,e⟩
  obtain ⟨j,a,⟨honest,t,st,atT⟩,prefer,least⟩ := best rank seen ex
  have keep : Fixed w t := by
    intro k le
    induction le with
    | refl => exact List.prefix_refl _
    | @step k tk ih =>
      by_contra lost
      rw [atT] at ih lost
      have sk := st.trans_le tk
      obtain ⟨d,b,e,real,less⟩ :=
        (H.next k).loss ih (fixed _ (by omega)) lost honest
      have mem : seen d b := ⟨real,_,by omega,e⟩
      rcases less with ⟨yes,rfl⟩|⟨rfl,lt⟩
      · simp [prefer b mem] at yes
      · exact (not_lt_of_ge (least b mem)) lt
  have right : j = bit R (bits (w s)) := by
    cases e : j with
    | false => simpa [bit] using honest e
    | true =>
      have all : ∀ y, R (bits (w s)) y := by
        intro y
        have pre := keep (t+y+1) (by omega)
        rw [atT,e] at pre
        exact (H.next (t+y)).clean (w s) a pre y (by omega)
      simp [bit,all]
  exact ⟨t,st,keep,a,by rwa [← right]⟩

theorem complete (fixed : Fixed w s) :
    ∃ t ≥ s, w t = w s ∧ Fixed w t ∧ p t = false := by
  cases e : p s with
  | false => exact ⟨s,le_rfl,rfl,fixed,e⟩
  | true =>
    rcases (H.next s).intact (fixed _ (Nat.le_succ s)) with ⟨_,eq,no⟩|⟨no,_⟩
    · exact ⟨s+1,Nat.le_succ _,eq,fun k le => by rw [eq]; exact fixed _ (by omega),no⟩
    · simp [e] at no

theorem depth (n : ℕ) :
    ∃ s ≥ n, bits (w s) = path R n ∧ Fixed w s ∧ p s = false := by
  induction n with
  | zero => exact ⟨0,le_rfl,by rw [H.start]; rfl,fun _ _ => by rw [H.start]; exact List.nil_prefix,
      H.phase⟩
  | succ n ih =>
    obtain ⟨s,ns,eq,g,done⟩ := ih
    obtain ⟨t,lt,f,a,atT⟩ := H.extend g done
    obtain ⟨u,le,same,stable,phase⟩ := H.complete f
    refine ⟨u,by omega,?_,stable,phase⟩
    rw [same,atT,path_succ,← eq]
    simp [bits]

end Run

/-- A saved book may forget the rank and the local continuation data.
The full proof of stabilization takes place before this projection. -/
def forget {B : Type} (f : A → B) (w : Stack A) : Stack B := w.map (fun x => (x.1,f x.2))

theorem bits_forget {B : Type} (f : A → B) (w : Stack A) : bits (forget f w) = bits w := by
  simp [bits,forget,Function.comp_def]

def Projects (R : Test) (w : ℕ → Stack A) (p : ℕ → Bool) :=
  ∃ (B : Type) (r : B → ℕ) (f : B → A) (v : ℕ → Stack B),
    Run R r v p ∧ ∀ s, w s = forget f (v s)

theorem Projects.of_run (h : Guess.Run R w p) : Projects R w p := by
  refine ⟨A,fun _ => 0,id,w,⟨h.start,h.phase,fun s => .normal (h.next s) id⟩,?_⟩
  intro s
  simp [forget]

theorem Projects.depth (h : Projects R w p) (n : ℕ) :
    ∃ s ≥ n, bits (w s) = path R n ∧ Fixed w s ∧ p s = false := by
  obtain ⟨B,r,f,v,g,e⟩ := h
  obtain ⟨s,le,eq,keep,done⟩ := g.depth n
  refine ⟨s,le,by rw [e,bits_forget,eq],?_,done⟩
  intro t st
  rw [e,e]
  exact (keep t st).map _

end LIS.Guess.Ranked
