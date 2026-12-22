module
public import LatticeInitialSegments.DegreeJoin

/-! On total indices e and f relative to B, the assertion that k
reduces the output of e to the output of f is Π₂(B). A certificate for
one input contains a prefix length of the second output and a common
stage for the finitely many computations relative to B. -/
@[expose] public section
namespace LIS.Interval
open FiniteUse Post

def read (e i : ℕ) (w : Word) := (numbered e).eval (i,w)
def ready (f n : ℕ) (w : Word) :=
  (List.range n).all fun j => (read f j w).isSome
def values (f n : ℕ) (w : Word) :=
  (List.range n).map fun j => (read f j w).getD 0

abbrev Args := ℕ × ℕ × ℕ × ℕ × ℕ × Word

def check : Args → Bool
  | (e,f,k,i,n,w) => ready f n w && (read e i w).isSome &&
      decide (read k i (values f n w) = read e i w)

theorem check_pr : Primrec check := by
  have r : Primrec (fun z : Input => ready z.1 z.2.1 z.2.2) :=
    Primrec.list_all (p := fun (z : Input) j => (read z.1 j z.2.2).isSome)
      (.comp .list_range (.comp .fst .snd))
      (Primrec.option_isSome.comp (numbered_pr.comp ((Primrec.fst.comp .fst).pair
        (Primrec.snd.pair (.comp .snd (.comp .snd .fst))))))
  have v : Primrec (fun z : Input => values z.1 z.2.1 z.2.2) :=
    Primrec.list_map (g := fun (z : Input) j => (read z.1 j z.2.2).getD 0)
      (.comp .list_range (.comp .fst .snd))
      (Primrec.option_getD.comp (numbered_pr.comp ((Primrec.fst.comp .fst).pair
        (Primrec.snd.pair (.comp .snd (.comp .snd .fst))))) (.const 0))
  have t : Primrec (fun z : Args => z.2.2.2) := .comp .snd (.comp .snd .snd)
  have fnw := (Primrec.fst.comp (Primrec.snd (α := ℕ) (β := ℕ × ℕ × Input))).pair
    (Primrec.snd.comp t)
  have a := numbered_pr.comp (Primrec.fst.pair
    ((Primrec.fst.comp t).pair (.comp .snd (.comp .snd t))))
  have b := numbered_pr.comp ((Primrec.fst.comp (.comp .snd .snd)).pair
    ((Primrec.fst.comp t).pair (v.comp fnw)))
  exact Primrec.and.comp (Primrec.and.comp (r.comp fnw) (.comp .option_isSome a))
    (Primrec.eq.comp b a).decide

variable {e f k : ℕ} {B X Y : RealSeq}

theorem data_eq (h : (numbered f).Computes B Y) {n s : ℕ}
    (r : ready f n (initial B s) = true) : values f n (initial B s) = initial Y n := by
  apply List.map_congr_left
  intro j hj
  obtain ⟨a,t⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp r j hj)
  have d := Functional.unique h (n := s) (y := j) t
  rw [t,d]
  rfl

theorem data_ready (h : (numbered f).Computes B Y) (n : ℕ) :
    ∃ s, ∀ m ≥ s, ready f n (initial B m) = true := by
  induction n with
  | zero => exact ⟨0,by simp [ready]⟩
  | succ n ih =>
    obtain ⟨s,g⟩ := ih
    obtain ⟨u,t⟩ := h n
    refine ⟨max s u,fun m l => ?_⟩
    have y : read f n (initial B m) = some (Y n) :=
      (numbered f).persists (initial_prefix B (by omega : u ≤ m)) t
    unfold ready at *
    rw [List.range_succ,List.all_append,g m (by omega)]
    simp [y]

def Good (B : RealSeq) (z : ℕ) :=
  ∀ i, ∃ t : ℕ, check (z.unpair.1.unpair.1,z.unpair.1.unpair.2,z.unpair.2,
    i,t.unpair.1,initial B t.unpair.2) = true

theorem good_iff (a : (numbered e).Computes B X) (b : (numbered f).Computes B Y) :
    Good B (Nat.pair (Nat.pair e f) k) ↔ (numbered k).Computes Y X := by
  simp only [Good,Nat.unpair_pair,check,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h i
    obtain ⟨t,⟨r,p⟩,d⟩ := h i
    obtain ⟨v,m⟩ := Option.isSome_iff_exists.mp p
    have u := Functional.unique a (n := t.unpair.2) (y := i) m
    rw [data_eq b r,m,u] at d
    exact ⟨_,d⟩
  · intro h i
    obtain ⟨n,t⟩ := h i
    obtain ⟨s,r⟩ := data_ready b n
    obtain ⟨u,v⟩ := a i
    have p : read e i (initial B (max s u)) = some (X i) :=
      (numbered e).persists (initial_prefix B (le_max_right _ _)) v
    have g := r (max s u) (le_max_left _ _)
    refine ⟨Nat.pair n (max s u),?_⟩
    simp only [Nat.unpair_pair,g,p,data_eq b g]
    exact ⟨⟨trivial,rfl⟩,t⟩

end LIS.Interval
