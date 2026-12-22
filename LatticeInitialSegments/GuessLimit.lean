module
public import LatticeInitialSegments.GuessLattice

/-! The direct limit of Definition 2.32 and its order isomorphism with
the given semilattice. The limit order is defined before using any names. -/
@[expose] public section
namespace LIS.Guess
open Stage
open scoped Classical

theorem path_prefix (R : Test) {i j : ℕ} (h : i ≤ j) : path R i <+: path R j := by
  induction j,h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ j _ ih => exact ih.trans (List.prefix_append _ _)

abbrev Point (R : Test) := Σ i, Stage (path R i)

def Eventually {R : Test} (x y : Point R) :=
  ∃ j, ∃ (a : x.1 ≤ j) (b : y.1 ≤ j), move (path_prefix R a) x.2 ≤ move (path_prefix R b) y.2

theorem eventually_iff {R : Test} (x y : Point R) : Eventually x y ↔
    ∃ j, x.1 ≤ j ∧ y.1 ≤ j ∧ Below (path R j) x.2.rep y.2.rep := by
  simp only [Eventually,move,le_iff,exists_prop]

instance (R : Test) : Preorder (Point R) where
  le := Eventually
  le_refl x := ⟨x.1,le_rfl,le_rfl,le_rfl⟩
  le_trans x y z h g := by
    obtain ⟨j,hx,hy,a⟩ := (eventually_iff x y).mp h
    obtain ⟨k,hy',hz,b⟩ := (eventually_iff y z).mp g
    have f := transport (path_prefix R (le_max_left j k)) (grow (path_prefix R hy) y.2.small) a
    have e := transport (path_prefix R (le_max_right j k)) (grow (path_prefix R hz) z.2.small) b
    exact (eventually_iff x z).mpr ⟨max j k,by omega,by omega,fun m hm q => f m hm (e m hm q)⟩

def sameClass (R : Test) : Setoid (Point R) where
  r x y := x ≤ y ∧ y ≤ x
  iseqv := ⟨fun _ => ⟨le_rfl,le_rfl⟩,fun h => h.symm,
    fun a b => ⟨a.1.trans b.1,b.2.trans a.2⟩⟩

def Limit (R : Test) := Quotient (sameClass R)

def cell {R : Test} (x : Point R) : Limit R := Quotient.mk _ x

instance (R : Test) : PartialOrder (Limit R) where
  le := Quotient.lift₂ (fun x y => x ≤ y) (by
    intro x y a b h g
    exact propext ⟨fun e => h.2.trans (e.trans g.1),fun e => h.1.trans (e.trans g.2)⟩)
  le_refl x := Quotient.inductionOn x (fun a => show a ≤ a from le_rfl)
  le_trans x y z := Quotient.inductionOn₃ x y z
    (fun _ _ _ h g => le_trans h g)
  le_antisymm x y := Quotient.inductionOn₂ x y (fun _ _ h g => Quotient.sound ⟨h,g⟩)

namespace Names
variable {L : Type} [SemilatticeSup L] [BoundedOrder L] [Nontrivial L] (N : Names L)

omit [Nontrivial L] in
theorem reflect {i : ℕ} {x y : Word} (hx : Small (N.atStage i) x)
    (hy : Small (N.atStage i) y) (h : Below (N.atStage i) x y) : N.eval x ≤ N.eval y := by
  by_cases e : N.eval y = ⊤
  · rw [e]; exact le_top
  obtain ⟨m,hm,g⟩ := N.threshold i _ e
  have fy : Holds y m := fun a ha => (g a (by simpa [atStage] using hy a ha)).mpr
    ((N.eval_le _ _).mp le_rfl a ha)
  exact (N.eval_le _ _).mpr fun a ha =>
    (g a (by simpa [atStage] using hx a ha)).mp (h m hm fy a ha)

theorem accepts {i : ℕ} (h : bit N.R (N.atStage i) = true) :
    ∀ m ∈ models (N.atStage (i+1)), equation i m := by
  obtain ⟨m,hm,g⟩ := N.threshold i ⊥ (ne_of_lt bot_lt_top)
  obtain ⟨a,b,c⟩ := bounds i
  have ok : equation i m := by
    unfold equation
    rw [g _ (by omega),g _ (by omega),g _ (by omega),← sup_le_iff,N.truth h]
  have mem : m ∈ expand i (models (N.atStage i)) := List.mem_append.mpr (.inl hm)
  have ne := List.ne_nil_of_mem (List.mem_filter.mpr
    ⟨mem,decide_eq_true ok⟩ : m ∈ (expand i (models (N.atStage i))).filter
      (fun w => decide (equation i w)))
  change ∀ w ∈ models (N.atStage i ++ [bit N.R (N.atStage i)]), equation i w
  rw [models_succ]
  have l : (N.atStage i).length = i := length_path _ _
  simp only [l,advance]
  rw [ite_eq_left ⟨h,ne⟩]
  exact fun _ e => of_decide_eq_true (List.mem_filter.mp e).2

theorem eventually_equation (a b c : ℕ) (e : N.val a ⊔ N.val b = N.val c) :
    ∃ n, ∀ j ≥ n, ∀ m ∈ models (N.atStage j), a ∈ m ∧ b ∈ m ↔ c ∈ m := by
  obtain ⟨w,hw⟩ := (N.spec _ _ _).mp e
  let i := Nat.pair a (Nat.pair b (Nat.pair c w))
  have h : bit N.R (N.atStage i) = true := by
    apply decide_eq_true
    simpa [R,atStage,A,B,C,witness,i,Code.size,Code.bits] using hw
  have g : ∀ m ∈ models (N.atStage (i+1)), a ∈ m ∧ b ∈ m ↔ c ∈ m := by
    simpa [equation,A,B,C,i,Code.size,Code.bits] using N.accepts h
  have le : a ≤ i ∧ b ≤ i ∧ c ≤ i := by
    simpa [A,B,C,i,Code.size,Code.bits] using bounds i
  refine ⟨i+1,?_⟩
  intro j hj
  induction j,hj using Nat.le_induction with
  | base => exact g
  | succ j hj ih =>
    intro m hm
    obtain ⟨v,hv,rfl|rfl⟩ := parent (o := N.atStage j) (b := bit N.R (N.atStage j)) hm
    · exact ih _ hv
    · have l : (N.atStage j).length = j := length_path _ _
      simp only [List.mem_cons,l,show a ≠ j+2 by omega,show b ≠ j+2 by omega,
        show c ≠ j+2 by omega,false_or]
      exact ih _ hv

theorem reduce_word (x : Word) (c : ℕ) (hc : N.eval x = N.val c) :
    ∃ n, ∀ j ≥ n, ∀ m ∈ models (N.atStage j), Holds x m ↔ c ∈ m := by
  induction x generalizing c with
  | nil =>
    obtain ⟨n,g⟩ := N.eventually_equation 0 0 c (by simpa [N.zero,eval] using hc)
    exact ⟨n,fun j hj m hm => iff_of_true (by simp [Holds])
      ((g j hj m hm).mp ⟨(constants hm).1,(constants hm).1⟩)⟩
  | cons a x ih =>
    obtain ⟨b,hb⟩ := N.onto (N.eval x)
    obtain ⟨u,f⟩ := ih b hb.symm
    obtain ⟨v,g⟩ := N.eventually_equation a b c (by rw [hb]; exact hc)
    refine ⟨max u v,fun j hj m hm => ?_⟩
    rw [← g j (by omega) m hm,← f j (by omega) m hm]
    simp [Holds]

noncomputable def value (x : Point N.R) := N.eval x.2.rep

theorem order (x y : Point N.R) : x ≤ y ↔ N.value x ≤ N.value y := by
  rw [show x ≤ y ↔ _ from eventually_iff x y]
  constructor
  · rintro ⟨j,hx,hy,g⟩
    exact N.reflect (grow (path_prefix _ hx) x.2.small) (grow (path_prefix _ hy) y.2.small) g
  · intro h
    obtain ⟨a,ha⟩ := N.onto (N.value x)
    obtain ⟨b,hb⟩ := N.onto (N.value y)
    obtain ⟨u,f⟩ := N.reduce_word _ a ha.symm
    obtain ⟨v,g⟩ := N.reduce_word _ b hb.symm
    obtain ⟨w,t⟩ := N.eventually_equation a b b (by rw [ha,hb]; exact sup_eq_right.mpr h)
    refine ⟨x.1+y.1+u+v+w,by omega,by omega,fun m hm hy => ?_⟩
    exact (f _ (by omega) m hm).mpr (((t _ (by omega) m hm).mpr ((g _ (by omega) m hm).mp hy)).1)

noncomputable def iso : Limit N.R ≃o L := by
  let F : Limit N.R → L := Quotient.lift N.value (fun x y h =>
    le_antisymm ((N.order x y).mp h.1) ((N.order y x).mp h.2))
  have inj : Function.Injective F := by
    intro x y
    induction x,y using Quotient.inductionOn₂ with
    | _ a b =>
      intro e
      change N.value a = N.value b at e
      exact Quotient.sound ⟨(N.order a b).mpr e.le,(N.order b a).mpr e.ge⟩
  have onto : Function.Surjective F := by
    intro z
    obtain ⟨a,rfl⟩ := N.onto z
    have ha : Small (N.atStage a) [a] := single (by simp [atStage])
    let s := ofWord _ _ ha
    refine ⟨cell (R := N.R) ⟨a,s⟩,?_⟩
    change N.eval s.rep = N.val a
    have e : N.eval s.rep = N.eval [a] := le_antisymm
      (N.reflect s.small ha ((le_iff _ _).mp (of_rep s).le))
      (N.reflect ha s.small ((le_iff _ _).mp (of_rep s).ge))
    simpa [eval] using e
  refine ⟨Equiv.ofBijective F ⟨inj,onto⟩,?_⟩
  intro x y
  exact Quotient.inductionOn₂ x y fun a b => (N.order a b).symm

end Names
end LIS.Guess
