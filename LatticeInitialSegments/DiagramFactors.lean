module
public import LatticeInitialSegments.FixedDiagram
public import LatticeInitialSegments.DiagramTrace

/-! A factor between saved routes is allowed to be partial. One can
insert a growing frame without first proving that it will be total.
Survival will supply unboundedness on the true path. -/
@[expose] public section
namespace LIS.Full.Diagram
open Guess Machine
set_option synthInstance.maxSize 2048

def Factors (p : Publication) (o v : Node) (r s : Route) : Prop :=
  ∃ (h : o <+: v) (m : RowLog), m.Laws (Switch.space v) (Switch.space o) (Stage.transition h) ∧
    ∀ ⦃x y⦄, (Switch.space v).Legal x → (p.parent s).Maps x y →
      ∃ z, m.Maps x z ∧ (p.parent r).Maps z y

def Joined (p : Publication) (b : Book) :=
  ∀ i < b.1.length, Factors p ((bits b.1).take i) ((bits b.1).take (i+1))
    (route b i) (route b (i+1))

variable {p : Publication} {b : Book} {gen : Switch.Description → Program}
  {o v : Node} {r s : Route} {f : Frame} {x : Word} {j : Bool}

theorem Factors.frame (h : o <+: v)
    (g : (p.frame f).Laws (Switch.space v) (Switch.space o) (Stage.transition h)) :
    Factors p o v r (push r f) := by
  refine ⟨h,p.frame f,g,fun _ _ hx seen => ?_⟩
  exact (RowLog.maps_comp g hx).mp seen

/-- Further restriction in the same lattice may refer to a live writer.
The finite laws on its current and future publications suffice. -/
theorem Factors.extend (g : Factors p o v r s)
    (good : (p.frame f).Laws (Switch.space v) (Switch.space v) (Map.ident _)) :
    Factors p o v r (push s f) := by
  obtain ⟨h,m,laws,factor⟩ := g
  refine ⟨h,m.comp (p.frame f),?_,fun x y hx seen => ?_⟩
  · exact laws.comp good
  obtain ⟨w,a,c⟩ := (RowLog.maps_comp good hx).mp seen
  obtain ⟨z,d,e⟩ := factor (a.legal good hx) c
  exact ⟨z,(RowLog.maps_comp good hx).mpr ⟨w,a,d⟩,e⟩

theorem Joined.extend (g : Joined p b)
    (good : (p.frame f).Laws (Switch.space (bits b.1)) (Switch.space (bits b.1)) (Map.ident _)) :
    Joined p (b.1,push b.2 f) := by
  intro i hi
  have lt : i < b.1.length := hi
  have h := g i lt
  have old : route (b.1,push b.2 f) i = route b i := by simp [route,lt]
  rw [old]
  rcases (Nat.succ_le_of_lt lt).eq_or_lt with eq|small
  · rw [bits_last b eq.ge,route_last b eq.ge] at h
    rw [route_last (b.1,push b.2 f) eq.ge,bits_last b eq.ge]
    exact h.extend good
  · have keep : route (b.1,push b.2 f) (i+1) = route b (i+1) := by simp [route,small]
    rw [keep]
    exact h

private theorem cut_eq {i n : ℕ} (le : i ≤ n) (b : Book) :
    (bits (cut b n).1).take i = (bits b.1).take i ∧ route (cut b n) i = route b i := by
  refine ⟨by simp [cut,bits,List.map_take,List.take_take,min_eq_left le],?_⟩
  rcases le.eq_or_lt with rfl|lt
  · exact route_last _ (List.length_take_le _ _)
  by_cases hi : i < b.1.length
  · simp [cut,route,List.getElem?_take_of_lt lt,hi]
  · rw [route_last _ ((List.take_prefix _ _).length_le.trans (le_of_not_gt hi))]
    simp [cut,route,List.getElem?_eq_none (le_of_not_gt hi),
      List.getElem?_eq_none ((le_of_not_gt hi).trans le)]

theorem Joined.cut (h : Joined p b) (n : ℕ) : Joined p (Diagram.cut b n) := by
  intro i lt
  change i < (b.1.take n).length at lt
  have le := lt.trans_le (List.length_take_le _ _)
  rw [(cut_eq le.le b).1,(cut_eq le b).1,(cut_eq le.le b).2,(cut_eq le b).2]
  exact h i (lt.trans_le (List.take_prefix _ _).length_le)

theorem Joined.attach (h : Joined p b) (compiler : Switch.Compiles gen)
    (hx : (Switch.space (bits b.1)).Legal x) : Joined p (Diagram.attach gen b j x) := by
  intro i lt
  have le : i ≤ b.1.length := by simpa [Diagram.attach,Nat.lt_succ_iff] using lt
  have eq : bits (Diagram.attach gen b j x).1 = bits b.1 ++ [j] := by simp [bits,Diagram.attach]
  have small : i ≤ (bits b.1).length := by simpa [bits] using le
  rw [route_attach _ _ _ le,eq,List.take_append_of_le_length small]
  rcases le.eq_or_lt with same|less
  · have bound : (Diagram.attach gen b j x).1.length ≤ i+1 := by simp [Diagram.attach,same]
    rw [route_last b same.ge,route_last _ bound,bits_last b same.ge,
      List.take_of_length_le (by simp [bits,same])]
    exact Factors.frame (p := p) (r := b.2) (List.prefix_append (bits b.1) [j])
      (f := fixed (gen ((bits b.1,j),x))) (Fixed.laws (compiler (bits b.1,j) x hx))
  · rw [route_attach _ _ _ less,List.take_append_of_le_length
      (show i+1 ≤ (bits b.1).length by simpa [bits] using Nat.succ_le_of_lt less)]
    exact h i less

theorem Joined.change {a : Decision} {phase : Bool} (h : Joined p b)
    (compiler : Switch.Compiles gen) (hx : (Switch.space ((bits b.1).take a.1)).Legal x) :
    Joined p (Diagram.change gen phase b a x) := by
  unfold Diagram.change
  cases resumeHere phase b a with
  | true => exact h
  | false =>
    have eq : bits (Diagram.cut b a.1).1 = (bits b.1).take a.1 := by
      simp [Diagram.cut,bits,List.map_take]
    have g := (h.cut a.1).attach (j := (edge (bits b.1) a).2) compiler (x := x)
      (by rw [eq]; exact hx)
    rw [Diagram.attach,eq] at g
    exact g

theorem Finished.joined {q other : Policy} {hp : Computable₂ q} {R : Test}
    {job : Job} {t u family : ℕ} (h : Finished R gen hp other job t u family)
    (compiler : Switch.Compiles gen) (old : Joined (publication hp) job.2.2) :
    Joined (publication hp) (returned gen (top (history q u))).2.2 := by
  obtain ⟨a,x,eq,hx,_⟩ := h.saved
  rw [eq]
  exact old.change (a := a) compiler hx

/-- Once the youngest route has an image, every saved older route
already has a legal preimage for it. No unboundedness is needed. -/
theorem Joined.relocate {y w : Word} (h : Joined p b) (old : Aligned p b w)
    (hx : (Switch.space (bits b.1)).Legal x) (seen : (p.parent b.2).Maps x y) :
    Aligned p b y := by
  suffices ∀ n i, b.1.length ≤ i+n → ∃ z, (Switch.space ((bits b.1).take i)).Legal z ∧
      (p.parent (route b i)).Maps z y from
    fun i => ⟨⟨(old i).1.1,this b.1.length i (Nat.le_add_left _ _)⟩,(old i).2⟩
  intro n
  induction n with
  | zero =>
    intro i le
    change b.1.length ≤ i at le
    rw [bits_last _ le,route_last _ le]
    exact ⟨x,hx,seen⟩
  | succ n ih =>
    intro i le
    by_cases lt : i < b.1.length
    · obtain ⟨_,m,laws,via⟩ := h i lt
      obtain ⟨u,hu,image⟩ := ih (i+1) (by omega)
      obtain ⟨z,inner,outer⟩ := via hu image
      exact ⟨z,inner.legal laws hu,outer⟩
    · rw [bits_last _ (le_of_not_gt lt),route_last _ (le_of_not_gt lt)]
      exact ⟨x,hx,seen⟩

/-- Installing either kind of frame at the current commitment preserves
the saved writer suffixes. A growing frame only needs a published
preimage and the finite tree laws. -/
theorem Aligned.extend {w : Word} (old : Aligned p b w)
    (good : (p.frame f).Laws (Switch.space (bits b.1)) (Switch.space (bits b.1)) (Map.ident _))
    (hx : (Switch.space (bits b.1)).Legal x) (seen : (p.parent (push b.2 f)).Maps x w) :
    Aligned p (b.1,push b.2 f) w := by
  have before (i : ℕ) (lt : i < b.1.length) : route (b.1,push b.2 f) i = route b i := by
    simp [route,lt]
  have after (i : ℕ) (le : b.1.length ≤ i) : route (b.1,push b.2 f) i = push b.2 f :=
    route_last (b.1,push b.2 f) le
  have sub : Repair.active b.2 <:+ Repair.active (push b.2 f) := by
    rcases f with ⟨i,_|c⟩
    · exact ⟨[i],rfl⟩
    · exact List.suffix_refl _
  intro i
  by_cases lt : i < b.1.length
  · rw [before i lt]
    refine ⟨(old i).1,fun j le => ?_⟩
    rw [before _ (le.trans_lt lt)]
    exact (old i).2 j le
  · have le := le_of_not_gt lt
    have l := (old i).1.1
    rw [bits_last _ le,route_last _ le] at l
    obtain ⟨_,laws⟩ := l
    rw [after i le,bits_last b le]
    refine ⟨⟨⟨_,laws.comp good⟩,x,hx,seen⟩,fun j _ => ?_⟩
    by_cases hj : j < b.1.length
    · rw [before j hj]
      exact (old.suffix j).trans sub
    · rw [after _ (le_of_not_gt hj)]

theorem Chain.joined (h : Chain gen b) (compiler : Switch.Compiles gen) (p : Publication) :
    Joined p b := by
  induction h with
  | start => exact fun i hi => (Nat.not_lt_zero i hi).elim
  | push _ _ hx ih => exact ih.attach compiler hx

theorem Trace.factors {q : Policy} {hp : Computable₂ q} {R : Test} (T : Trace R hp)
    (join : ∀ s, Joined (publication hp) (T.book s)) (n : ℕ) :
    Factors (publication hp) (path R n) (path R (n+1)) (T.survivor n) (T.survivor (n+1)) := by
  obtain ⟨k,a⟩ := T.stable n
  obtain ⟨l,b⟩ := T.stable (n+1)
  obtain ⟨lt,left,r⟩ := a (max k l) (le_max_left _ _)
  obtain ⟨_,right,s⟩ := b (max k l) (le_max_right _ _)
  rw [← left,← right,← r,← s]
  exact join _ _ lt

end LIS.Full.Diagram
