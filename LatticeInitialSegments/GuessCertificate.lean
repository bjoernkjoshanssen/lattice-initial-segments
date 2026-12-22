module
public import LatticeInitialSegments.GuessLimit

/-! A finite certificate identifying a multiplication table with a guess
lattice. Coverage follows from closure under joins of singleton generators. -/
@[expose] public section
namespace LIS.Guess
open Stage Code

abbrev Data := ℕ × List Word
def row (f : List Word) (i : ℕ) := f.getD i []
def Same (o : Node) (x y : Word) := Below o x y ∧ Below o y x

def Valid (o : Node) (d : ℕ) (f : List Word) :=
  All (get d 0) (fun i => Small o (row f i)) ∧
  (All (get d 0) fun i => All (get d 0) fun j =>
    Same o (row f i) (row f j) → i = j) ∧
  (All (o.length+2) fun a => Ex (get d 0) fun i => Same o (row f i) [a]) ∧
  (get d 1 < get d 0 ∧ Same o (row f (get d 1)) []) ∧
  (get d 2 < get d 0 ∧ Same o (row f (get d 2)) [1]) ∧
  (All (get d 0) fun i => All (get d 0) fun j =>
    Code.sup d i j < get d 0 ∧
    Same o (row f (Code.sup d i j)) (row f i ++ row f j)) ∧
  (All (get d 0) fun i => All (get d 0) fun j =>
    Code.inf d i j < get d 0 ∧ All (get d 0) fun k =>
    (Below o (row f k) (row f (Code.inf d i j)) ↔
      Below o (row f k) (row f i) ∧ Below o (row f k) (row f j)))

theorem same_iff {o : Node} {x y : Word} (hx : Small o x) (hy : Small o y) :
    Same o x y ↔ ofWord o x hx = ofWord o y hy := by
  rw [le_antisymm_iff,le_iff,le_iff]
  rfl

theorem valid_exists (o : Node) : ∃ z : Data, Valid o z.1 z.2 := by
  obtain ⟨d,⟨P⟩⟩ := Code.present (Stage o)
  let f := List.ofFn fun i => (P.idx.symm i).rep
  have eq (i : Fin (get d 0)) : row f i = (P.idx.symm i).rep := by simp [row,f,List.getD,i.isLt]
  have sm (i : Fin (get d 0)) : Small o (row f i) := by rw [eq]; exact small _
  have val (i : Fin (get d 0)) : ofWord o _ (sm i) = P.idx.symm i := by
    simp [eq]
  refine ⟨(d,f),sm,?_,?_,?_,?_,?_,?_⟩
  · intro i j h
    have e := (same_iff (sm i) (sm j)).mp h
    rw [val,val] at e
    exact congrArg Fin.val (P.idx.symm.injective e)
  · intro a
    let x := ofWord o [a.val] (single a.isLt)
    exact ⟨P.idx x,(same_iff (sm _) (single a.isLt)).mpr ((val _).trans (P.idx.symm_apply_apply x))⟩
  · change get d 1 < get d 0 ∧ Same o (row f (get d 1)) []
    rw [P.bot]
    exact ⟨Fin.isLt _,(same_iff (sm _) (by simp [Small])).mpr
      ((val _).trans (P.idx.symm_apply_apply ⊥))⟩
  · change get d 2 < get d 0 ∧ Same o (row f (get d 2)) [1]
    rw [P.top]
    exact ⟨Fin.isLt _,(same_iff (sm _) (by simp [Small])).mpr
      ((val _).trans (P.idx.symm_apply_apply ⊤))⟩
  · intro i j
    have e : Code.sup d i j = P.idx (P.idx.symm i ⊔ P.idx.symm j) := by
      simpa using P.join (P.idx.symm i) (P.idx.symm j)
    rw [e]
    refine ⟨Fin.isLt _,(same_iff (sm _) (small_append (sm i) (sm j))).mpr ?_⟩
    rw [word_join (sm i) (sm j),val,val,val,P.idx.symm_apply_apply]
  · intro i j
    have e : Code.inf d i j = P.idx (P.idx.symm i ⊓ P.idx.symm j) := by
      simpa using P.meet (P.idx.symm i) (P.idx.symm j)
    rw [e]
    refine ⟨Fin.isLt _,fun k => ?_⟩
    dsimp only
    erw [← le_iff (sm k) (sm (P.idx (P.idx.symm i ⊓ P.idx.symm j))),← le_iff (sm k) (sm i),← le_iff (sm k) (sm j),
      val,val,val,val,P.idx.symm_apply_apply,le_inf_iff]

variable {o : Node} {d : ℕ} {f : List Word}

theorem realize (h : Valid o d f) :
    ∃ P : Presentation (Stage o) d, ∀ i : Fin (get d 0),
      ∃ hx : Small o (row f i), ofWord o _ hx = P.idx.symm i := by
  obtain ⟨sm,inj,gen,⟨lb,bot⟩,⟨lt,top⟩,join,meet⟩ := h
  let F := fun i : Fin (get d 0) => ofWord o _ (sm i)
  have b : F ⟨_,lb⟩ = ⊥ := (same_iff (sm ⟨_,lb⟩) (by simp [Small])).mp bot
  have t : F ⟨_,lt⟩ = ⊤ := (same_iff (sm ⟨_,lt⟩) (by simp [Small])).mp top
  have add (i j) : F ⟨_,(join i j).1⟩ = F i ⊔ F j :=
    ((same_iff (sm ⟨_,(join i j).1⟩) (small_append (sm i) (sm j))).mp
      (join i j).2).trans (word_join _ _)
  have cover (x : Word) (hx : Small o x) : ∃ i, F i = ofWord o x hx := by
    induction x with
    | nil => exact ⟨_,b⟩
    | cons a x ih =>
      have ha := hx a List.mem_cons_self
      have g : Small o x := fun k hk => hx _ (List.mem_cons_of_mem _ hk)
      obtain ⟨i,e⟩ := gen ⟨a,ha⟩
      obtain ⟨j,q⟩ := ih g
      exact ⟨_,(add i j).trans ((congrArg₂ (· ⊔ ·) ((same_iff (sm i) (single ha)).mp e) q).trans
        (word_join (single ha) g).symm)⟩
  have sur : Function.Surjective F := by
    intro x
    obtain ⟨i,e⟩ := cover x.rep x.small
    exact ⟨i,e.trans (of_rep x)⟩
  have one : Function.Injective F := fun i j e =>
    Fin.ext (inj i j ((same_iff (sm i) (sm j)).mpr e))
  let E := (Equiv.ofBijective F ⟨one,sur⟩).symm
  have num (i) {x} (e : F i = x) : i.val = E x := by
    subst x
    exact congrArg Fin.val (E.apply_symm_apply i).symm
  refine ⟨⟨E,num _ b,num _ t,?_,?_⟩,fun i => ⟨sm i,rfl⟩⟩
  · intro x y
    apply num ⟨_,(join (E x) (E y)).1⟩
    exact (add _ _).trans (congrArg₂ (· ⊔ ·) (E.symm_apply_apply x) (E.symm_apply_apply y))
  · intro x y
    apply num ⟨_,(meet (E x) (E y)).1⟩
    apply le_antisymm_iff.mpr
    have g (z : Stage o) : z ≤ F ⟨_,(meet (E x) (E y)).1⟩ ↔ z ≤ x ⊓ y := by
      have u := (meet (E x) (E y)).2 (E z)
      dsimp only at u
      erw [← le_iff (sm (E z)) (sm ⟨_,(meet (E x) (E y)).1⟩),
        ← le_iff (sm (E z)) (sm (E x)),← le_iff (sm (E z)) (sm (E y))] at u
      change E.symm (E z) ≤ F _ ↔ E.symm (E z) ≤ E.symm (E x) ∧ E.symm (E z) ≤ E.symm (E y) at u
      simpa only [Equiv.symm_apply_apply,le_inf_iff] using u
    exact ⟨(g _).mp le_rfl,(g _).mpr le_rfl⟩

end LIS.Guess
