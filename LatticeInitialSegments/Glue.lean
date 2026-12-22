module
public import LatticeInitialSegments.Universal

/-! Gluing finite tables. First allow a nontrivial top equivalence, then
identify top-equivalent points. The two attachment sites may coincide. -/
@[expose] public section
namespace LIS.Table
variable {L A B : Type} [Lattice L] [BoundedOrder L]

private theorem collapse [Finite A] (r : L → A → A → Prop)
    (eqv : ∀ k, Equivalence (r k)) (zero : ∀ x y, r ⊥ x y)
    (join : ∀ k l x y, r (k ⊔ l) x y ↔ r k x y ∧ r l x y) :
    ∃ (C : Type) (_ : Finite C) (U : Table L C) (f : A → C),
      Function.Surjective f ∧ ∀ k x y, U.rel k (f x) (f y) ↔ r k x y := by
  let s : Setoid A := ⟨r ⊤, eqv ⊤⟩
  let f : A → Quotient s := Quotient.mk s
  have full : Function.Surjective f := fun x => ⟨x.out, x.out_eq⟩
  have one (x y : Quotient s) : r ⊤ x.out y.out ↔ x = y := by
    constructor
    · intro h
      have e : f x.out = f y.out := Quotient.sound (s := s) h
      exact x.out_eq.symm.trans (e.trans y.out_eq)
    · rintro rfl
      exact (eqv _).refl _
  let U : Table L (Quotient s) :=
    ⟨fun k x y => r k x.out y.out, {
      eqv := fun k => ⟨fun _ => (eqv k).refl _, fun h => (eqv k).symm h,
        fun h g => (eqv k).trans h g⟩
      zero := fun _ _ => zero _ _
      one := one
      join := fun _ _ _ _ => join _ _ _ _ }⟩
  refine ⟨_, Finite.of_surjective f full, U, f, full, ?_⟩
  intro k x y
  have h (a : A) : r k (f a).out a := by
    have ht : r ⊤ (f a).out a := Quotient.exact (s := s) (f a).out_eq
    exact ((join k ⊤ _ _).mp (by simpa using ht)).1
  have E := eqv k
  exact ⟨fun g => E.trans (E.symm (h x)) (E.trans g (h y)),
    fun g => E.trans (h x) (E.trans g (E.symm (h y)))⟩

variable (S : Table L A) (T : Table L B)

private def unionRel (c : L → A → B → Prop) (k : L) : A ⊕ B → A ⊕ B → Prop
  | .inl x, .inl y => S.rel k x y
  | .inr x, .inr y => T.rel k x y
  | .inl x, .inr y => c k x y
  | .inr y, .inl x => c k x y

private theorem amalgam [Finite A] [Finite B] (c : L → A → B → Prop)
    (zero : ∀ x y, c ⊥ x y)
    (join : ∀ k l x y, c (k ⊔ l) x y ↔ c k x y ∧ c l x y)
    (moveA : ∀ k x y z, S.rel k x y → c k y z → c k x z)
    (moveB : ∀ k x y z, T.rel k x y → c k z y → c k z x)
    (backA : ∀ k x y z, c k x z → c k y z → S.rel k x y)
    (backB : ∀ k x y z, c k z x → c k z y → T.rel k x y) :
    ∃ (C : Type) (_ : Finite C) (U : Table L C) (i : Emb S U) (j : Emb T U),
      (∀ z, (∃ x, i.fn x = z) ∨ (∃ y, j.fn y = z)) ∧
      ∀ k x y, U.rel k (i.fn x) (j.fn y) ↔ c k x y := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  have E (k : L) : Equivalence (unionRel S T c k) := by
    have a := S.laws.eqv k
    have b := T.laws.eqv k
    constructor
    · rintro (x|x)
      · exact a.refl x
      · exact b.refl x
    · rintro (x|x) (y|y) h
      · exact a.symm h
      · exact h
      · exact h
      · exact b.symm h
    · rintro (x|x) (y|y) (z|z) h g <;> simp only [unionRel] at *
      · exact a.trans h g
      · exact moveA _ _ _ _ h g
      · exact backA _ _ _ _ h g
      · exact moveB _ _ _ _ (b.symm g) h
      · exact moveA _ _ _ _ (a.symm g) h
      · exact backB _ _ _ _ h g
      · exact moveB _ _ _ _ h g
      · exact b.trans h g
  obtain ⟨C,hC,U,f,full,e⟩ := collapse (unionRel S T c) E
    (by rintro (x|x) (y|y) <;> simp [unionRel,zero,S.laws.zero,T.laws.zero])
    (by rintro k l (x|x) (y|y) <;> simp [unionRel,join,S.laws.join,T.laws.join])
  refine ⟨C,hC,U,⟨fun x => f (.inl x),?_,fun _ _ _ => e _ _ _⟩,
    ⟨fun x => f (.inr x),?_,fun _ _ _ => e _ _ _⟩,?_,fun _ _ _ => e _ _ _⟩
  · intro x y h
    exact (S.laws.one x y).mp ((e ⊤ (.inl x) (.inl y)).mp ((U.laws.one _ _).mpr h))
  · intro x y h
    exact (T.laws.one x y).mp ((e ⊤ (.inr x) (.inr y)).mp ((U.laws.one _ _).mpr h))
  · intro z
    obtain ⟨x|y,rfl⟩ := full z
    · exact .inl ⟨x,rfl⟩
    · exact .inr ⟨y,rfl⟩

/-- Glue along sites (u i, p i) at all labels below d i. The overlap
condition prevents new identifications within either table. The switching
condition lets two witnesses for different labels use a common site. -/
theorem glue [Finite A] [Finite B] {I : Type} [Nonempty I]
    (u : I → A) (p : I → B) (d : I → L)
    (overlap : ∀ k i j, k ≤ d i → k ≤ d j →
      (S.rel k (u i) (u j) ↔ T.rel k (p i) (p j)))
    (switch : ∀ k l i j x, k ≤ d i → l ≤ d j → S.rel k x (u i) → S.rel l x (u j) →
      (k ≤ d j ∧ T.rel k (p i) (p j)) ∨ (l ≤ d i ∧ T.rel l (p j) (p i))) :
    ∃ (C : Type) (_ : Finite C) (U : Table L C) (a : Emb S U) (b : Emb T U),
      (∀ z, (∃ x, a.fn x = z) ∨ (∃ y, b.fn y = z)) ∧
      ∀ k x y, U.rel k (a.fn x) (b.fn y) ↔
        ∃ i, k ≤ d i ∧ S.rel k x (u i) ∧ T.rel k y (p i) := by
  let W := fun k x y i => k ≤ d i ∧ S.rel k x (u i) ∧ T.rel k y (p i)
  have changeSite {k x y i j} (h : W k x y i) (g : k ≤ d j ∧ T.rel k (p i) (p j)) :
      W k x y j :=
    ⟨g.1, (S.laws.eqv k).trans h.2.1 ((overlap k i j h.1 g.1).mpr g.2),
      (T.laws.eqv k).trans h.2.2 g.2⟩
  have combine {k l x y i} (h : W k x y i) (g : W l x y i) : W (k ⊔ l) x y i :=
    ⟨sup_le h.1 g.1, (S.laws.join _ _ _ _).mpr ⟨h.2.1,g.2.1⟩,
      (T.laws.join _ _ _ _).mpr ⟨h.2.2,g.2.2⟩⟩
  apply S.amalgam T (fun k x y => ∃ i, W k x y i)
  · intro x y
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨i,bot_le,S.laws.zero _ _,T.laws.zero _ _⟩
  · intro k l x y
    constructor
    · rintro ⟨i,h,a,b⟩
      exact ⟨⟨i,le_sup_left.trans h,S.antitone le_sup_left a,T.antitone le_sup_left b⟩,
        ⟨i,le_sup_right.trans h,S.antitone le_sup_right a,T.antitone le_sup_right b⟩⟩
    · rintro ⟨⟨i,h⟩,⟨j,g⟩⟩
      rcases switch k l i j x h.1 g.1 h.2.1 g.2.1 with e|e
      · exact ⟨j,combine (changeSite h e) g⟩
      · exact ⟨i,combine h (changeSite g e)⟩
  · rintro k x y z h ⟨i,g,a,b⟩
    exact ⟨i,g,(S.laws.eqv k).trans h a,b⟩
  · rintro k x y z h ⟨i,g,a,b⟩
    exact ⟨i,g,a,(T.laws.eqv k).trans h b⟩
  · rintro k x y z ⟨i,h,a,b⟩ ⟨j,g,c,e⟩
    have s := S.laws.eqv k
    have t := T.laws.eqv k
    exact s.trans a (s.trans ((overlap k i j h g).mpr (t.trans (t.symm b) e)) (s.symm c))
  · rintro k x y z ⟨i,h,a,b⟩ ⟨j,g,c,e⟩
    have s := S.laws.eqv k
    have t := T.laws.eqv k
    exact t.trans b (t.trans ((overlap k i j h g).mp (s.trans (s.symm a) c)) (t.symm e))

theorem attach [Finite A] [Finite B] (u : A) (p : B) (d : L) :
    ∃ (C : Type) (_ : Finite C) (U : Table L C) (a : Emb S U) (b : Emb T U),
      (∀ z, (∃ x, a.fn x = z) ∨ (∃ y, b.fn y = z)) ∧
      ∀ k x y, U.rel k (a.fn x) (b.fn y) ↔
        k ≤ d ∧ S.rel k x u ∧ T.rel k y p := by
  obtain ⟨C,h,U,a,b,cover,e⟩ := S.glue T (fun _ : Unit => u) (fun _ => p) (fun _ => d)
    (fun k _ _ _ _ => iff_of_true ((S.laws.eqv k).refl u) ((T.laws.eqv k).refl p))
    (fun k _ _ _ _ h _ _ _ => .inl ⟨h,(T.laws.eqv k).refl p⟩)
  exact ⟨C,h,U,a,b,cover,fun k x y => (e k x y).trans
    ⟨fun ⟨_,g⟩ => g,fun g => ⟨(),g⟩⟩⟩

end LIS.Table
