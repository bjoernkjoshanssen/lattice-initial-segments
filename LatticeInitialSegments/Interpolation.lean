module
public import LatticeInitialSegments.Glue

/-! Finite interpolation for a fixed lattice. The two patterns in
Kjos-Hanssen and Shore, arXiv:1408.3147, Propositions 5.5 and 5.6, are
instances of the same four-edge construction. -/
@[expose] public section
namespace LIS.Table
variable {L A B : Type} [Lattice L] [BoundedOrder L]

/-- Attach two outer copies of T and then a middle copy with the opposite
orientation. The only compatibility needed is at labels below both a and b. -/
theorem bridge [Finite A] [Finite B] (S : Table L A) (T : Table L B)
    (u v : A) (p q : B) (a b : L)
    (compat : ∀ k, k ≤ a → k ≤ b → T.rel k p q → S.rel k u v) :
    ∃ (C : Type) (_ : Finite C) (U : Table L C) (i : Emb S U) (f g h : Emb T U),
      U.rel b (i.fn u) (f.fn p) ∧ U.rel a (f.fn q) (g.fn q) ∧
      U.rel b (g.fn p) (h.fn p) ∧ U.rel a (h.fn q) (i.fn v) := by
  obtain ⟨D,hD,V,j,F,coverF,eF⟩ := S.attach T u p b
  obtain ⟨E,hE,W,m,H,coverH,eH⟩ := V.attach T (j.fn v) q a
  let r := m.fn (F.fn q)
  let s := H.fn p
  have cross (k : L) (ka : k ≤ a) (kb : k ≤ b) :
      W.rel k r s ↔ T.rel k q p := by
    have t := T.laws.eqv k
    have w := V.laws.eqv k
    rw [show r = m.fn (F.fn q) from rfl, show s = H.fn p from rfl,eH]
    constructor
    · exact fun e => t.symm e.2.2
    · intro e
      exact ⟨ka,w.symm ((eF _ _ _).mpr
        ⟨kb,(S.laws.eqv k).symm (compat k ka kb (t.symm e)),e⟩),t.symm e⟩
  -- An old point or a point of the right copy reaches r through the
  -- left attachment. A point of the left copy reaches s through the right.
  have swapSite (k l : L) (x : E) (xr : W.rel k x r) (xs : W.rel l x s) :
      (k ≤ b ∧ T.rel k q p) ∨ (l ≤ a ∧ T.rel l p q) := by
    have fromOld (y : A) (e : V.rel k (j.fn y) (F.fn q)) : k ≤ b ∧ T.rel k q p :=
      let h := (eF k y q).mp e
      ⟨h.1,h.2.2⟩
    rcases coverH x with ⟨z,rfl⟩|⟨z,rfl⟩
    · rcases coverF z with ⟨y,rfl⟩|⟨y,rfl⟩
      · exact .inl (fromOld y ((m.exact_rel _ _ _).mp xr))
      · have h := (eH l (F.fn y) p).mp xs
        exact .inr ⟨h.1,h.2.2⟩
    · have h := (eH k (F.fn q) z).mp ((W.laws.eqv k).symm xr)
      exact .inl (fromOld v ((V.laws.eqv k).symm h.2.1))
  let site : Bool → E := fun i => if i then s else r
  let tip : Bool → B := fun i => if i then p else q
  let level : Bool → L := fun i => if i then b else a
  have overlap : ∀ k i j, k ≤ level i → k ≤ level j →
      (W.rel k (site i) (site j) ↔ T.rel k (tip i) (tip j)) := by
    rintro k (_|_) (_|_) ki kj
    · exact iff_of_true ((W.laws.eqv k).refl _) ((T.laws.eqv k).refl _)
    · exact cross k ki kj
    · exact ⟨fun e => (T.laws.eqv k).symm ((cross k kj ki).mp ((W.laws.eqv k).symm e)),
        fun e => (W.laws.eqv k).symm ((cross k kj ki).mpr ((T.laws.eqv k).symm e))⟩
    · exact iff_of_true ((W.laws.eqv k).refl _) ((T.laws.eqv k).refl _)
  have switch : ∀ k l i j x, k ≤ level i → l ≤ level j →
      W.rel k x (site i) → W.rel l x (site j) →
      (k ≤ level j ∧ T.rel k (tip i) (tip j)) ∨ (l ≤ level i ∧ T.rel l (tip j) (tip i)) := by
    rintro k l (_|_) (_|_) x ki lj h g
    · exact .inl ⟨ki,(T.laws.eqv k).refl _⟩
    · exact swapSite k l x h g
    · exact (swapSite l k x g h).symm
    · exact .inl ⟨ki,(T.laws.eqv k).refl _⟩
  obtain ⟨C,hC,U,n,G,_,eG⟩ := W.glue T site tip level overlap switch
  refine ⟨C,hC,U,n.comp (m.comp j),n.comp (m.comp F),G,n.comp H,?_,?_,?_,?_⟩
  · exact (n.exact_rel _ _ _).mpr ((m.exact_rel _ _ _).mpr ((eF b u p).mpr
      ⟨le_rfl,(S.laws.eqv b).refl _,(T.laws.eqv b).refl _⟩))
  · exact (eG a r q).mpr ⟨false,le_rfl,(W.laws.eqv a).refl r,(T.laws.eqv a).refl q⟩
  · exact (U.laws.eqv b).symm ((eG b s p).mpr
      ⟨true,le_rfl,(W.laws.eqv b).refl s,(T.laws.eqv b).refl p⟩)
  · exact (U.laws.eqv a).symm ((n.exact_rel _ _ _).mpr ((eH a (j.fn v) q).mpr
      ⟨le_rfl,(V.laws.eqv a).refl _,(T.laws.eqv a).refl _⟩))

/-- Proposition 5.5, obtained by inserting three singletons. -/
theorem meetExtension [Finite A] (S : Table L A) (x y : L) (u v : A)
    (e : S.rel (x ⊓ y) u v) :
    ∃ (C : Type) (_ : Finite C) (U : Table L C) (i : Emb S U) (r s t : C),
      U.rel x (i.fn u) r ∧ U.rel y r s ∧ U.rel x s t ∧ U.rel y t (i.fn v) := by
  let T : Table L Unit := ⟨fun _ _ _ => True, {
    eqv := fun _ => ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
    zero := by simp
    one := by simp
    join := by simp }⟩
  obtain ⟨C,hC,U,i,f,g,h,w⟩ := S.bridge T u v () () y x
    (fun _ ky kx _ => S.antitone (le_inf kx ky) e)
  exact ⟨C,hC,U,i,f.fn (),g.fn (),h.fn (),w⟩

/-- Proposition 5.6 for one lattice. The three maps even reflect agreement.
The source table T can be smaller than the current table S. -/
theorem homExtension [Finite A] [Finite B] (S : Table L A) (T : Table L B)
    (p q : B) (u v : A) (e : ∀ k, T.rel k p q → S.rel k u v) :
    ∃ (C : Type) (_ : Finite C) (U : Table L C) (i : Emb S U) (f g h : Emb T U),
      f.fn p = i.fn u ∧ f.fn q = g.fn q ∧ g.fn p = h.fn p ∧ h.fn q = i.fn v := by
  obtain ⟨C,hC,U,i,f,g,h,w,x,y,z⟩ := S.bridge T u v p q ⊤ ⊤ (fun k _ _ => e k)
  exact ⟨C,hC,U,i,f,g,h,((U.laws.one _ _).mp w).symm,(U.laws.one _ _).mp x,
    (U.laws.one _ _).mp y,(U.laws.one _ _).mp z⟩

end LIS.Table
