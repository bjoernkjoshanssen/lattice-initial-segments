module
public import LatticeInitialSegments.Interpolation
public import Mathlib.Data.Fintype.Prod

/-! One simultaneous finite stage of the lattice-table construction. -/
@[expose] public section
namespace LIS.Table
variable {L A B C : Type} [Lattice L] [BoundedOrder L]
  {S : Table L A} {T : Table L B} {U : Table L C}

/-- T3 with fixed length and order of the four edges. -/
def Emb.MeetStep (i : Emb S T) : Prop :=
  ∀ (x y : L) (u v : A), S.rel (x ⊓ y) u v →
    ∃ r s t, T.rel x (i.fn u) r ∧ T.rel y r s ∧ T.rel x s t ∧ T.rel y t (i.fn v)

/-- T4 with three alternating embeddings. -/
def Emb.HomStep (i : Emb S T) : Prop :=
  ∀ p q u v : A, (∀ k, S.rel k p q → S.rel k u v) →
    ∃ f g h : Emb S T, f.fn p = i.fn u ∧ f.fn q = g.fn q ∧
      g.fn p = h.fn p ∧ h.fn q = i.fn v

private abbrev Request (L A : Type) := (L × L × A × A) ⊕ (A × A × A × A)

private def Solved (i : Emb S T) : Request L A → Prop
  | .inl (x,y,u,v) => S.rel (x ⊓ y) u v →
      ∃ r s t, T.rel x (i.fn u) r ∧ T.rel y r s ∧ T.rel x s t ∧ T.rel y t (i.fn v)
  | .inr (p,q,u,v) => (∀ k, S.rel k p q → S.rel k u v) →
      ∃ f g h : Emb S T, f.fn p = i.fn u ∧ f.fn q = g.fn q ∧
        g.fn p = h.fn p ∧ h.fn q = i.fn v

private theorem persist (j : Emb T U) (i : Emb S T) (r : Request L A)
    (e : Solved i r) : Solved (j.comp i) r := by
  rcases r with ⟨x,y,u,v⟩|⟨p,q,u,v⟩
  · intro h
    obtain ⟨a,b,c,w,d,f,g⟩ := e h
    exact ⟨j.fn a,j.fn b,j.fn c,(j.exact_rel _ _ _).mpr w,(j.exact_rel _ _ _).mpr d,
      (j.exact_rel _ _ _).mpr f,(j.exact_rel _ _ _).mpr g⟩
  · intro h
    obtain ⟨a,b,c,w,d,f,g⟩ := e h
    exact ⟨j.comp a,j.comp b,j.comp c,congrArg j.fn w,congrArg j.fn d,
      congrArg j.fn f,congrArg j.fn g⟩

private theorem solveList [Finite A] (S : Table L A) (rs : List (Request L A)) :
    ∃ (B : Type) (_ : Finite B) (T : Table L B) (i : Emb S T), ∀ r ∈ rs, Solved i r := by
  induction rs with
  | nil => exact ⟨A,inferInstance,S,⟨id,Function.injective_id,fun _ _ _ => Iff.rfl⟩,by simp⟩
  | cons r rs ih =>
    obtain ⟨B,hB,T,i,old⟩ := ih
    suffices ∃ (C : Type) (_ : Finite C) (U : Table L C) (j : Emb T U),
        Solved (j.comp i) r by
      obtain ⟨C,hC,U,j,new⟩ := this
      refine ⟨C,hC,U,j.comp i,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|mem
      · exact new
      · exact persist j i z (old z mem)
    let ident : Emb T T := ⟨id,Function.injective_id,fun _ _ _ => Iff.rfl⟩
    rcases r with ⟨x,y,u,v⟩|⟨p,q,u,v⟩
    · by_cases e : S.rel (x ⊓ y) u v
      · obtain ⟨C,hC,U,j,a,b,c,w⟩ := T.meetExtension x y (i.fn u) (i.fn v)
          ((i.exact_rel _ _ _).mpr e)
        exact ⟨C,hC,U,j,fun _ => ⟨a,b,c,w⟩⟩
      · exact ⟨B,hB,T,ident,fun h => (e h).elim⟩
    · by_cases e : ∀ k, S.rel k p q → S.rel k u v
      · obtain ⟨C,hC,U,j,f,g,h,w⟩ := T.homExtension S p q (i.fn u) (i.fn v)
          (fun k d => (i.exact_rel _ _ _).mpr (e k d))
        exact ⟨C,hC,U,j,fun _ => ⟨f,g,h,w⟩⟩
      · exact ⟨B,hB,T,ident,fun h => (e h).elim⟩

/-- All interpolation requests from S are solved in one finite extension. -/
theorem interpolation [Finite A] [Finite L] (S : Table L A) :
    ∃ (B : Type) (_ : Finite B) (T : Table L B) (i : Emb S T),
      i.MeetStep ∧ i.HomStep := by
  classical
  let _ := Fintype.ofFinite L
  let _ := Fintype.ofFinite A
  obtain ⟨B,hB,T,i,e⟩ := S.solveList (Finset.univ (α := Request L A)).toList
  exact ⟨B,hB,T,i,fun x y u v => e (.inl (x,y,u,v)) (by simp),
    fun p q u v => e (.inr (p,q,u,v)) (by simp)⟩

/-- Combine interpolation and universality for an arbitrary prescribed
finite alphabet D. In particular the final table contains all pullbacks on D. -/
theorem finiteStage [Finite A] [Finite L] [Nontrivial L] (S : Table L A)
    (D : Type) [Finite D] :
    ∃ (B : Type) (_ : Finite B) (T : Table L B) (i : Emb S T),
      i.MeetStep ∧ i.HomStep ∧ ∀ V : Table L D, Nonempty (Emb V T) := by
  obtain ⟨B,hB,T,i,m,h⟩ := S.interpolation
  obtain ⟨C,hC,U,⟨j⟩,e⟩ := T.universal D
  exact ⟨C,hC,U,j.comp i,fun x y u v => persist j i (.inl (x,y,u,v)) (m x y u v),
    fun p q u v => persist j i (.inr (p,q,u,v)) (h p q u v),e⟩

end LIS.Table
