module
public import LatticeInitialSegments.Stability

/-! Lemma 3.11. The finite tables have fixed interpolation patterns,
so the coordinates can all be interpolated in parallel. -/
@[expose] public section
namespace LIS.Code.Presentation
variable {L : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  {d : ℕ} (P : Presentation L d)

abbrev Letter (n : ℕ) := Fin (size (P.seq n))

def Fits (N : ℕ → ℕ) (w : Word) :=
  ∀ i < w.length, w.getD i 0 < size (P.seq (N i))

theorem fits_cons (N : ℕ → ℕ) (x : ℕ) (w : Word) :
    P.Fits N (x :: w) ↔ x < size (P.seq (N 0)) ∧ P.Fits (fun i => N (i+1)) w := by
  constructor
  · intro h
    exact ⟨h 0 (Nat.zero_lt_succ _),fun i hi => h (i+1) (Nat.succ_lt_succ hi)⟩
  · rintro ⟨h,g⟩ (_|i) hi
    · exact h
    · exact g i (Nat.lt_of_succ_lt_succ hi)

local notation "πₗ" => P.unionTable.project

theorem cons_eq (k : L) (x y : ℕ) (u v : Word) :
    πₗ k (x :: u) = πₗ k (y :: v) ↔ P.unionTable.rel k x y ∧ πₗ k u = πₗ k v := by
  simp only [Table.project,List.map_cons,List.cons.injEq,Table.rep_eq]

theorem stringMeet (N : ℕ → ℕ) {x y : Word} (hx : P.Fits N x) (hy : P.Fits N y)
    (k l : L) (e : πₗ (k ⊓ l) x = πₗ (k ⊓ l) y) :
    ∃ r s t, P.Fits (fun i => N i + 1) r ∧ P.Fits (fun i => N i + 1) s ∧
      P.Fits (fun i => N i + 1) t ∧ πₗ k x = πₗ k r ∧ πₗ l r = πₗ l s ∧
      πₗ k s = πₗ k t ∧ πₗ l t = πₗ l y := by
  induction x generalizing N y with
  | nil =>
    have len := ((P.unionTable.project_eq _ _ _).mp e).1
    have : y = [] := List.length_eq_zero_iff.mp len.symm
    subst y
    exact ⟨[],[],[],by simp [Fits],by simp [Fits],by simp [Fits],rfl,rfl,rfl,rfl⟩
  | cons a x ih =>
    cases y with
    | nil => simp [Table.project] at e
    | cons b y =>
      obtain ⟨ha,hx⟩ := (P.fits_cons _ _ _).mp hx
      obtain ⟨hb,hy⟩ := (P.fits_cons _ _ _).mp hy
      obtain ⟨head,tail⟩ := (P.cons_eq _ _ _ _ _).mp e
      obtain ⟨r,s,t,hr,hs,ht,u,v,w,z⟩ := ih _ hx hy tail
      obtain ⟨A,B,C,f,g,h,j⟩ := (P.interpolates (N 0)).1 k l ⟨a,ha⟩ ⟨b,hb⟩
        ((P.agrees_iff ha hb _).mp head)
      have lift := (P.intoUnion (N 0+1)).exact_rel
      exact ⟨A.val :: r,B.val :: s,C.val :: t,
        (P.fits_cons _ _ _).mpr ⟨A.isLt,hr⟩,(P.fits_cons _ _ _).mpr ⟨B.isLt,hs⟩,
        (P.fits_cons _ _ _).mpr ⟨C.isLt,ht⟩,
        (P.cons_eq _ _ _ _ _).mpr ⟨(lift k ((P.inc (N 0)).fn ⟨a,ha⟩) A).mpr f,u⟩,
        (P.cons_eq _ _ _ _ _).mpr ⟨(lift l A B).mpr g,v⟩,
        (P.cons_eq _ _ _ _ _).mpr ⟨(lift k B C).mpr h,w⟩,
        (P.cons_eq _ _ _ _ _).mpr ⟨(lift l C ((P.inc (N 0)).fn ⟨b,hb⟩)).mpr j,z⟩⟩

def Block (n : ℕ) (N : ℕ → ℕ) (m : ℕ) (f : P.Letter n → Word) :=
  (∀ a, (f a).length = m ∧ P.Fits N (f a)) ∧
  ∀ (k : L) (a b : P.Letter n), P.unionTable.rel k a.val b.val → πₗ k (f a) = πₗ k (f b)

private theorem block_cons {n m : ℕ} {N : ℕ → ℕ} (le : n ≤ N 0)
    (F : (P.stage (N 0)).Emb (P.stage (N 0+1))) {f : P.Letter n → Word}
    (h : P.Block n (fun i => N (i+1)+1) m f) :
    P.Block n (fun i => N i+1) (m+1)
      (fun a => (F.fn (Fin.castLE (P.grows le) a)).val :: f a) := by
  refine ⟨fun a => ⟨congrArg Nat.succ (h.1 a).1,
    (P.fits_cons _ _ _).mpr ⟨Fin.isLt _,(h.1 a).2⟩⟩,?_⟩
  intro k a b e
  let j := Fin.castLE (P.grows le)
  exact (P.cons_eq _ _ _ _ _).mpr ⟨((P.intoUnion _).exact_rel k (F.fn (j a)) (F.fn (j b))).mpr
    ((F.exact_rel _ _ _).mpr (((P.intoUnion _).exact_rel k (j a) (j b)).mp e)),h.2 k a b e⟩

/-- Three alternating maps. A final constant map at y gives the fourth edge. -/
theorem stringHom (N : ℕ → ℕ) {n : ℕ} (p q : P.Letter n) {x y : Word}
    (hx : P.Fits N x) (hy : P.Fits N y) (le : ∀ i < x.length, n ≤ N i)
    (e : ∀ k, P.unionTable.rel k p.val q.val → πₗ k x = πₗ k y) :
    ∃ f g h, P.Block n (fun i => N i+1) x.length f ∧
      P.Block n (fun i => N i+1) x.length g ∧ P.Block n (fun i => N i+1) x.length h ∧
      f p = x ∧ f q = g q ∧ g p = h p ∧ h q = y := by
  induction x generalizing N y with
  | nil =>
    have eq := e ⊥ (P.unionTable.laws.zero _ _)
    have : y = [] := List.length_eq_zero_iff.mp ((P.unionTable.project_eq _ _ _).mp eq).1.symm
    subst y
    have b : P.Block n (fun i => N i+1) 0 (fun _ => []) := by simp [Block,Fits]
    exact ⟨_,_,_,b,b,b,rfl,rfl,rfl,rfl⟩
  | cons a x ih =>
    cases y with
    | nil => have := e ⊥ (P.unionTable.laws.zero _ _); simp [Table.project] at this
    | cons b y =>
      obtain ⟨ha,hx⟩ := (P.fits_cons _ _ _).mp hx
      obtain ⟨hb,hy⟩ := (P.fits_cons _ _ _).mp hy
      have parts := fun k hk => (P.cons_eq _ _ _ _ _).mp (e k hk)
      obtain ⟨f,g,h,hf,hg,hh,u,v,w,z⟩ := ih _ hx hy
        (fun i hi => le (i+1) (Nat.succ_lt_succ hi)) (fun k hk => (parts k hk).2)
      have l := le 0 (Nat.zero_lt_succ _)
      let j := Fin.castLE (P.grows l)
      obtain ⟨F,G,H,A,B,C,D⟩ := (P.interpolates (N 0)).2 (j p) (j q) ⟨a,ha⟩ ⟨b,hb⟩
        (fun k hk => (P.agrees_iff ha hb k).mp
          (parts k (((P.intoUnion _).exact_rel k (j p) (j q)).mpr hk)).1)
      exact ⟨_,_,_,P.block_cons l F hf,P.block_cons l G hg,P.block_cons l H hh,
        congrArg₂ List.cons (congrArg Fin.val A) u,congrArg₂ List.cons (congrArg Fin.val B) v,
        congrArg₂ List.cons (congrArg Fin.val C) w,congrArg₂ List.cons (congrArg Fin.val D) z⟩

end LIS.Code.Presentation
