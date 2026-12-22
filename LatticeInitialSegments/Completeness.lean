module
public import LatticeInitialSegments.Presentation

/-! Existence of a successful next-stage certificate. Only the mathematical
existence proof uses arbitrary numberings and permutations. -/
@[expose] public section
namespace LIS.Code

variable {L B : Type} [Lattice L] [BoundedOrder L] {d t u : ℕ}
  {P : Presentation L d} {U : Table L B}

/-- Any embedding can be made literal inclusion by permuting the target. -/
theorem extendNumbering [Finite B] (P : Presentation L d) {T : Table L (Fin (size t))}
    (i : T.Emb U) : ∃ u, ∃ r : Rep P U u, ∀ x, (r.num (i.fn x)).val = x.val := by
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin B
  have inj := e.injective.comp i.inj
  have le : size t ≤ n := by simpa using Fintype.card_le_of_injective _ inj
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair _ _ inj (Fin.castLE_injective le)
  obtain ⟨u,r,hr⟩ := encodeTable P U (e.trans σ)
  refine ⟨u,r,fun x => ?_⟩
  rw [hr]
  exact congrArg Fin.val (hσ x)

def vec {m : ℕ} (r : Rep P U u) (f : Fin m → B) :=
  pack fun x => (r.num (f x)).val

@[simp] theorem vec_get {m : ℕ} (r : Rep P U u) (f : Fin m → B) (x : Fin m) :
    get (vec r f) x = (r.num (f x)).val := get_pack _ _

theorem vec_copy (r : Rep P U u) {v : Valid d t} (i : (table P v).Emb U) :
    Copy d t u (vec r i.fn) := by
  constructor
  · intro x
    rw [vec_get]
    exact (r.num _).isLt
  · intro k x y
    obtain ⟨k,rfl⟩ := P.idx.surjective k
    rw [vec_get,vec_get,r.spec]
    exact i.exact_rel k x y

/-- A single bound for all possible function codes used as witnesses. -/
theorem vec_bound [Finite B] (r : Rep P U u) (m : ℕ) :
    ∃ b, ∀ f : Fin m → B, vec r f < b := by
  classical
  let _ := Fintype.ofFinite B
  exact ⟨Finset.univ.sup (vec (m := m) r) + 1,fun f =>
    Nat.lt_succ_of_le (Finset.le_sup (f := vec r) (Finset.mem_univ f))⟩

/-- An auxiliary table of arbitrary size, used to guarantee growth even
when the current candidate code is invalid. -/
def discrete (L A : Type) [Lattice L] [BoundedOrder L] [Nontrivial L] : Table L A where
  rel k x y := k = ⊥ ∨ x = y
  laws := {
    eqv := by
      intro k
      by_cases e : k = ⊥
      · exact ⟨fun _ => .inl e,fun _ => .inl e,fun _ _ => .inl e⟩
      · simp only [e,false_or]
        exact ⟨Eq.refl,Eq.symm,Eq.trans⟩
    zero := fun _ _ => .inl rfl
    one := by simp
    join := by
      intro k l x y
      by_cases e : x = y <;> simp [e,sup_eq_bot_iff] }

theorem step_exists [Finite L] [Nontrivial L] (P : Presentation L d)
    (v : Valid d t) (n : ℕ) : ∃ w, Step d t n w := by
  obtain ⟨B,hB,U,i,m,h,univ⟩ := (table P v).finiteStage (Fin (size n))
  obtain ⟨u,r,fix⟩ := extendNumbering P i
  obtain ⟨a,ha⟩ := vec_bound r (size t)
  obtain ⟨b,hb⟩ := vec_bound r (size n)
  have val (k : L) (x y : Fin (size t)) :
      R u (P.idx k) x y ↔ R t (P.idx k) x y := by
    have g := (r.spec k (i.fn x) (i.fn y)).trans (i.exact_rel k x y)
    rw [fix,fix] at g
    exact g
  refine ⟨Nat.pair u (max a b),?_⟩
  unfold Step
  simp only [size,bits,Nat.unpair_pair]
  refine ⟨r.valid,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · simpa using Fintype.card_le_of_injective _ (r.num.injective.comp i.inj)
  · intro k x y
    obtain ⟨k,rfl⟩ := P.idx.surjective k
    exact val k x y
  · intro k l x y
    obtain ⟨k,rfl⟩ := P.idx.surjective k
    obtain ⟨l,rfl⟩ := P.idx.surjective l
    rw [P.meet]
    intro e
    obtain ⟨z₁,z₂,z₃,e₁,e₂,e₃,e₄⟩ := m k l x y e
    refine ⟨r.num z₁,r.num z₂,r.num z₃,?_,(r.spec _ _ _).mpr e₂,(r.spec _ _ _).mpr e₃,?_⟩
    · simpa only [fix] using (r.spec _ _ _).mpr e₁
    · simpa only [fix] using (r.spec _ _ _).mpr e₄
  · intro p q x y cond
    obtain ⟨f,g,j,w₁,w₂,w₃,w₄⟩ := h p q x y (fun k => cond (P.idx k))
    let code := fun z : Fin (size t) → B =>
      (⟨vec r z,lt_of_lt_of_le (ha z) (le_max_left a b)⟩ : Fin (max a b))
    refine ⟨code f.fn,code g.fn,code j.fn,vec_copy r f,vec_copy r g,vec_copy r j,?_⟩
    simp only [code,vec_get,w₁,w₂,w₃,w₄,fix,and_self]
  · intro vn
    obtain ⟨j⟩ := univ (table P vn)
    exact ⟨⟨vec r j.fn,lt_of_lt_of_le (hb j.fn) (le_max_right a b)⟩,vec_copy r j⟩
  · obtain ⟨j⟩ := univ (discrete L (Fin (size n)))
    change size n ≤ size u
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ (r.num.injective.comp j.inj)

end LIS.Code
