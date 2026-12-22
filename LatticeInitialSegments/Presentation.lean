module
public import LatticeInitialSegments.Codes

/-! Relating raw natural numbers to finite mathematical structures. -/
@[expose] public section
namespace LIS.Code

variable {L A B : Type} [Lattice L] [BoundedOrder L] {d t u : ℕ}

/-- A numbering of a finite bounded lattice, together with the operation tables. -/
structure Presentation (L : Type) [Lattice L] [BoundedOrder L] (d : ℕ) where
  idx : L ≃ Fin (get d 0)
  bot : get d 1 = idx ⊥
  top : get d 2 = idx ⊤
  join : ∀ k l, sup d (idx k) (idx l) = idx (k ⊔ l)
  meet : ∀ k l, inf d (idx k) (idx l) = idx (k ⊓ l)

theorem present (L : Type) [Lattice L] [BoundedOrder L] [Finite L] :
    ∃ d, Nonempty (Presentation L d) := by
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin L
  let mat := fun op : L → L → L => pack fun i : Fin n => pack fun j : Fin n =>
    (e (op (e.symm i) (e.symm j))).val
  let d := Encodable.encode [n,(e ⊥).val,(e ⊤).val,mat (· ⊔ ·),mat (· ⊓ ·)]
  have h (i : ℕ) : get d i =
      [n,(e ⊥).val,(e ⊤).val,mat (· ⊔ ·),mat (· ⊓ ·)].getD i 0 := by
    simp [get,d]
  have s : get d 0 = n := h 0
  let f := e.trans (finCongr s.symm)
  have fe (k : L) : (f k).val = (e k).val := rfl
  have j : get d 3 = mat (· ⊔ ·) := h 3
  have m : get d 4 = mat (· ⊓ ·) := h 4
  refine ⟨d,⟨⟨f,h 1,h 2,?_,?_⟩⟩⟩
  · intro k l
    simp only [sup,j,fe,mat,get_pack,Equiv.symm_apply_apply]
  · intro k l
    simp only [inf,m,fe,mat,get_pack,Equiv.symm_apply_apply]

variable (P : Presentation L d)

/-- Valid codes give actual tables on the indicated initial interval. -/
def table (P : Presentation L d) (h : Valid d t) : Table L (Fin (size t)) where
  rel k x y := R t (P.idx k) x y
  laws := {
    eqv := fun k =>
      let a := h.1 (P.idx k)
      ⟨fun x => a.1 x,fun {x y} => a.2.1 x y,fun {x y z} => a.2.2 x y z⟩
    zero := by intro x y; rw [← P.bot]; exact h.2.1 x y
    one := by intro x y; rw [← P.top]; exact (h.2.2.1 x y).trans (Fin.val_eq_val x y)
    join := by
      intro k l x y
      rw [← P.join]
      exact h.2.2.2 (P.idx k) (P.idx l) x y }

structure Rep (P : Presentation L d) (T : Table L A) (t : ℕ) where
  num : A ≃ Fin (size t)
  spec : ∀ k x y, R t (P.idx k) (num x) (num y) ↔ T.rel k x y

def canonical (P : Presentation L d) (h : Valid d t) : Rep P (table P h) t :=
  ⟨Equiv.refl _, fun _ _ _ => Iff.rfl⟩

theorem encodeTable (P : Presentation L d) (T : Table L A) {n : ℕ} (e : A ≃ Fin n) :
    ∃ t, ∃ r : Rep P T t, ∀ x, (r.num x).val = (e x).val := by
  classical
  let b := pack fun k : Fin (get d 0) => pack fun i : Fin n => pack fun j : Fin n =>
    if T.rel (P.idx.symm k) (e.symm i) (e.symm j) then 1 else 0
  let t := Nat.pair n b
  have s : size t = n := by simp [size,t]
  let f := e.trans (finCongr s.symm)
  have fe (x) : (f x).val = (e x).val := rfl
  refine ⟨t,⟨f,?_⟩,fe⟩
  intro k x y
  have be : bits t = b := by simp [bits,t]
  simp [R,be,fe,b]

variable {P} {T : Table L A} {U : Table L B}

theorem Rep.valid (r : Rep P T t) : Valid d t := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    obtain ⟨k,rfl⟩ := P.idx.surjective i
    have E := T.laws.eqv k
    refine ⟨?_,?_,?_⟩
    · intro x
      obtain ⟨x,rfl⟩ := r.num.surjective x
      exact (r.spec _ _ _).mpr (E.refl _)
    · intro x y
      obtain ⟨x,rfl⟩ := r.num.surjective x
      obtain ⟨y,rfl⟩ := r.num.surjective y
      simp only [r.spec]
      exact fun h => E.symm h
    · intro x y z
      obtain ⟨x,rfl⟩ := r.num.surjective x
      obtain ⟨y,rfl⟩ := r.num.surjective y
      obtain ⟨z,rfl⟩ := r.num.surjective z
      simp only [r.spec]
      exact fun h g => E.trans h g
  · intro x y
    obtain ⟨x,rfl⟩ := r.num.surjective x
    obtain ⟨y,rfl⟩ := r.num.surjective y
    rw [P.bot,r.spec]
    exact T.laws.zero _ _
  · intro x y
    obtain ⟨x,rfl⟩ := r.num.surjective x
    obtain ⟨y,rfl⟩ := r.num.surjective y
    rw [P.top,r.spec,T.laws.one,Fin.val_eq_val,r.num.injective.eq_iff]
  · intro k l x y
    obtain ⟨k,rfl⟩ := P.idx.surjective k
    obtain ⟨l,rfl⟩ := P.idx.surjective l
    obtain ⟨x,rfl⟩ := r.num.surjective x
    obtain ⟨y,rfl⟩ := r.num.surjective y
    simp only [P.join,r.spec,T.laws.join]

theorem Rep.start (r : Rep P T t) (sep : T.Separates) : Start d t := by
  refine ⟨r.valid,?_⟩
  intro k l
  obtain ⟨k,rfl⟩ := P.idx.surjective k
  obtain ⟨l,rfl⟩ := P.idx.surjective l
  intro h
  obtain ⟨x,y,e,g⟩ := sep k l (fun le => h (by rw [P.join,sup_eq_right.mpr le]))
  exact ⟨r.num x,r.num y,(r.spec _ _ _).mpr e,fun a => g ((r.spec _ _ _).mp a)⟩

theorem start_exists [Finite L] (P : Presentation L d) : ∃ t, Start d t := by
  obtain ⟨t,r,_⟩ := encodeTable P (Table.seed L) P.idx
  exact ⟨t,r.start Table.seed_separates⟩

theorem separates (P : Presentation L d) (h : Start d t) : (table P h.1).Separates := by
  intro k l bad
  obtain ⟨x,y,w⟩ := h.2 (P.idx k) (P.idx l) (by
    rw [P.join,Fin.val_eq_val,P.idx.injective.eq_iff,sup_eq_right]
    exact bad)
  exact ⟨x,y,w⟩

end LIS.Code
