module
public import LatticeInitialSegments.Sequence
public import LatticeInitialSegments.Congruence

/-! The union is a recursive table on all natural numbers. -/
@[expose] public section
namespace LIS.Code

/-- At stage cover(n), the first n letters are present. -/
def cover (n : ℕ) := Nat.pair n 0 + 1

def readBit (t k x y : ℕ) := get (get (get (bits t) k) x) y

abbrev Query := ℕ × ℕ × ℕ × ℕ

noncomputable def query (z : Query) :=
  Part.map (fun t => readBit t z.2.1 z.2.2.1 z.2.2.2)
    (run z.1 (cover (z.2.2.1 + z.2.2.2 + 1)))

theorem cover_pr : Primrec cover :=
  Primrec.succ.comp (Primrec₂.natPair.comp Primrec.id (.const 0))

private theorem cover_input : Primrec fun z : Query => cover (z.2.2.1 + z.2.2.2 + 1) :=
    cover_pr.comp (Primrec.succ.comp (Primrec.nat_add.comp
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))

private theorem read_input : Primrec fun z : Query × ℕ => readBit z.2 z.1.2.1 z.1.2.2.1 z.1.2.2.2 :=
    get_pr.comp (get_pr.comp (get_pr.comp (bits_pr.comp Primrec.snd)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))

private theorem post {f : Query →. ℕ} {g : Query × ℕ → ℕ}
    (hf : Partrec f) (hg : Primrec g) :
    Partrec (fun z => Part.map (fun t => g (z,t)) (f z)) :=
  hf.map (g := fun z t => g (z,t)) hg.to_comp.to₂

theorem query_partrec : Partrec query := by
  have h := post (run_partrec.comp Computable.fst cover_input.to_comp) read_input
  exact h.of_eq fun _ => rfl

namespace Presentation
variable {L : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  {d : ℕ} (P : Presentation L d)

theorem covers (n : ℕ) : n ≤ size (P.seq (cover n)) := by
  obtain ⟨w,h,e⟩ := P.step (Nat.pair n 0)
  have g := h.2.2.2.2.2
  rw [e] at g
  simpa only [size,Nat.unpair_pair,cover] using g

theorem grows : Monotone (fun n => size (P.seq n)) :=
  monotone_nat_of_le_succ fun n => (P.nested n).1

theorem stable {n m x y : ℕ} (le : n ≤ m) (hx : x < size (P.seq n))
    (hy : y < size (P.seq n)) (k : L) :
    R (P.seq m) (P.idx k) x y ↔ R (P.seq n) (P.idx k) x y := by
  induction m,le using Nat.le_induction with
  | base => rfl
  | succ m le ih =>
    exact ((P.nested m).2 (P.idx k) ⟨x,lt_of_lt_of_le hx (P.grows le)⟩
      ⟨y,lt_of_lt_of_le hy (P.grows le)⟩).trans ih

def agrees (k : L) (x y : ℕ) := R (P.seq (cover (x+y+1))) (P.idx k) x y

theorem agrees_iff {n x y : ℕ} (hx : x < size (P.seq n))
    (hy : y < size (P.seq n)) (k : L) :
    P.agrees k x y ↔ R (P.seq n) (P.idx k) x y := by
  rcases le_total n (cover (x+y+1)) with le|le
  · exact P.stable le hx hy k
  · have h := P.covers (x+y+1)
    exact (P.stable le (lt_of_lt_of_le (by omega : x < x+y+1) h)
      (lt_of_lt_of_le (by omega : y < x+y+1) h) k).symm

def unionTable : Table L ℕ where
  rel := P.agrees
  laws := {
    eqv := by
      intro k
      constructor
      · intro x
        exact ((P.valid _).1 (P.idx k)).1 ⟨x,lt_of_lt_of_le (by omega : x < x+x+1) (P.covers _)⟩
      · intro x y h
        have b := P.covers (x+y+1)
        have hx := lt_of_lt_of_le (by omega : x < x+y+1) b
        have hy := lt_of_lt_of_le (by omega : y < x+y+1) b
        exact (P.agrees_iff hy hx k).mpr (((P.valid _).1 (P.idx k)).2.1 ⟨x,hx⟩ ⟨y,hy⟩ h)
      · intro x y z h g
        have b := P.covers (x+y+z+1)
        have hx := lt_of_lt_of_le (by omega : x < x+y+z+1) b
        have hy := lt_of_lt_of_le (by omega : y < x+y+z+1) b
        have hz := lt_of_lt_of_le (by omega : z < x+y+z+1) b
        exact (P.agrees_iff hx hz k).mpr (((P.valid _).1 (P.idx k)).2.2
          ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ ((P.agrees_iff hx hy k).mp h) ((P.agrees_iff hy hz k).mp g))
    zero := by
      intro x y
      have b := P.covers (x+y+1)
      exact (P.stage _).laws.zero ⟨x,by omega⟩ ⟨y,by omega⟩
    one := by
      intro x y
      have b := P.covers (x+y+1)
      unfold agrees
      rw [← P.top]
      exact (P.valid _).2.2.1 ⟨x,by omega⟩ ⟨y,by omega⟩
    join := by
      intro k l x y
      have b := P.covers (x+y+1)
      exact (P.stage _).laws.join k l ⟨x,by omega⟩ ⟨y,by omega⟩ }

noncomputable def intoUnion (n : ℕ) : (P.stage n).Emb P.unionTable :=
  embedding Fin.val (fun k x y => P.agrees_iff x.isLt y.isLt k)

theorem union_separates : P.unionTable.Separates :=
  (P.intoUnion 0).separates (P.separates_stage 0)

theorem query_spec (k : L) (x y : ℕ) :
    ∃ b ∈ query (d,(P.idx k).val,x,y), (b = 1 ↔ P.unionTable.rel k x y) :=
  ⟨_,(Part.mem_map_iff _).mpr ⟨_,P.seq_mem _,rfl⟩,Iff.rfl⟩

/-- A total Boolean decision procedure for every relation on the union. -/
theorem decidable_agreement (k : L) :
    ∃ f : ℕ × ℕ → Bool, Computable f ∧
      ∀ x y, f (x,y) = true ↔ P.unionTable.rel k x y := by
  let b : ℕ × ℕ → ℕ := fun z => (P.query_spec k z.1 z.2).choose
  have c : Computable b :=
    (query_partrec.comp ((Computable.const d).pair
      ((Computable.const (P.idx k).val).pair Computable.id))).of_eq_tot
        (fun z => (P.query_spec k z.1 z.2).choose_spec.1)
  have eq : Computable₂ (fun a b : ℕ => decide (a = b)) := Primrec.eq.decide.to_comp
  refine ⟨fun z => decide (b z = 1),eq.comp c (.const 1),fun x y => ?_⟩
  rw [decide_eq_true_eq]
  exact (P.query_spec k x y).choose_spec.2

theorem two_letters (n : ℕ) : 2 ≤ size (P.seq n) := by
  obtain ⟨x,y,_,ne⟩ := P.separates_stage n ⊤ ⊥ (not_le_of_gt bot_lt_top)
  have h : x ≠ y := fun e => ne (((P.stage n).laws.one _ _).mpr e)
  omega

end Presentation
end LIS.Code
