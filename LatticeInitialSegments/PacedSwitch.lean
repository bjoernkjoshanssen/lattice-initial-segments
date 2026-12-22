module
public import LatticeInitialSegments.Coordinate
public import LatticeInitialSegments.Delay
public import LatticeInitialSegments.Switch

/-! Switching along a bounded join map without a coherent embedding of
infinite tables. Wait for the next finite embedding to fit before advancing. -/
@[expose] public section
namespace LIS
namespace Schedule
variable (c : Schedule)

noncomputable def wait (k : ℕ) := Nat.find (c.cofinal k)

theorem ready (k : ℕ) : k ≤ c.stage (c.wait k) := Nat.find_spec (c.cofinal k)

theorem wait_comp : Computable c.wait := by
  let test := fun k i => Part.some (decide (k ≤ c.stage i))
  have h : Partrec₂ test :=
    (Primrec.nat_le.decide.to_comp.comp Computable.fst (c.comp.comp .snd)).partrec
  apply (Partrec.rfind h).of_eq_tot
  intro k
  apply Nat.mem_rfind.mpr
  refine ⟨by simp [test,c.ready],?_⟩
  intro i hi
  have g : ¬ k ≤ c.stage i := Nat.find_min (c.cofinal k) hi
  simp [test,g]

variable (need : ℕ → ℕ) (offset : ℕ)

def pace : ℕ → ℕ :=
  Nat.rec 0 fun i m => if need (m+1) ≤ c.stage (offset+(i+1)) then m+1 else m

theorem pace_comp (h : Computable need) : Computable (c.pace need offset) := by
  let test := fun w : ℕ × ℕ => decide (need (w.2+1) ≤ c.stage (offset+(w.1+1)))
  have g : Computable test := Primrec.nat_le.decide.to_comp.comp
    (h.comp (Computable.succ.comp .snd))
    (c.comp.comp (Primrec.nat_add.to_comp.comp (.const offset) (Computable.succ.comp .fst)))
  have step := Computable.cond g (Computable.succ.comp .snd) Computable.snd
  refine (Computable.nat_rec (h := fun _ w => bif test w then w.2+1 else w.2)
    Computable.id (.const 0) (step.comp Computable.snd)).of_eq ?_
  intro n
  simp [test,pace]

theorem pace_mono : Monotone (c.pace need offset) := by
  apply monotone_nat_of_le_succ
  intro i
  change c.pace need offset i ≤ if need (c.pace need offset i + 1) ≤ c.stage (offset+(i+1)) then c.pace need offset i + 1 else c.pace need offset i
  split <;> omega

theorem pace_fits (h : need 0 ≤ c.stage offset) (i : ℕ) :
    need (c.pace need offset i) ≤ c.stage (offset+i) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    change need (if need (c.pace need offset i+1) ≤ c.stage (offset+(i+1))
      then c.pace need offset i+1 else c.pace need offset i) ≤ _
    split
    · assumption
    · exact ih.trans (c.mono (by omega))

theorem pace_cofinal (k : ℕ) : ∃ i, k ≤ c.pace need offset i := by
  induction k with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj⟩ := c.cofinal (need (k+1))
    let n := i+j
    have g := hi.trans (c.pace_mono need offset (show i ≤ n by unfold n; omega))
    refine ⟨n+1,?_⟩
    rcases g.eq_or_lt with e|e
    · change k+1 ≤ if need (c.pace need offset n+1) ≤ c.stage (offset+(n+1))
        then c.pace need offset n+1 else c.pace need offset n
      rw [← e,ite_eq_left (hj.trans (c.mono (by unfold n; omega)))]
    · exact e.trans_le (c.pace_mono need offset (Nat.le_succ _))

def paced (h : Computable need) : Schedule :=
  ⟨c.pace need offset,c.pace_comp need offset h,c.pace_mono need offset,c.pace_cofinal need offset⟩

end Schedule

namespace Code
variable {L M : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  [Lattice M] [BoundedOrder M] [Finite M] [Nontrivial M] {d e : ℕ}
  (P : Presentation L d) (Q : Presentation M e) (φ : Map L M)

noncomputable def need (n : ℕ) := size (switch P Q φ n)

theorem need_comp : Computable (need P Q φ) :=
  size_pr.to_comp.comp (switch_computable P Q φ)

variable (c : Schedule)
noncomputable def offset := c.wait (need P Q φ 0)

noncomputable def nextSchedule :=
  c.paced (need P Q φ) (offset P Q φ c) (need_comp P Q φ)

theorem fits (i : ℕ) :
    need P Q φ ((nextSchedule P Q φ c).stage i) ≤ c.stage (offset P Q φ c + i) :=
  c.pace_fits _ _ (c.ready _) i

noncomputable def coordinateSwitch :
    Coordinate (Q.alphabet (nextSchedule P Q φ c))
      ((P.alphabet c).shift (offset P Q φ c)) φ where
  letter i x := get (bits (switch P Q φ ((nextSchedule P Q φ c).stage i))) x
  comp := get_pr.to_comp.comp (bits_pr.to_comp.comp ((switch_computable P Q φ).comp
    ((nextSchedule P Q φ c).comp.comp Computable.fst))) Computable.snd
  fits := by
    intro i x hx
    obtain ⟨j,hj⟩ := switch_spec P Q φ ((nextSchedule P Q φ c).stage i)
    rw [← hj ⟨x,hx⟩]
    exact lt_of_lt_of_le (j.fn _).isLt (P.grows (fits P Q φ c i))
  exact_rel := by
    intro k i x y hx hy
    let n := (nextSchedule P Q φ c).stage i
    obtain ⟨j,hj⟩ := switch_spec P Q φ n
    let a : Fin (size (Q.seq n)) := ⟨x,hx⟩
    let b : Fin (size (Q.seq n)) := ⟨y,hy⟩
    rw [← hj a,← hj b]
    exact ((P.intoUnion _).exact_rel k (j.fn a) (j.fn b)).trans
      ((j.exact_rel k a b).trans ((Q.intoUnion n).exact_rel (φ.toFun k) a b).symm)

def pad (S : Space L) (n : ℕ) : Tree (S.shift n) S (Map.ident L) where
  node x := initial (fun _ => 0) n ++ x
  computable := Computable.list_append.comp (.const _) .id
  legal := by
    intro m x hx
    apply S.append_legal (S.legal_of_mem (S.zero_mem n))
    rw [initial_length]
    exact (S.shift n).legal_of_mem hx
  order := fun _ _ => List.prefix_append_right_inj _
  lengths := by
    intro m x y hx hy
    simp [(S.shift n).length_of_mem hx,(S.shift n).length_of_mem hy]
  transfer := by
    intro k m x y hx hy
    simp [Space.shift,Table.project,Map.ident]

/-- The switch of Section 4.1 including the initial wait. -/
noncomputable def switchTree :
    Tree (Q.alphabet (nextSchedule P Q φ c)) (P.alphabet c) φ :=
  (pad (P.alphabet c) (offset P Q φ c)).comp (coordinateSwitch P Q φ c).tree

theorem switch_root : (switchTree P Q φ c).node [] = initial (fun _ => 0) (offset P Q φ c) := by
  simp [switchTree,Tree.comp,pad,Coordinate.tree]

theorem switch_extends {D : Space L} (T : Tree (P.alphabet c) D (Map.ident L)) :
    T.node [] <+: (T.comp (switchTree P Q φ c)).node [] :=
  (T.order ((P.alphabet c).zero_mem 0)
    ((switchTree P Q φ c).legal ((Q.alphabet _).zero_mem 0))).mpr List.nil_prefix

end Code
end LIS
