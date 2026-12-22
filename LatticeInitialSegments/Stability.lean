module
public import LatticeInitialSegments.Diagonal

/-! Lemmas 3.8 and 3.10. A restriction is coded by a stem and a delay.
The raw codes allow us to quantify over restrictions before testing legality. -/
@[expose] public section
namespace LIS
abbrev Cut := Word × ℕ
abbrev Witness := Word × Word × ℕ

def descend (r q : Cut) : Cut := (r.1 ++ q.1,r.2 + q.2)

namespace Code.Presentation
variable {L M : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  [Lattice M] [BoundedOrder M] {d : ℕ} (P : Presentation L d) (c : Schedule)

noncomputable def tailSpace (r : Cut) := P.alphabet (c.after r.1.length r.2)

theorem child_legal {r q : Cut} (h : (P.alphabet c).Legal r.1)
    (g : (P.tailSpace c r).Legal q.1) : (P.alphabet c).Legal (descend r q).1 :=
  (P.restriction c r.1 h r.2).legal g

theorem below {r q : Cut} (g : (P.tailSpace c r).Legal q.1)
    {w : Word} (h : (P.tailSpace c (descend r q)).Legal w) :
    (P.tailSpace c r).Legal (q.1 ++ w) := by
  apply (P.restriction (c.after r.1.length r.2) q.1 g q.2).legal
  simpa only [Space.Legal,tailSpace,descend,List.length_append,Schedule.after_after] using h

variable {P c} {D : Space M} {φ : Map M L}
  (T : Tree (P.alphabet c) D φ) (Ψ : Functional)

def Converges (r : Cut) (y : ℕ) (w : Word) :=
  (P.tailSpace c r).Legal w ∧ Ψ.eval (y,T.node (r.1 ++ w)) ≠ none

def Hereditary := ∀ r : Cut, (P.alphabet c).Legal r.1 →
  ∀ y, ∃ w, Converges T Ψ r y w

def Diverges (r : Cut) (y : ℕ) := ∀ w, ¬ Converges T Ψ r y w

theorem hereditary_iff : Hereditary T Ψ ↔
    ∀ b (U : Tree (P.alphabet b) D φ), P.Refines T U →
      ∀ x, (P.alphabet b).Legal x → ∀ y, ∃ z, (P.alphabet b).Legal (x ++ z) ∧
        Ψ.eval (y,U.node (x ++ z)) ≠ none := by
  constructor
  · rintro h b U ⟨a,s,ha,rfl,e⟩ x hx y
    let r : Cut := (a,s)
    let q : Cut := (x,0)
    obtain ⟨w,hw,g⟩ := h (descend r q) (P.child_legal c ha hx) y
    refine ⟨w,P.below c (r := r) (q := q) hx hw,?_⟩
    rw [e,← List.append_assoc]
    exact g
  · intro h r hr y
    obtain ⟨z,hz,g⟩ := h _ _ (restricts T _ hr r.2) [] (by exact List.mem_cons_self) y
    exact ⟨z,hz,g⟩

theorem hereditary_refines {b : Schedule} {U : Tree (P.alphabet b) D φ}
    (h : Hereditary T Ψ) (g : P.Refines T U) : Hereditary U Ψ :=
  (hereditary_iff U Ψ).mpr fun a V f => (hereditary_iff T Ψ).mp h a V (g.trans f)

theorem lemma38 : ¬ Hereditary T Ψ ↔
    ∃ r : Cut, (P.alphabet c).Legal r.1 ∧ ∃ y, Diverges T Ψ r y := by
  simp [Hereditary,Diverges]

theorem divergence_on_branches {r : Cut} (hr : (P.alphabet c).Legal r.1) {y : ℕ}
    (h : Diverges T Ψ r y) {X : RealSeq}
    (b : (T.comp (P.restriction c _ hr r.2)).Branch X) (n : ℕ) :
    Ψ.eval (y,initial X n) = none := by
  obtain ⟨w,hw,e⟩ := Tree.branch_longer _ b n
  cases g : Ψ.eval (y,initial X n) with
  | none => rfl
  | some v =>
    have hg : Ψ.eval (y,T.node (r.1 ++ w)) = some v := Ψ.persists e g
    exact (h w ⟨hw,by simp [hg]⟩).elim

def Split (r : Cut) (k : L) (w : Witness) :=
  (P.tailSpace c r).Legal w.1 ∧ (P.tailSpace c r).Legal w.2.1 ∧
  P.unionTable.project k w.1 = P.unionTable.project k w.2.1 ∧
  Ψ.eval (w.2.2,T.node (r.1 ++ w.1)) ≠ none ∧
  Ψ.eval (w.2.2,T.node (r.1 ++ w.2.1)) ≠ none ∧
  Ψ.eval (w.2.2,T.node (r.1 ++ w.1)) ≠ Ψ.eval (w.2.2,T.node (r.1 ++ w.2.1))

def K (r : Cut) : Set L := {k | ∀ w, ¬ Split T Ψ r k w}

def Stable (r : Cut) := ∀ q : Cut, (P.tailSpace c r).Legal q.1 →
  K T Ψ r = K T Ψ (descend r q)

theorem top_mem_K (r : Cut) : ⊤ ∈ K T Ψ r := by
  rintro ⟨x,z,y⟩ ⟨_,_,e,_,_,ne⟩
  have eq : x = z := by simpa [Table.project,show P.unionTable.rep ⊤ = id from funext P.unionTable.rep_top] using e
  subst z
  exact ne rfl

theorem K_upper (r : Cut) {k l : L} (le : k ≤ l) (h : k ∈ K T Ψ r) : l ∈ K T Ψ r := by
  rintro w ⟨a,b,e,g⟩
  obtain ⟨m,f⟩ := (P.unionTable.project_eq _ _ _).mp e
  exact h w ⟨a,b,(P.unionTable.project_eq _ _ _).mpr
    ⟨m,fun i hi => P.unionTable.antitone le (f i hi)⟩,g⟩

theorem K_mono {r q : Cut} (hq : (P.tailSpace c r).Legal q.1) :
    K T Ψ r ⊆ K T Ψ (descend r q) := by
  rintro k h ⟨x,z,y⟩ ⟨a,b,e,g⟩
  apply h (q.1 ++ x,q.1 ++ z,y)
  refine ⟨P.below c hq a,P.below c hq b,?_,?_⟩
  · simp only [Table.project,List.map_append] at e ⊢
    rw [e]
  · simpa only [descend,List.append_assoc] using g

theorem stable_child {r q : Cut} (h : Stable T Ψ r) (hq : (P.tailSpace c r).Legal q.1) :
    Stable T Ψ (descend r q) := by
  intro u hu
  rw [← h q hq,show descend (descend r q) u = descend r (descend q u) by
    simp [descend,Nat.add_assoc]]
  exact h _ (P.below c hq hu)

theorem lemma310 : ∃ r : Cut, (P.alphabet c).Legal r.1 ∧ Stable T Ψ r := by
  classical
  let _ := Fintype.ofFinite L
  let A := (Finset.range (Fintype.card L + 1)).filter fun n =>
    ∃ r : Cut, (P.alphabet c).Legal r.1 ∧ (K T Ψ r).toFinset.card = n
  have mem (r : Cut) (h : (P.alphabet c).Legal r.1) : (K T Ψ r).toFinset.card ∈ A :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _)),r,h,rfl⟩
  obtain ⟨s,hs,maximal⟩ := Finset.exists_max_image A id ⟨_,mem ([],0) List.mem_cons_self⟩
  obtain ⟨r,hr,rfl⟩ := (Finset.mem_filter.mp hs).2
  refine ⟨r,hr,fun q hq => ?_⟩
  have bound := maximal _ (mem (descend r q) (P.child_legal c hr hq))
  simp only [id] at bound
  have eq := Finset.eq_of_subset_of_card_le (by
    intro k hk
    exact Set.mem_toFinset.mpr (K_mono T Ψ hq (Set.mem_toFinset.mp hk))) bound
  ext k
  simpa using Iff.of_eq (congrArg (fun s => k ∈ s) eq)

end Code.Presentation
end LIS
