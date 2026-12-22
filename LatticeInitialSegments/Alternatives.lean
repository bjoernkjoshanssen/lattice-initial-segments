module
public import LatticeInitialSegments.Computation
public import LatticeInitialSegments.StabilitySearch

/-! One totality-oracle query procedure for Proposition 3.16. Guess the
least label directly and use its principal filter as the proposed K. -/
@[expose] public section
namespace LIS.RestrictionTask
open Code.Presentation Encodable
variable {L M : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  [Lattice M] [BoundedOrder M] {d : ℕ} {P : Code.Presentation L d} {c : Schedule}
  {D : Space M} {φ : Map M L}
local notation "Task" => RestrictionTask P c D φ
local notation "idx" => (@RestrictionTask.ix L M _ _ _ _ _ _ d P c D φ)

abbrev Answer (L : Type) := Verdict × L
abbrev Question (L : Type) := (Cut × ℕ × Word) × Challenge L
abbrev Probe (L : Type) := Answer L × Question L × Word × Witness

noncomputable def upper (k : L) : List L := by
  classical
  let _ := Fintype.ofFinite L
  exact (Finset.univ.filter (fun j => k ≤ j)).toList

omit [BoundedOrder L] [Nontrivial L] in
@[simp] theorem mem_upper (j k : L) : j ∈ upper k ↔ k ≤ j := by
  classical
  simp [upper]

def Ready (i : Task) (a : Answer L) :=
  Correct i a.1 ∧ (a.1.1 = true →
    1 ≤ (c.after a.1.2.1.1.length a.1.2.1.2).stage 0 ∧
    Certified i (a.1.2.1,upper a.2))

theorem ready_exists (i : Task) : ∃ a, Ready i a := by
  by_cases h : Hereditary i.T i.Ψ
  · obtain ⟨r,hr,g⟩ := lemma310 i.T i.Ψ
    obtain ⟨n,hn⟩ := (c.after r.1.length r.2).cofinal 1
    let q : Cut := (initial (fun _ => 0) n,0)
    have hq : (P.tailSpace c r).Legal q.1 :=
      (P.tailSpace c r).legal_of_mem ((P.tailSpace c r).zero_mem n)
    have legal' := P.child_legal c hr hq
    have st := stable_child i.T i.Ψ g hq
    obtain ⟨k,hk⟩ := lemma312 legal' (hereditary_total h legal') st
    refine ⟨((true,descend r q,0),k),⟨iff_of_true rfl h,by simp⟩,fun _ =>
      ⟨?_,legal',st,fun j => (mem_upper j k).trans (hk j).symm⟩⟩
    simpa [descend,q,Schedule.after] using hn
  · obtain ⟨r,hr,y,hy⟩ := (lemma38 _ _).mp h
    exact ⟨((false,r,y),⊥),⟨iff_of_false (by simp) h,fun _ => ⟨hr,hy⟩⟩,by simp⟩

def probe (i : Task) (z : Probe L) :=
  trial i (z.1.1,z.2.1.1,z.2.2.1) ∧
  (z.1.1.1 = true →
    0 < (c.after z.1.1.2.1.1.length z.1.1.2.1.2).stage 0 ∧
    test i ((z.1.1.2.1,upper z.1.2),z.2.1.2,z.2.2.2))

theorem complete (i : Task) (a : Answer L) (h : Ready i a) :
    ∀ b, ∃ w, probe i (a,b,w) := by
  rintro ⟨⟨r,y,x⟩,q,j,u⟩
  have tr : ∃ v, trial i (a.1,(r,y,x),v) := by
    by_cases flag : a.1.1 = true
    · by_cases hr : (P.alphabet c).Legal r.1
      · obtain ⟨v,hv⟩ := h.1.1.mp flag r hr y
        exact ⟨v,fun _ _ => hv,fun g => (g flag).elim⟩
      · exact ⟨[],fun _ g => (hr g).elim,fun g => (g flag).elim⟩
    · obtain ⟨g,dv⟩ := h.1.2 (by simpa using flag)
      exact ⟨[],fun g => (flag g).elim,fun _ => ⟨g,dv x⟩⟩
  obtain ⟨v,hv⟩ := tr
  by_cases flag : a.1.1 = true
  · obtain ⟨pos,legal',st,mem⟩ := h.2 flag
    by_cases g : j ∉ upper a.2 ∧ (P.tailSpace c a.1.2.1).Legal q.1
    · have no : j ∉ K i.T i.Ψ (descend a.1.2.1 q) := by
        rw [← st q g.2,← mem]
        exact g.1
      obtain ⟨w,hw⟩ := not_forall.mp no
      exact ⟨(v,w),hv,fun _ => ⟨pos,legal',fun e => (g.1 e).elim,
        fun _ _ => not_not.mp hw⟩⟩
    · exact ⟨(v,default),hv,fun _ => ⟨pos,legal',fun e => (mem j).mp e u,
        fun e f => (g ⟨e,f⟩).elim⟩⟩
  · exact ⟨(v,default),hv,fun e => (flag e).elim⟩

theorem sound (i : Task) (a : Answer L) (h : ∀ b, ∃ w, probe i (a,b,w)) : Ready i a := by
  have bad (e : a.1.1 = false) :
      (P.alphabet c).Legal a.1.2.1.1 ∧ Diverges i.T i.Ψ a.1.2.1 a.1.2.2 := by
    have g (x : Word) := (h ((default,0,x),default,⊥,default)).choose_spec.1.2
      (by change ¬ a.1.1 = true; simp [e])
    exact ⟨(g []).1,fun x => (g x).2⟩
  refine ⟨⟨⟨fun flag r hr y => ?_,fun ht => ?_⟩,bad⟩,fun flag => ?_⟩
  · obtain ⟨w,g⟩ := h ((r,y,[]),default,⊥,default)
    exact ⟨w.1,g.1.1 flag hr⟩
  · cases e : a.1.1 with
    | true => rfl
    | false =>
      obtain ⟨w,g⟩ := ht _ (bad e).1 a.1.2.2
      exact ((bad e).2 w g).elim
  · have g (q : Cut) (j : L) (u : Witness) :=
      (h (default,q,j,u)).choose_spec.2 flag
    have mem (j : L) : j ∈ upper a.2 ↔ j ∈ K i.T i.Ψ a.1.2.1 := by
      refine ⟨fun hj u => (g default j u).2.2.1 hj,fun hj => ?_⟩
      by_contra no
      exact K_mono i.T i.Ψ (q := ([],0)) List.mem_cons_self hj _
        ((g ([],0) j default).2.2.2 no List.mem_cons_self)
    have init := g default ⊥ default
    refine ⟨init.1,init.2.1,fun q hq => Set.Subset.antisymm (K_mono i.T i.Ψ hq) ?_,mem⟩
    intro j hj
    apply (mem j).mp
    by_contra no
    exact hj _ ((g q j default).2.2.2 no hq)

variable [Primcodable L] [Inhabited L]

omit [Inhabited L] in
theorem probe_check : Checks idx probe := by
  have a : Uniform idx (fun _ (z : Probe L) => z.1.1) := Uniform.input.left.left
  have r := a.right.left
  have b : Uniform idx (fun _ (z : Probe L) => z.2.1) := Uniform.input.right.left
  have w : Uniform idx (fun _ (z : Probe L) => z.2.2) := Uniform.input.right.right
  have up : Uniform idx (fun _ (z : Probe L) => upper z.1.2) :=
    Uniform.apply₁ (Primrec.dom_finite upper).to_comp Uniform.input.left.right
  have pos : Uniform idx (fun _ (z : Probe L) =>
      (c.after z.1.1.2.1.1.length z.1.1.2.1.2).stage 0) :=
    Uniform.apply₂ Primrec.nat_sub.to_comp (Uniform.apply₁ c.comp
      (Uniform.apply₁ Computable.list_length r.left)) r.right
  exact (trial_check.comp (a.pair (b.left.pair w.left))).conj
    ((Checks.eq a.left (.constant true)).imp ((Checks.lt (.constant 0) pos).conj
      (test_check.comp ((r.pair up).pair (b.right.pair w.right)))))

theorem selectAlternative :
    ∃ search : ℕ →. ℕ, RecursiveIn {oracle tot} search ∧
      ∀ i : Task, ∃ n ∈ search (encode i.ix), Ready i (unpack n) := by
  obtain ⟨s,hs,e⟩ := (probe_check (P := P) (c := c) (D := D) (φ := φ)).piTwo
  refine ⟨s,hs,fun i => ?_⟩
  obtain ⟨a,ha⟩ := ready_exists i
  obtain ⟨n,hn,g⟩ := e i ⟨a,complete i a ha⟩
  exact ⟨n,hn,sound i _ g⟩

end LIS.RestrictionTask
