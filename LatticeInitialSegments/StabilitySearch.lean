module
public import LatticeInitialSegments.RestrictionTests

/-! The oracle searches for a certificate. To certify the complement of K,
require a splitting on *every* further restriction. -/
@[expose] public section
namespace LIS.RestrictionTask
open Code.Presentation Encodable
variable {L M : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  [Lattice M] [BoundedOrder M] {d : ℕ} {P : Code.Presentation L d} {c : Schedule}
  {D : Space M} {φ : Map M L}
local notation "Task" => RestrictionTask P c D φ
local notation "idx" => (@RestrictionTask.ix L M _ _ _ _ _ _ d P c D φ)

/-- Under the promise of failure the halting set alone suffices. -/
theorem divergenceSearch :
    ∃ search : ℕ →. ℕ, RecursiveIn {oracle halts} search ∧
      ∀ i : Task, ¬ Hereditary i.T i.Ψ →
        ∃ n ∈ search (encode i.ix), ∃ r y, unpack n = (r,y) ∧
          (P.alphabet c).Legal r.1 ∧ Diverges i.T i.Ψ r y := by
  have a : Uniform idx (fun _ (z : ℕ × ℕ) => (unpack z.1 : Cut × ℕ)) :=
    .fixed (unpack_pr.to_comp.comp .fst)
  have r := (Uniform.fixed Computable.fst).comp a
  have y := (Uniform.fixed Computable.snd).comp a
  have h := ((legal.comp ((Uniform.fixed Computable.fst).comp r)).conj
    (convergence.comp (r.pair (y.pair (.fixed (unpack_pr.to_comp.comp .snd))))).neg).neg
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨s,hs,ok⟩ := hf.piOne
  refine ⟨s,hs,fun i hi => ?_⟩
  have iff' (n m : ℕ) : f i (n,m) = false ↔
      (P.alphabet c).Legal (unpack (A := Cut × ℕ) n).1.1 ∧
      ¬ Converges i.T i.Ψ (unpack (A := Cut × ℕ) n).1
        (unpack (A := Cut × ℕ) n).2 (unpack m) := by
    rw [← Bool.not_eq_true,e,not_not]
  obtain ⟨q,hq,j,hj⟩ := (lemma38 _ _).mp hi
  obtain ⟨n,hn,g⟩ := ok i ⟨encode (q,j),fun m =>
    (iff' _ _).mpr (by simp only [unpack_encode]; exact ⟨hq,hj _⟩)⟩
  let p : Cut × ℕ := unpack n
  refine ⟨n,hn,p.1,p.2,rfl,((iff' n 0).mp (g 0)).1,fun w => ?_⟩
  simpa only [unpack_encode] using ((iff' n (encode w)).mp (g _)).2

abbrev Verdict := Bool × Cut × ℕ
abbrev Trial := Verdict × (Cut × ℕ × Word) × Word

def trial (i : Task) (z : Trial) :=
  (z.1.1 = true → (P.alphabet c).Legal z.2.1.1.1 →
    Converges i.T i.Ψ z.2.1.1 z.2.1.2.1 z.2.2) ∧
  (¬ z.1.1 = true → (P.alphabet c).Legal z.1.2.1.1 ∧
    ¬ Converges i.T i.Ψ z.1.2.1 z.1.2.2 z.2.1.2.2)

theorem trial_check : Checks idx trial := by
  have v : Checks idx (fun _ (z : Trial) => z.1.1 = true) :=
    .fixed (Primrec.eq.comp (.comp .fst .fst) (.const true))
  have a : Uniform idx (fun _ (z : Trial) => z.1.2) := .fixed (.comp .snd .fst)
  have b : Uniform idx (fun _ (z : Trial) => z.2.1) := .fixed (.comp .fst .snd)
  have r := (Uniform.fixed Computable.fst).comp b
  have s := (Uniform.fixed Computable.fst).comp a
  have y := (Uniform.fixed Computable.snd).comp b
  exact (v.imp ((legal.comp ((Uniform.fixed Computable.fst).comp r)).imp
    (convergence.comp (r.pair (((Uniform.fixed Computable.fst).comp y).pair
      (.fixed (.comp .snd .snd))))))).conj
    (v.neg.imp ((legal.comp ((Uniform.fixed Computable.fst).comp s)).conj
      (convergence.comp (s.pair (((Uniform.fixed Computable.snd).comp a).pair
        ((Uniform.fixed Computable.snd).comp y)))).neg))

def Correct (i : Task) (a : Verdict) :=
  (a.1 = true ↔ Hereditary i.T i.Ψ) ∧
  (a.1 = false → (P.alphabet c).Legal a.2.1.1 ∧ Diverges i.T i.Ψ a.2.1 a.2.2)

theorem totalitySearch :
    ∃ search : ℕ →. ℕ, RecursiveIn {oracle tot} search ∧
      ∀ i : Task, ∃ n ∈ search (encode i.ix), Correct i (unpack n) := by
  obtain ⟨search,hs,ok⟩ := (trial_check (P := P) (c := c) (D := D) (φ := φ)).piTwo
  refine ⟨search,hs,fun i => ?_⟩
  have good : ∃ a, ∀ b, ∃ w, trial i (a,b,w) := by
    by_cases h : Hereditary i.T i.Ψ
    · refine ⟨(true,default),fun b => ?_⟩
      by_cases hr : (P.alphabet c).Legal b.1.1
      · obtain ⟨w,hw⟩ := h b.1 hr b.2.1
        exact ⟨w,fun _ _ => hw,fun e => (e rfl).elim⟩
      · exact ⟨[],fun _ g => (hr g).elim,fun e => (e rfl).elim⟩
    · obtain ⟨r,hr,y,hy⟩ := (lemma38 _ _).mp h
      exact ⟨(false,r,y),fun b => ⟨[],fun e => Bool.noConfusion e,fun _ => ⟨hr,hy _⟩⟩⟩
  obtain ⟨n,hn,h⟩ := ok i good
  refine ⟨n,hn,?_⟩
  let a : Verdict := unpack n
  have bad (e : a.1 = false) :
      (P.alphabet c).Legal a.2.1.1 ∧ Diverges i.T i.Ψ a.2.1 a.2.2 := by
    have g (w : Word) := (h (default,0,w)).choose_spec.2 (by change ¬ a.1 = true; simp [e])
    exact ⟨(g []).1,fun w => (g w).2⟩
  refine ⟨⟨fun e r hr y => ?_,fun ht => ?_⟩,bad⟩
  · obtain ⟨w,hw⟩ := h (r,y,[])
    exact ⟨w,hw.1 e hr⟩
  · change a.1 = true
    cases e : a.1 with
    | true => rfl
    | false =>
      obtain ⟨w,hw⟩ := ht _ (bad e).1 a.2.2
      exact ((bad e).2 w hw).elim

abbrev Candidate (L : Type) := Cut × List L
abbrev Challenge (L : Type) := Cut × L × Witness
abbrev Test (L : Type) := Candidate L × Challenge L × Witness

def test (i : Task) (z : Test L) :=
  (P.alphabet c).Legal z.1.1.1 ∧
  (z.2.1.2.1 ∈ z.1.2 → ¬ Split i.T i.Ψ z.1.1 z.2.1.2.1 z.2.1.2.2) ∧
  (z.2.1.2.1 ∉ z.1.2 → (P.tailSpace c z.1.1).Legal z.2.1.1.1 →
    Split i.T i.Ψ (descend z.1.1 z.2.1.1) z.2.1.2.1 z.2.2)

variable [Primcodable L]

omit [Primcodable L] in
private theorem pull {A B : Type} [Primcodable A] [Primcodable B]
    {R : Task → A → Prop} (h : Checks idx R) (g : B → A) (hg : Computable g) :
    Checks idx (fun i b => R i (g b)) := h.comp (.fixed hg)

private theorem before : Checks idx (fun i (z : Test L) =>
    Split i.T i.Ψ z.1.1 z.2.1.2.1 z.2.1.2.2) :=
  pull splitting (fun z : Test L => (z.1.1,z.2.1.2))
    ((Computable.fst.comp .fst).pair (.comp .snd (.comp .fst .snd)))

private theorem afterTest : Checks idx (fun i (z : Test L) =>
    Split i.T i.Ψ (descend z.1.1 z.2.1.1) z.2.1.2.1 z.2.2) :=
  pull splitting (fun z : Test L => (descend z.1.1 z.2.1.1,z.2.1.2.1,z.2.2))
    ((descend_pr.to_comp.comp (.comp .fst .fst)
    (.comp .fst (.comp .fst .snd))).pair
    ((Computable.fst.comp (.comp .snd (.comp .fst .snd))).pair (.comp .snd .snd)))

private theorem inList : Checks idx (fun _ (z : Test L) => z.2.1.2.1 ∈ z.1.2) :=
  Checks.mem.comp (.fixed ((Computable.snd.comp .fst).pair
    (.comp .fst (.comp .snd (.comp .fst .snd)))))

private theorem rootLegal : Checks idx (fun _ (z : Test L) => (P.alphabet c).Legal z.1.1.1) :=
  legal.comp (.fixed (.comp .fst (.comp .fst .fst)))

private theorem belowLegal : Checks idx (fun _ (z : Test L) =>
    (P.tailSpace c z.1.1).Legal z.2.1.1.1) :=
  pull tailLegal (fun z : Test L => (z.1.1,z.2.1.1.1)) ((Computable.fst.comp .fst).pair
    (.comp .fst (.comp .fst (.comp .fst .snd))))

theorem test_check : Checks idx test :=
  rootLegal.conj ((inList.imp before.neg).conj (inList.neg.imp (belowLegal.imp afterTest)))

def Certified (i : Task) (a : Candidate L) :=
  (P.alphabet c).Legal a.1.1 ∧ Stable i.T i.Ψ a.1 ∧ ∀ k, k ∈ a.2 ↔ k ∈ K i.T i.Ψ a.1

theorem stabilitySearch [Inhabited L] :
    ∃ search : ℕ →. ℕ, RecursiveIn {oracle tot} search ∧
      ∀ i : Task, ∃ n ∈ search (encode i.ix), Certified i (unpack n) := by
  classical
  obtain ⟨search,hs,ok⟩ := (test_check (P := P) (c := c) (D := D) (φ := φ)).piTwo
  refine ⟨search,hs,fun i => ?_⟩
  have good : ∃ a, ∀ b, ∃ w, test i (a,b,w) := by
    obtain ⟨r,hr,g⟩ := lemma310 i.T i.Ψ
    let _ := Fintype.ofFinite L
    let ks := (K i.T i.Ψ r).toFinset.toList
    have mem (k : L) : k ∈ ks ↔ k ∈ K i.T i.Ψ r := by simp [ks]
    refine ⟨(r,ks),?_⟩
    rintro ⟨q,k,w⟩
    by_cases h : k ∉ ks ∧ (P.tailSpace c r).Legal q.1
    · have no : k ∉ K i.T i.Ψ (descend r q) := by
        rw [← g q h.2,← mem]
        exact h.1
      obtain ⟨v,hv⟩ := not_forall.mp no
      exact ⟨v,hr,fun hk => (h.1 hk).elim,fun _ _ => not_not.mp hv⟩
    · exact ⟨default,hr,fun hk => (mem k).mp hk w,fun a b => (h ⟨a,b⟩).elim⟩
  obtain ⟨n,hn,h⟩ := ok i good
  let a : Candidate L := unpack n
  have mem (k : L) : k ∈ a.2 ↔ k ∈ K i.T i.Ψ a.1 := by
    refine ⟨fun hk w => (h (default,k,w)).choose_spec.2.1 hk,fun hk => ?_⟩
    by_contra no
    obtain ⟨v,hv⟩ := h (([],0),k,default)
    exact K_mono i.T i.Ψ (q := ([],0)) List.mem_cons_self hk v
      (hv.2.2 no List.mem_cons_self)
  refine ⟨n,hn,(h default).choose_spec.1,fun q hq => Set.Subset.antisymm
    (K_mono i.T i.Ψ hq) ?_,mem⟩
  intro k hk
  apply (mem k).mp
  by_contra no
  obtain ⟨v,hv⟩ := h (q,k,default)
  exact hk v (hv.2.2 no hq)

end LIS.RestrictionTask
