module
public import LatticeInitialSegments.Avoidance
public import LatticeInitialSegments.HaltingApprox

/-! A single TOT search for (N), uniform across all labels and schedules.
Return a legal stem whose proposed disagreement is at least as good as
each competitor in the limit. If none exists any legal stem works. -/
@[expose] public section
namespace LIS.Guess.AvoidanceSearch
open Encodable FiniteUse

abbrev Description := Program × Program × ℕ × Program

structure Task where
  E : Condition
  ix : Description
  width : Index ix.1 E.src.width
  schedule : Index ix.2.2.2 E.c.stage
  nodes : Index ix.2.1 E.tree.node

def Task.Ψ (i : Task) := numbered i.ix.2.2.1

abbrev Candidate := Word × ℕ × ℕ
abbrev Trial := Candidate × (Candidate × ℕ) × ℕ

def bad (i : Task) (w : Candidate) (b : ℕ) :=
  i.E.src.Legal w.1 ∧ i.Ψ.eval (w.2.1,i.E.tree.node w.1) = some w.2.2 ∧ w.2.2 ≠ b

def wins (i : Task) (z : Trial) :=
  i.E.src.Legal z.1.1 ∧ z.2.1.2 ≤ z.2.2 ∧
    (bad i z.2.1.1 (haltsAt z.2.1.1.2.1 z.2.2) → bad i z.1 (haltsAt z.1.2.1 z.2.2))

private theorem legal : Checks Task.ix (fun i w => i.E.src.Legal w) := by
  have width : Uniform Task.ix (fun i => i.E.src.width) := .fromIndex .fst Task.width
  have h : Uniform Task.ix (fun i => i.E.src.level) := by
    have u : Uniform Task.ix (fun _ => @id (ℕ × ℕ × List Word)) := .input
    have g := Uniform.iterate (f := fun _ (_ : ℕ) => [[]])
      (step := fun i _ n xs => Space.expand (i.E.src.width n) xs)
      (Uniform.constant _) (Uniform.apply₂ Space.expand_pr.to_comp
        (width.comp u.right.left) u.right.right)
    exact g.comp (Uniform.input.pair Uniform.input)
  exact Checks.member Uniform.input (h.comp (.fixed Computable.list_length))

private theorem checkBad : Checks Task.ix
    (fun i (z : Candidate × ℕ) => bad i z.1 (haltsAt z.1.2.1 z.2)) := by
  have nodes : Uniform Task.ix (fun i => i.E.tree.node) :=
    .fromIndex (.comp .fst .snd) Task.nodes
  have ev : Uniform Task.ix (fun i => i.Ψ.eval) :=
    ⟨_,(numbered_pr.to_comp.comp
      ((Computable.fst.comp ((Computable.snd.comp .snd).comp .fst)).pair .snd)).partrec,fun _ _ => rfl⟩
  have inp : Uniform Task.ix (fun _ => @id (Candidate × ℕ)) := .input
  have y := inp.left.right.left
  have a := inp.left.right.right
  exact (legal.comp inp.left.left).conj
    ((Checks.eq (ev.comp (y.pair (nodes.comp inp.left.left)))
      (Uniform.apply₁ Computable.option_some a)).conj
      (Checks.eq a (Uniform.apply₂ haltsAt_pr.to_comp y inp.right)).neg)

theorem checkWins : Checks Task.ix wins := by
  have inp : Uniform Task.ix (fun _ => @id Trial) := .input
  have l : Checks Task.ix (fun _ (z : Trial) => z.2.1.2 ≤ z.2.2) :=
    .fixed (Primrec.nat_le.comp (.comp .snd (.comp .fst .snd)) (.comp .snd .snd))
  exact (legal.comp inp.left.left).conj (l.conj
    ((checkBad.comp (inp.right.left.left.pair inp.right.right)).imp
      (checkBad.comp (inp.left.pair inp.right.right))))

def wrong (i : Task) (w : Candidate) := bad i w (halts w.2.1)

theorem wins_iff (i : Task) (w : Candidate) :
    (∀ b, ∃ t, wins i (w,b,t)) ↔
      i.E.src.Legal w.1 ∧ ∀ v, wrong i v → wrong i w := by
  constructor
  · intro h
    refine ⟨(h default).choose_spec.1,fun v hv => ?_⟩
    obtain ⟨a,u⟩ := haltsAt_limit w.2.1
    obtain ⟨b,r⟩ := haltsAt_limit v.2.1
    obtain ⟨t,_,l,g⟩ := h (v,max a b)
    change max a b ≤ t at l
    simp only [u t (by omega),r t (by omega)] at g
    exact g hv
  · rintro ⟨hw,h⟩ ⟨v,n⟩
    obtain ⟨a,u⟩ := haltsAt_limit w.2.1
    obtain ⟨b,r⟩ := haltsAt_limit v.2.1
    let t := max n (max a b)
    refine ⟨t,hw,le_max_left _ _,?_⟩
    simp only [u t (by unfold t; omega),r t (by unfold t; omega)]
    exact h v

theorem search :
    ∃ s : ℕ →. ℕ, RecursiveIn {oracle tot} s ∧ ∀ i : Task,
      ∃ n ∈ s (encode i.ix), ∃ hx : i.E.src.Legal (unpack (A := Candidate) n).1,
        (i.E.restrict _ hx 0).Avoids i.Ψ halts := by
  obtain ⟨s,hs,g⟩ := checkWins.piTwo
  refine ⟨s,hs,fun i => ?_⟩
  have good : ∃ w, ∀ b, ∃ t, wins i (w,b,t) := by
    by_cases h : ∃ w, wrong i w
    · obtain ⟨w,hw⟩ := h
      exact ⟨w,(wins_iff i w).mpr ⟨hw.1,fun _ _ => hw⟩⟩
    · exact ⟨([],0,0),(wins_iff _ _).mpr
        ⟨i.E.src.zero_mem 0,fun v hv => (h ⟨v,hv⟩).elim⟩⟩
  obtain ⟨n,hn,p⟩ := g i good
  obtain ⟨hx,u⟩ := (wins_iff i _).mp p
  refine ⟨n,hn,hx,?_⟩
  by_cases h : wrong i (unpack n)
  · exact Condition.avoid_disagreement hx h.2.1 h.2.2
  · apply Condition.Avoids.mono _ (i.E.restrict_refines _ hx 0)
    apply Condition.avoid_agreement halts_not_computable
    rintro ⟨x,l,y,a,e,d⟩
    exact h (u (x,y,a) ⟨l,e,d⟩)

end LIS.Guess.AvoidanceSearch
