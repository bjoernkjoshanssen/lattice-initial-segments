module
public import LatticeInitialSegments.ExtensionPolicy
public import LatticeInitialSegments.TotalityDegree
public import LatticeInitialSegments.Actions

/-! Run a partial 0′-recursive action without a jump oracle. A trial specifies
a finite use and a stage of the jump approximation. It fails if the finite
computation has no answer or if a later approximation changes below the use.
Failure is a positive finite question, independent of the publication log. -/
@[expose] public section
namespace LIS.Full.TrialJump
open Encodable FiniteUse

abbrev Input := ℕ × ℕ

def tape (n t : ℕ) := Post.approx n.unpair.1 (initial Post.zero (n.unpair.2 + t))

def result (e : ℕ) (x : Input) := (numbered e).eval (x.1,tape x.2 0)

def value (e : ℕ) (x : Input) := (result e x).getD 0

def fails (e : ℕ) (x : Input) (_ : List Rows) (w : Query.Answer) :=
  result e x = none ∨ tape x.2 w.2.1 ≠ tape x.2 0

def Valid (e : ℕ) (x : Input) := ∀ w, ¬ fails e x [] w

theorem tape_pr : Primrec₂ tape := by
  have z : Primrec (initial Post.zero) :=
    Primrec.list_map (g := fun _ _ => 0) Primrec.list_range (.const 0)
  exact Post.approx_pr.comp (Code.size_pr.comp .fst)
    (z.comp (Primrec.nat_add.comp (Code.bits_pr.comp .fst) .snd))

theorem result_pr (e : ℕ) : Primrec (result e) :=
  numbered_pr.comp ((Primrec.const e).pair (Primrec.fst.pair (tape_pr.comp .snd (.const 0))))

theorem value_pr (e : ℕ) : Primrec (value e) :=
  Primrec.option_getD.comp (result_pr e) (.const 0)

theorem monitor (e : ℕ) : ∃ c, Query.Accepts c (fails e) := by
  apply Query.compile
  apply Checks.fixed
  have n : Primrec (fun z : Input × List Rows × Query.Answer => z.1.2) := .comp .snd .fst
  have u : Primrec (fun z : Input × List Rows × Query.Answer => z.2.2.2.1) :=
    .comp .fst (.comp .snd (.comp .snd .snd))
  exact (Primrec.eq.comp ((result_pr e).comp .fst) (.const none)).or
    (Primrec.eq.comp (tape_pr.comp n u) (tape_pr.comp n (.const 0))).not

variable {e i n : ℕ}

theorem Valid.sound (h : Valid e (i,n)) :
    ∃ k, (numbered e).eval (i,initial (Post.jump Post.zero) k) = some (value e (i,n)) := by
  obtain ⟨s,stable⟩ := Post.settle Post.zero n.unpair.1
  obtain ⟨someVal,same⟩ := not_or.mp (h ([],s,[]))
  have eq : tape n s = tape n 0 := by_contra (fun ne => same ne)
  have real : tape n 0 = initial (Post.jump Post.zero) n.unpair.1 :=
    eq.symm.trans (stable _ (Nat.le_add_left s _))
  refine ⟨n.unpair.1,?_⟩
  rw [← real]
  change result e (i,n) = some ((result e (i,n)).getD 0)
  cases g : result e (i,n) with
  | none => exact (someVal g).elim
  | some _ => rfl

theorem exists_valid {k a : ℕ}
    (ans : (numbered e).eval (i,initial (Post.jump Post.zero) k) = some a) :
    ∃ n, Valid e (i,n) := by
  obtain ⟨s,stable⟩ := Post.settle Post.zero k
  have eq (t : ℕ) : tape (Nat.pair k s) t = initial (Post.jump Post.zero) k := by
    simpa only [tape,Nat.unpair_pair,Nat.add_zero] using stable (s+t) (Nat.le_add_right _ _)
  refine ⟨Nat.pair k s,?_⟩
  intro w
  simp only [fails,result,eq,ans,reduceCtorEq,ne_eq,not_true_eq_false,or_self,not_false_eq_true]

/-- All inputs share one ordinary finite functional. Which inputs carry a
termination promise is external to the simulation. -/
theorem program {I : Type*} {A B : Type} [Primcodable A] [Primcodable B]
    {ix : I → A} {R : I → B → Prop} (act : Action (Post.jump Post.zero) ix R) :
    ∃ e, ∀ i, (∃ n, Valid e (encode (ix i),n)) ∧
      ∀ n, Valid e (encode (ix i),n) → ∃ b, value e (encode (ix i),n) = encode b ∧ R i b := by
  obtain ⟨p,hp,ok⟩ := act
  obtain ⟨M,hm,sim⟩ := Simulates.of_recursive (RecursiveIn.iff_nat.mp hp)
  obtain ⟨e,he⟩ := machine_index hm
  refine ⟨e,fun i => ?_⟩
  obtain ⟨b,hb,good⟩ := ok i
  obtain ⟨k,hk⟩ := (sim _).complete hb
  obtain ⟨m,a,ha⟩ := FiniteUse.halts (X := Post.jump Post.zero) he (hk k le_rfl)
  refine ⟨exists_valid ha,?_⟩
  intro n hn
  obtain ⟨j,hj⟩ := hn.sound
  obtain ⟨_,r⟩ := FiniteUse.sound he hj
  exact ⟨b,Part.mem_unique ((sim _).sound r) hb,good⟩

end LIS.Full.TrialJump
