module
public import LatticeInitialSegments.DiagramCall
public import LatticeInitialSegments.RankedStability
public import LatticeInitialSegments.StackBranch

/-! Extract surviving routes from any realization of the logical rounds.
The witnesses are real, sound stages. There is no computability assumption
on their selection, on the survivors or on the true path. -/
@[expose] public section
namespace LIS.Full.Diagram
open Guess Machine
open scoped Computability
set_option synthInstance.maxSize 2048

variable {p : Policy} {hp : Computable₂ p} {R : Test}

structure Trace (R : Test) (hp : Computable₂ p) where
  time : ℕ → ℕ
  book : ℕ → Book
  flag : ℕ → Bool
  increasing : StrictMono time
  rounds : Ranked.Projects R (fun s => (book s).1) flag
  clean : ∀ s, (watch (publication hp)).Sound (history p (time s))
  aligned : ∀ s, Aligned (publication hp) (book s) (out p (time s))
  growth : ∀ n, ∃ s, n < (out p (time s)).length

namespace Trace
variable (T : Trace R hp)

theorem large (n k : ℕ) : ∃ s ≥ k, n < (out p (T.time s)).length := by
  obtain ⟨s,gt⟩ := T.growth n
  have pos : 0 < T.time s := Nat.pos_of_ne_zero fun e => by
    rw [e] at gt
    exact (Nat.not_lt_zero n) gt
  have kept := sound_top hp (T.clean s) pos
  obtain ⟨t,stable⟩ := kept.eventually
  exact ⟨max k t,le_max_left _ _,gt.trans_le (stable _ ((le_max_right k t).trans
    (T.increasing.id_le _))).length_le⟩

include T in
theorem progress : Progress hp := by
  intro n
  obtain ⟨s,le,gt⟩ := T.large n 1
  exact ⟨_,sound_top hp (T.clean s) (le.trans (T.increasing.id_le s)),gt⟩

/-- The next permanent bit stores the entire preceding route. Future
corrections below that bit preserve this description literally. -/
theorem exists_stable (n : ℕ) :
    ∃ r k, ∀ s ≥ k, n < (T.book s).1.length ∧
      (bits (T.book s).1).take n = path R n ∧ route (T.book s) n = r := by
  obtain ⟨k,_,eq,later,_⟩ := T.rounds.depth (n+1)
  change bits (T.book k).1 = path R (n+1) at eq
  have len : (T.book k).1.length = n+1 := by simpa [bits] using congrArg List.length eq
  have lt : n < (T.book k).1.length := by omega
  refine ⟨route (T.book k) n,k,fun s le => ?_⟩
  have pre : (T.book k).1 <+: (T.book s).1 := later s le
  have sub := ((path_prefix R (Nat.le_succ n)).trans
    (show path R (n+1) <+: bits (T.book s).1 by rw [← eq]; exact pre.map _))
  refine ⟨lt.trans_le pre.length_le,?_,?_⟩
  · simpa using (List.prefix_iff_eq_take.mp sub).symm
  · simp only [route,List.getElem?_eq_getElem lt,List.getElem?_eq_getElem
      (lt.trans_le pre.length_le),Option.getD_some,pre.getElem lt]

noncomputable def survivor (n : ℕ) := (T.exists_stable n).choose

theorem stable (n : ℕ) :
    ∃ k, ∀ s ≥ k, n < (T.book s).1.length ∧
      (bits (T.book s).1).take n = path R n ∧ route (T.book s) n = T.survivor n :=
  (T.exists_stable n).choose_spec

theorem survives (n : ℕ) :
    Survives hp (T.survivor n) (Switch.space (path R n)) ∧
      ∃ φ : Map (Stage []) (Stage (path R n)), ((publication hp).parent (T.survivor n)).Laws
        (Switch.space (path R n)) (Switch.space []) φ := by
  obtain ⟨k,h⟩ := T.stable n
  have here (s : ℕ) (hs : k ≤ s) :
      Located (publication hp) (path R n) (T.survivor n) (out p (T.time s)) := by
    rw [← (h s hs).2.1,← (h s hs).2.2]
    exact (T.aligned s n).1
  refine ⟨?_,(here k le_rfl).1⟩
  intro i
  obtain ⟨s,le,gt⟩ := T.large i (k+1)
  obtain ⟨x,hx,seen⟩ := (here s (by omega)).2
  exact ⟨_,x,sound_top hp (T.clean s) ((show 0 < s by omega).trans_le
    (T.increasing.id_le s)),gt,hx,seen⟩

theorem branches :
    ∃ G, Follows hp G ∧ (∀ j, ∃ t, ∀ s ≥ t, (out p s).getD j 0 = G j) ∧
      oracle G ≤ᵀ oracle (Post.jump Post.zero) ∧
      ∀ n, Survives hp (T.survivor n) (Switch.space (path R n)) ∧
        ∃ (φ : Map (Stage []) (Stage (path R n)))
          (U : Tree (Switch.space (path R n)) (Switch.space []) φ),
          ((publication hp).parent (T.survivor n)).Reads U ∧ U.Branch G ∧
          ∀ Ψ, (observed ((publication hp).parent (T.survivor n)).rows Ψ).Realizes U Ψ := by
  obtain ⟨G,lim,stable,le⟩ := T.progress.limit
  refine ⟨G,lim,stable,le,fun n => ?_⟩
  obtain ⟨surv,φ,laws⟩ := T.survives n
  exact ⟨surv,φ,surv.branch lim laws⟩

end Trace
end LIS.Full.Diagram
