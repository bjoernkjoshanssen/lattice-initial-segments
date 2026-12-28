module
public import LatticeInitialSegments.DiagramFactors

/-! Coherent source paths for the real machine. A factor needs to
supply only images used by the younger composite. On the true path
that already implies totality. -/
@[expose] public section
namespace LIS.Full.Diagram
open Guess Machine
open scoped Computability
set_option synthInstance.maxSize 2048

variable {p : Publication} {r s : Route} {o v : Node}
  {φ : Map (Stage []) (Stage o)} {ψ : Map (Stage []) (Stage v)}
  {U : Tree (Switch.space o) (Switch.space []) φ}
  {V : Tree (Switch.space v) (Switch.space []) ψ}

/-- The factor is recovered from the same log that supplied its finite
images. Its action on legal words determines the action on every path. -/
theorem Factors.recover (h : Factors p o v r s) (pre : o <+: v)
    (rows : (p.parent s).Unbounded) (a : (p.parent r).Reads U) (b : (p.parent s).Reads V) :
    ∃ Q : Tree (Switch.space v) (Switch.space o) (Stage.transition pre),
      ∀ Y, (Switch.space v).Path Y → U.image (Q.image Y) = V.image Y := by
  obtain ⟨_,m,laws,via⟩ := h
  have mapped (x : Word) (hx : (Switch.space v).Legal x) :
      ∃ z, m.Maps x z ∧ (p.parent r).Maps z (V.node x) := by
    obtain ⟨t,lt⟩ := rows x.length
    exact via hx ⟨t,lt,(b t x lt).symm⟩
  have unbounded : m.Unbounded := by
    intro n
    obtain ⟨_,⟨t,lt,_⟩,_⟩ := mapped _ ((Switch.space v).legal_of_mem ((Switch.space v).zero_mem n))
    exact ⟨t,by simpa using lt⟩
  obtain ⟨Q,read⟩ := RowLog.tree unbounded laws
  refine ⟨Q,fun Y hy => ?_⟩
  rw [← U.comp_image Q hy]
  funext i
  obtain ⟨z,q,u⟩ := mapped _ ((Switch.space v).legal_of_mem ((Switch.space v).mem_level hy (i+1)))
  change (U.node (Q.node (initial Y (i+1)))).getD i 0 = (V.node (initial Y (i+1))).getD i 0
  rw [q.reads read,u.reads a]

variable {q : Policy} {hp : Computable₂ q} {R : Test}

/-- Keep a single choice of source branch at every true depth. The
`reads` field pins that branch to the rows seen by the monitor. -/
structure Paths (T : Trace R hp) where
  G : RealSeq
  follows : Follows hp G
  limit : ∀ j, ∃ t, ∀ s ≥ t, (out q s).getD j 0 = G j
  bound : oracle G ≤ᵀ oracle (Post.jump Post.zero)
  label : ∀ n, Map (Stage []) (Stage (path R n))
  tree : ∀ n, Tree (Switch.space (path R n)) (Switch.space []) (label n)
  reads : ∀ n, ((publication hp).parent (T.survivor n)).Reads (tree n)
  source : ℕ → RealSeq
  legal : ∀ n, (Switch.space (path R n)).Path (source n)
  image : ∀ n, (tree n).image (source n) = G
  step : ∀ n, ∃ Q : Tree (Switch.space (path R (n+1))) (Switch.space (path R n))
    (Stage.transition (path_prefix R (Nat.le_succ n))), Q.image (source (n+1)) = source n

theorem Trace.fuse (T : Trace R hp) (join : ∀ s, Joined (publication hp) (T.book s)) :
    Nonempty (Paths T) := by
  obtain ⟨G,lim,stable,le,all⟩ := T.branches
  choose φ V read branch _ using fun n => (all n).2
  choose Z legal img using branch
  refine ⟨⟨G,lim,stable,le,φ,V,read,Z,legal,img,fun n => ?_⟩⟩
  obtain ⟨_,_,laws⟩ := T.survives (n+1)
  have u := (all (n+1)).1.growth.unbounded laws
  obtain ⟨Q,eq⟩ := (T.factors join n).recover (path_prefix R (Nat.le_succ n)) u
    (read n) (read (n+1))
  refine ⟨Q,(V n).image_inj (Q.image_path (legal _)) (legal n) ?_⟩
  rw [eq _ (legal _),img,img]

end LIS.Full.Diagram
