module
public import LatticeInitialSegments.DiagonalSurvival

/-! Order reflection from the completed rounds. A requirement is
scheduled by depth. We use it only at a completed round whose whole
stack persists, including the data of every intervening writer. -/
@[expose] public section
namespace LIS.Full.Splitting.Priority.Diag
open Guess Machine Cover Encodable
set_option synthInstance.maxSize 4096

variable {C : Routes} {R : Test} {p : Policy} {hp : Computable₂ p} {M : Engine}
  {c : Program} {e t u s : ℕ} {w v : Entries} {x : Word} {b q : Bool}

def Played (C : Routes) (hp : Computable₂ p) (w : Entries) (x : Word) :=
  let n := (bits w).length - 1
  ∃ a, Separates (bits w) n a ∧
    Chosen (monitor C hp w (Guess.request n).1) (bits w,n,a) x

def MeetsD (D : Rounds C R hp) :=
  ∀ s, D.phase (s+1) = false → Played C hp (D.entries (s+1)) (D.input (s+1))

theorem diagonal (D : Rounds C R hp) (done : MeetsD D) (P : Diagram.Paths D.toTrace) :
    P.Diagonal := by
  intro i a b e comp
  obtain ⟨n,le,req⟩ := Guess.request_at i e a.rep b.rep
  obtain ⟨_ | s,lt,eq,fixed,phase⟩ := D.steps.depth (n+1)
  · exact (Nat.not_succ_le_zero _ lt).elim
  have len : (D.entries (s+1)).length = n+1 := by simpa [bits] using congrArg List.length eq
  have sub : i ≤ n+1 := Nat.le_succ_of_le le
  have old : (bits (D.entries (s+1))).take i = path R i := by
    rw [eq]
    have keep := List.prefix_iff_eq_take.mp (path_prefix R sub)
    simpa using keep.symm
  have rt := D.route fixed
  rw [len] at rt
  have earlierRoute := earlier D fixed (i := i) (sub.trans len.ge)
  have link := connected (D.valid (s+1)) (D.positions (s+1)).ready i
  rw [old,eq,rt,earlierRoute] at link
  obtain ⟨unbounded,h,Q,readQ,image⟩ := link.recover P
  have played := done s phase
  unfold Played at played
  simp only [monitor,eq,length_path,Nat.add_sub_cancel,req] at played
  obtain ⟨⟨u,w⟩,ok,chosen⟩ := played
  have big := Nat.lt_of_le_of_lt (Nat.zero_le _) (D.progress s phase)
  have stem := through P (D.positions (s+1)) eq rt big
  apply (eventually_iff (R := R) ⟨i,a⟩ ⟨i,b⟩).mpr
  refine ⟨n+1,sub,sub,?_⟩
  by_contra fail
  have priorEq : prior (path R (n+1)) n = path R i := by
    rw [prior,req,← eq]
    exact old
  obtain ⟨y,cert⟩ := chosen.cert ok req priorEq a.small b.small fail unbounded readQ
  rw [Split.label_rep,Split.label_rep] at cert
  apply defeats_path cert (P.legal _) stem
  rwa [image]

theorem realization {L : Type} [SemilatticeSup L] [BoundedOrder L] (iso : Limit R ≃o L)
    (D : Rounds C R hp) (done : MeetsD D) (P : Diagram.Paths D.toTrace) :
    degree P.G ≤ Post.degreeJump ⊥ ∧ Nonempty (L ≃o Set.Iic (degree P.G)) := by
  constructor
  · change degree P.G ≤ Post.degreeJump (degree Post.zero)
    rw [Post.degreeJump_degree]
    exact P.bound
  have reflect {a b : L} (le : P.interpret iso a ≤ P.interpret iso b) :=
    P.reflects iso (diagonal D done P) le
  let f : L → Set.Iic (degree P.G) := fun a =>
    ⟨P.interpret iso a,((P.interpret iso).monotone le_top).trans (P.top iso).le⟩
  have inj : Function.Injective f := by
    intro a b h
    have eq : P.interpret iso a = P.interpret iso b := congrArg Subtype.val h
    exact le_antisymm (reflect eq.le) (reflect eq.ge)
  have onto : Function.Surjective f := by
    rintro ⟨g,hg⟩
    rw [← range_eq P (D.splitting P) iso] at hg
    obtain ⟨a,rfl⟩ := hg
    exact ⟨a,rfl⟩
  exact ⟨⟨Equiv.ofBijective f ⟨inj,onto⟩,fun {_ _} =>
    ⟨reflect,fun h => (P.interpret iso).monotone h⟩⟩⟩

end LIS.Full.Splitting.Priority.Diag
