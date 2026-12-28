module
public import LatticeInitialSegments.RoomOccurrence

/-! What the global priority argument must supply for splitting.
A surviving writer may be arbitrarily far down the finite stacks.
A permanent divergence cone rules out totality without any assumption
that its parent is total. -/
@[expose] public section
namespace LIS.Full.Splitting.Cover
open Guess Machine
set_option synthInstance.maxSize 4096

variable {p : Policy} {hp : Computable₂ p} {t : ℕ} {f g : Chain} {o v : Node} {x : Word}
  {i : ℕ} {src : Query.Source} {k : Stage o} {C : Routes}

/-- Arbitrarily long permanent commitments made with this suffix of
the stack. The younger frames can vary on every visit. -/
def Recurrent (hp : Computable₂ p) (part : Chain) :=
  ∀ m, ∃ t f v x, part <:+ f ∧ Position hp t f v x ∧ m < (out p t).length

theorem Position.kept (h : Position hp t f o x) {m : ℕ} (big : m < (out p t).length) :
    Kept hp (top (history p t)) := by
  apply sound_top hp h.clean
  cases t with
  | zero => exact (Nat.not_lt_zero m big).elim
  | succ => exact Nat.succ_pos _

theorem Recurrent.secured (h : Recurrent hp (occurrence C g i src k)) :
    Secured (table o) hp (C.route g) src i k := by
  intro m
  obtain ⟨t,f,v,y,mem,pos,big⟩ := h m
  obtain ⟨_,⟨_,a,here,seen⟩,_⟩ := pos.ready.occurrence mem
  rw [← pos.aligned] at seen
  exact ⟨_,a,t,pos.kept big,big,here.legal,here.len,here.covered,seen⟩

theorem Ready.suffix (h : Ready hp t f v x) (mem : g <:+ f) :
    ∃ u y, Ready hp t g u y ∧ image p t g y = image p t f x := by
  induction h with
  | root h =>
    have e : g = [] := by simpa using mem
    subst g
    exact ⟨_,_,.root h,rfl⟩
  | switch b h old ih =>
    rcases List.suffix_cons_iff.mp mem with rfl|le
    · exact ⟨_,_,.switch b h old,rfl⟩
    · exact ih le
  | cone b h old ih =>
    rcases List.suffix_cons_iff.mp mem with rfl|le
    · exact ⟨_,_,.cone b h old,rfl⟩
    · exact ih le
  | grow here old ih =>
    rcases List.suffix_cons_iff.mp mem with rfl|le
    · exact ⟨_,_,.grow here old,rfl⟩
    · exact ih le

theorem Ready.onCone {a : Word} (h : Ready hp t (restrict o a :: g) v x) :
    (Switch.space o).Legal x ∧ Ready hp t g o (a ++ x) := by
  cases h with
  | cone _ legal old => exact ⟨legal,old⟩

/-- Use a single long commitment and its finite map witness at the
input named by the unanswered convergence question. -/
theorem Cause.not_total {s G Y} {h z : ℕ}
    (why : Cause hp (C.route g) src k s none h z)
    (keep : Recurrent hp (restrict o (src.2 ++ s) :: g)) (lim : Follows hp G) :
    ¬ (FiniteUse.numbered src.1).Computes G Y := by
  intro total
  obtain ⟨m,eval⟩ := total z
  obtain ⟨t,f,v,y,mem,pos,big⟩ := keep m
  obtain ⟨_,a,ready,eq⟩ := pos.ready.suffix mem
  obtain ⟨legal,old⟩ := ready.onCone
  have seen := old.maps C
  change image p t g ((src.2 ++ s) ++ a) = _ at eq
  rw [eq,← pos.aligned] at seen
  have pre : initial G m <+: out p t := by
    have e : initial G (out p t).length = out p t := lim _ (pos.kept big)
    exact e ▸ initial_prefix G big.le
  obtain ⟨u,bound,hit⟩ := seen
  have run := (FiniteUse.numbered src.1).persists pre eval
  rw [← hit] at run
  cases why with
  | diverge _ _ no =>
    exact no a legal _ ⟨(u,_),List.prefix_refl _,bound,run⟩

variable {R : Test} {T : Diagram.Trace R hp} (P : Diagram.Paths T)

theorem capture {n : ℕ} {k : Stage (path R n)} {Y : RealSeq}
    (keep : Recurrent hp (occurrence C g i src k))
    (atDepth : Ready hp t f (path R n) x) (mem : occurrence C g i src k <:+ f)
    (route : C.route f = T.survivor n)
    (computes : (FiniteUse.numbered src.1).Computes P.G Y) :
    degree Y = P.theta ⟨n,k⟩ := by
  obtain ⟨_,⟨⟨φ,laws⟩,a,here,_⟩,fac⟩ := atDepth.occurrence mem
  have factor := fac rfl
  rw [route] at factor
  exact P.capture keep.secured here.base laws here.all (t₀ := t)
    (Nat.zero_lt_of_lt here.len) here.promise factor computes

/-- A statement about the eventual outcomes of attempts, independent
of the degrees of the functionals' outputs. -/
def Settled (C : Routes) (T : Diagram.Trace R hp) (e : ℕ) :=
  (∃ (o : Node) (g : Chain) (k : Stage o) (a s : Word) (h z : ℕ),
    Cause hp (C.route g) (e,a) k s none h z ∧
    Recurrent hp (restrict o (a ++ s) :: g)) ∨
  (∃ (n : ℕ) (g : Chain) (k : Stage (path R n)) (i : ℕ) (a : Word),
    Recurrent hp (occurrence C g i (e,a) k) ∧
    ∃ t f x, Ready hp t f (path R n) x ∧ occurrence C g i (e,a) k <:+ f ∧
      C.route f = T.survivor n)

theorem splitting (h : ∀ e, Settled C T e) : P.Splitting := by
  intro e Y computes
  rcases h e with ⟨_,_,_,_,_,_,_,why,keep⟩|⟨n,g,k,i,a,keep,t,f,x,ready,mem,eq⟩
  · exact (why.not_total keep P.follows computes).elim
  · exact ⟨n,k,capture P keep ready mem eq computes⟩

end LIS.Full.Splitting.Cover
