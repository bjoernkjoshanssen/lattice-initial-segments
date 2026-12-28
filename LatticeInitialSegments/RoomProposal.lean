module
public import LatticeInitialSegments.RoomStages

/-! The next request made by a growing frame in the actual run.
In particular, negative exits retain the specific smaller label or
the specific input on which divergence is forced. -/
@[expose] public section
namespace LIS.Full.Splitting.Cover
open Guess Dialogue Machine Encodable
attribute [local instance] coding
set_option synthInstance.maxSize 4096

variable {p : Policy} {hp : Computable₂ p} {M : Engine} {j t : ℕ}
  {ps : Pending} {b : Reply} {w : Work} {i : ℕ} {f : Chain}
  {o : Node} {r : Route} {src : Query.Source} {k : Stage o} {x : Word} {n : ℕ}

def shift (src : Query.Source) (s : Word) : Query.Source := (src.1,src.2 ++ s)

theorem shifted (hp : Computable₂ p) (r : Route) (src : Query.Source) (s : Word) :
    observations hp r (shift src s) = (observations hp r src).above s := by
  unfold observations evidence shift Evidence.above
  simp only [List.append_assoc]

inductive Cause (hp : Computable₂ p) (r : Route) (src : Query.Source)
    (k : Stage o) (s : Word) : Option ℕ → ℕ → ℕ → Prop where
  | drop (l : Stage o) (lt : l < k)
      (promise : Respects (table o) [] l (observations hp r (shift src s))) :
      Cause hp r src k s (some (num l)) 0 0
  | diverge (h z : ℕ) (no : ∀ y, (Switch.space o).Legal y → ∀ v,
      ¬ (observations hp r (shift src s)).holds y z v) :
      Cause hp r src k s none h z

def refuse (d : Ticket) (s : Word) (l : Option ℕ) (h z : ℕ) :=
  encode ((d,s,l,h,z) : Refusal)

theorem resume_save (f : Chain) (i : ℕ) (b : Reply) (w : Work) (r : Route)
    (src : Query.Source) (a : Request (Stage o)) :
    resume (save (address f i b w) r src a) = (f,i,b,w) := by
  unfold resume
  exact unpack_encode _

/-- The preceding instruction has chosen this writer. Enter it, run
the monitored dialogue until its permanent exit, and inspect the actual
next instruction. An older request follows in either case. -/
theorem Local.propose (here : Local hp t i r src k x) (H : Handler M j p)
    (first : At hp t ps (i :: active f) (beginCall j
      (save (address f i b w) r src ((publication hp).rows i t,x,n,k)))) :
    let l := (publication hp).rows i t
    let d := save (address f i b w) r src (l,x,n,k)
    let y := src.2 ++ read l x
    ∃ u, t < u ∧ out p u = out p t ∧
      ((∃ rows, Batch (table o) l x (max l.length n) k (observations hp r src) rows ∧
        At hp u ((i,l) :: ps) (active f) (down j
          (f,y,src.2.length + demand rows (max l.length n),b,rows.drop l.length :: w))) ∨
       (∃ s a h z, read l x <+: s ∧ (Switch.space o).Legal s ∧ Cause hp r src k s a h z ∧
        At hp u [] (active f) (down j
          (f,y,src.2.length + s.length,(b.1,some (refuse d s a h z)),[])))) := by
  intro l d y
  obtain ⟨same,start⟩ := first.enter H
  obtain ⟨u,ret⟩ := Engine.finish H.yes hp (a := (l,x,n,k)) (here.all t)
    here.legal here.len start.clean (start.next.eq (Nat.zero_ne_add_one 3))
  let v := top (history p u)
  have next : p u (run p u) = follow j d (M.result v) :=
    (H.exit u _ (congrArg Prod.fst ret.key) ret.negative).trans
      (congrArg (fun a => follow j a (M.result v)) ret.data)
  have exit : At hp u
      (bif (Machine.ask r (M.codes o) src (numbered (M.typed (l,x,n,k) (tape v)))).isSome
        then [] else ((i,l) :: ps)) (active f)
      (follow j d (numbered (M.typed (l,x,n,k) (tape v)))) := by
    rw [← ret.output]
    refine ⟨ret.clean,?_,fun _ => next⟩
    rw [ret.pile,ret.question,freeze,start.pile]
    cases (Machine.ask r (M.codes o) src (M.result v)).isSome <;> rfl
  refine ⟨u,lt_trans (Nat.lt_succ_self t) ret.later,ret.same.trans same,?_⟩
  have status : Result (table o) (l,x,n,k) (observations hp r src)
      True (M.typed (l,x,n,k) (tape v)) := ret.status
  unfold Result at status
  generalize M.typed (l,x,n,k) (tape v) = cmd at exit status
  have data : resume d = (f,i,b,w) := resume_save _ _ _ _ _ _ _
  cases status with
  | done rows ok =>
    refine .inl ⟨rows,ok,?_⟩
    unfold follow at exit
    rw [data] at exit
    exact exit
  | wait no => exact (no here.current).elim
  | split s a pre hs lt room no =>
    refine .inr ⟨s,some (num a),0,0,pre,hs,.drop a lt ?_,?_⟩
    · rw [shifted]
      exact fun _ _ hx hy _ _ eq => no trivial (Tail.of_legal hx room) (Tail.of_legal hy room) eq
    · unfold follow at exit
      rw [data] at exit
      exact exit
  | converge s h z pre hs _ room no =>
    refine .inr ⟨s,none,h,z,pre,hs,.diverge h z ?_,?_⟩
    · rw [shifted]
      exact fun q hq => no trivial q (Tail.of_legal hq room)
    · unfold follow at exit
      rw [data] at exit
      exact exit

end LIS.Full.Splitting.Cover
