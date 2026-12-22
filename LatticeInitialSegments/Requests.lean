module
public import LatticeInitialSegments.DiagonalFactor

/-! Schedule every potential reduction after the relevant level is saved.
The diagonal restriction goes first, so (N), (S) and (E) all refine it. -/
@[expose] public section
namespace LIS.Guess
open Encodable

abbrev Request := ℕ × ℕ × Word × Word

def request (n : ℕ) : Request := (n.unpair.1,unpack n.unpair.2)

theorem request_pr : Primrec request := Code.size_pr.pair (unpack_pr.comp Code.bits_pr)

/-- Once the saved and current guesses are known, the decision to run
the diagonal search uses only finite data. -/
def active (z : Node × Node × ℕ) :=
  let q := request z.2.2
  Small z.1 q.2.2.1 ∧ Small z.1 q.2.2.2 ∧ ¬ Below z.2.1 q.2.2.1 q.2.2.2

theorem active_pr : PrimrecPred active := by
  have xy : Primrec (fun z : Node × Node × ℕ => (request z.2.2).2.2) :=
    .comp .snd (.comp .snd (request_pr.comp (.comp .snd .snd)))
  have x := Primrec.fst.comp xy
  have y := Primrec.snd.comp xy
  exact (smallPR .fst x).and ((smallPR .fst y).and (belowPR (.comp .fst .snd) x y).not)

theorem request_at (i e : ℕ) (x y : Word) :
    ∃ n ≥ i, request n = (i,e,x,y) :=
  ⟨Nat.pair i (encode (e,x,y)),Nat.left_le_pair _ _,by simp only [request,Nat.unpair_pair,unpack_encode]⟩

def Respond (s : ℕ →. ℕ) (q : Request) (w : History) (E F : Condition) :=
  ∀ v j A, Saved w v j A → v.length = q.1 →
    ∀ (hx : Small A.o q.2.2.1) (hy : Small A.o q.2.2.2), ¬ Below E.o q.2.2.1 q.2.2.2 →
      Condition.Uses s A E F (Stage.ofWord _ _ hx) (Stage.ofWord _ _ hy)
        (FiniteUse.numbered q.2.1)

theorem respond {s : ℕ →. ℕ} (ok : Diagonal.Procedure s) (q : Request)
    {w : History} {E : Condition} (fit : Fits w E) :
    ∃ F : Condition, F.o = E.o ∧ E.Refines F ∧ Respond s q w E F := by
  by_cases h : ∃ v j A, Saved w v j A ∧ v.length = q.1 ∧
      Small A.o q.2.2.1 ∧ Small A.o q.2.2.2 ∧ ¬ Below E.o q.2.2.1 q.2.2.2
  · obtain ⟨v,j,A,p,l,hx,hy,bad⟩ := h
    obtain ⟨F,e,r,u⟩ := Condition.diagonalize ok (fit.previous _ _ _ p).2.1 hx hy bad
      q.2.1
    refine ⟨F,e,r,?_⟩
    intro v' j' A' p' l' _ _ _
    obtain rfl := saved_unique p p' (l.trans l'.symm)
    exact u
  · refine ⟨E,rfl,Condition.refl _,?_⟩
    exact fun v j A p l hx hy b => (h ⟨v,j,A,p,l,hx,hy,b⟩).elim

def diagonalReq (s : ℕ →. ℕ) : Requirement :=
  fun w E F => Respond s (request (w.length - 1)) w E F

/-- The intermediate tree is recorded so that the two searches receive
their own input conditions. -/
def allReq (s g : ℕ →. ℕ) : Requirement := fun w E F =>
  ∃ U : Condition, U.o = E.o ∧ E.Refines U ∧ diagonalReq s w E U ∧
    U.Refines F ∧ AvoidanceSearch.numberedReq g w U F

theorem all_ok {s g : ℕ →. ℕ} (hs : Diagonal.Procedure s) (hg : AvoidanceSearch.Procedure g) :
    Admissible (allReq s g) := by
  intro w E fit
  obtain ⟨U,e,r,d⟩ := respond hs (request (w.length - 1)) fit
  obtain ⟨F,f,t,l,h⟩ := AvoidanceSearch.admissible hg w U (fit.strengthen e r)
  exact ⟨F,f.trans e,r.trans t,lt_of_le_of_lt r.roots.length_le l,U,e,r,d,t,h⟩

theorem all_diagonal (s g : ℕ →. ℕ) :
    ∀ w E F, allReq s g w E F → diagonalReq s w E F := by
  rintro w E F ⟨U,_,_,d,t,_⟩ v j A p l hx hy b
  exact (d v j A p l hx hy b).mono t

theorem all_numbered (s g : ℕ →. ℕ) :
    ∀ w E F, allReq s g w E F → requirements halts FiniteUse.numbered w E F := by
  rintro w E F ⟨U,_,_,_,_,h⟩
  exact AvoidanceSearch.implements g w U F h

end LIS.Guess
