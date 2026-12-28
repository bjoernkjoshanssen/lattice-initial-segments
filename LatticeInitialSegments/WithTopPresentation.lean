module
public import LatticeInitialSegments.IntervalPresentation

/-! Adding a new greatest element preserves jump presentability.
Name zero denotes the new top and name i+1 denotes the old name i.
The old greatest element need not have a distinguished index. -/
@[expose] public section
namespace LIS
open Guess Post

variable {L : Type} [SemilatticeSup L] [BoundedOrder L] {X : RealSeq}

namespace Guess.JumpPresentation

def raised (S : JumpPresentation X L) : ℕ → WithTop L
  | 0 => ⊤
  | i+1 => S.val i

private def previous (i : ℕ) := Nat.pair i.unpair.1.pred i.unpair.2.pred

private theorem previous_pr : Primrec previous :=
  Primrec₂.natPair.comp (Primrec.pred.comp Code.size_pr) (Primrec.pred.comp Code.bits_pr)

private def compareAt (e i : ℕ) (w : Word) :=
  if i.unpair.2 = 0 then 0 else if i.unpair.1 = 0 then 1
  else hit (Nat.pair e (previous i)) w

private theorem compareAt_pr (e : ℕ) : Primrec₂ (compareAt e) :=
  Primrec.ite (Primrec.eq.comp (Code.bits_pr.comp .fst) (.const 0)) (.const 0)
    (Primrec.ite (Primrec.eq.comp (Code.size_pr.comp .fst) (.const 0)) (.const 1)
      (hit_pr.comp (Primrec₂.natPair.comp (.const e) (previous_pr.comp .fst)) .snd))

theorem raised_order (S : JumpPresentation X L) : CE (jump X) (nameOrder S.raised) := by
  obtain ⟨e,eq⟩ := S.order_ce.index
  apply exists_ce (recPrefix Code.size_pr.to_comp Code.bits_pr.to_comp
    (compareAt_pr e).to_comp (jump X))
  intro i
  simp only [Code.size,Code.bits,Nat.unpair_pair,compareAt,nameOrder,previous]
  cases i.unpair.2 with
  | zero => simp [raised]
  | succ b =>
    cases i.unpair.1 with
    | zero => simp [raised]
    | succ a =>
      simpa [nameOrder,Halt,raised] using eq (Nat.pair a b)

def liftJoin (i v : ℕ) :=
  if i.unpair.1 = 0 then 0 else if i.unpair.2 = 0 then 0 else v+1

def raisedJoin (S : JumpPresentation X L) (a b : ℕ) :=
  liftJoin (Nat.pair a b) (S.join a.pred b.pred)

theorem raised_join (S : JumpPresentation X L) : Rec (jump X) (operation S.raisedJoin) := by
  have c : Primrec (fun k : ℕ => liftJoin k.unpair.1 k.unpair.2) :=
    Primrec.ite (Primrec.eq.comp (Code.size_pr.comp Code.size_pr) (.const 0)) (.const 0)
      (Primrec.ite (Primrec.eq.comp (Code.bits_pr.comp Code.size_pr) (.const 0)) (.const 0)
        (Primrec.succ.comp Code.bits_pr))
  refine (Oracle.comp (Oracle.liftComp c.to_comp) (Oracle.pair (Oracle.liftComp Computable.id)
    (Oracle.comp S.join_rec (Oracle.liftComp previous_pr.to_comp)))).of_eq ?_
  intro i
  simp [operation,raisedJoin,previous,oracle]

def withTop (S : JumpPresentation X L) : JumpPresentation X (WithTop L) where
  val := S.raised
  onto := by
    intro a
    induction a using WithTop.recTopCoe with
    | top => exact ⟨0,rfl⟩
    | coe a =>
      obtain ⟨i,rfl⟩ := S.onto a
      exact ⟨i+1,rfl⟩
  join := S.raisedJoin
  join_spec := by
    intro a b
    cases a <;> cases b <;> simp [raisedJoin,liftJoin,raised,S.join_spec,WithTop.coe_sup]
  order_ce := S.raised_order
  join_rec := S.raised_join

end Guess.JumpPresentation

theorem SigmaTwoPresentable.withTop {x : TotalDegree} (h : SigmaTwoPresentable x L) :
    SigmaTwoPresentable x (WithTop L) := by
  obtain ⟨X,rfl,⟨S⟩⟩ := h
  exact ⟨X,rfl,⟨S.withTop⟩⟩

end LIS
