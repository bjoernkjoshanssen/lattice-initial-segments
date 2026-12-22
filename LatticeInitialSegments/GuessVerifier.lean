module
public import LatticeInitialSegments.GuessCertificate

/-! The finite guess tree and the tests for numbered presentations are
primitive recursive. No test of truth along the infinite path is used. -/
@[expose] public section
namespace LIS.Guess
open Code
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]

private theorem each {f : X → List Y} {r : X → Y → Prop} (hf : Primrec f)
    (h : PrimrecPred fun z : Y × X => r z.2 z.1) :
    PrimrecPred fun x => ∀ a ∈ f x, r x a := by
  have g : PrimrecRel (fun y x => r x y) := h
  exact g.forall_mem_list.comp hf Primrec.id

private theorem allFin {n : X → ℕ} {r : X → ℕ → Prop} (hn : Primrec n)
    (h : PrimrecPred fun z : ℕ × X => r z.2 z.1) :
    PrimrecPred fun x => All (n x) (r x) :=
  (each (r := r) (Primrec.list_range.comp hn) h).of_eq (by simp [All,Fin.forall_iff])

private theorem someFin {n : X → ℕ} {r : X → ℕ → Prop} (hn : Primrec n)
    (h : PrimrecPred fun z : ℕ × X => r z.2 z.1) :
    PrimrecPred fun x => Ex (n x) (r x) := by
  have g : PrimrecRel (fun y x => r x y) := h
  exact (g.exists_mem_list.comp (Primrec.list_range.comp hn) Primrec.id).of_eq
    (by simp [Ex,Fin.exists_iff])

private theorem imp {p q : X → Prop} (h : PrimrecPred p) (g : PrimrecPred q) :
    PrimrecPred (fun x => p x → q x) := (h.not.or g).of_eq (fun _ => by tauto)

private theorem iffPR {p q : X → Prop} (h : PrimrecPred p) (g : PrimrecPred q) :
    PrimrecPred (fun x => p x ↔ q x) :=
  ((imp h g).and (imp g h)).of_eq (fun _ => iff_iff_implies_and_implies.symm)

private theorem memPR : PrimrecRel (fun a : ℕ => fun l : Word => a ∈ l) :=
  (Primrec.eq (α := ℕ)).exists_mem_list.swap.of_eq (by simp)

private theorem left {f : X → Y × Z} (h : Primrec f) : Primrec fun x => (f x).1 :=
  Primrec.fst.comp h
private theorem right {f : X → Y × Z} (h : Primrec f) : Primrec fun x => (f x).2 :=
  Primrec.snd.comp h

theorem models_pr : Primrec models := by
  have exp : Primrec₂ expand :=
    Primrec.list_append.comp Primrec.snd
      (Primrec.list_map (g := fun (z : ℕ × List Word) m => (z.1+2) :: m) Primrec.snd
        (Primrec.list_cons.comp (Primrec.nat_add.comp (Primrec.fst.comp .fst) (.const 2)) .snd))
  have eq : PrimrecRel equation := by
    unfold equation A B C
    exact iffPR ((memPR.comp (size_pr.comp .fst) .snd).and
      (memPR.comp (size_pr.comp (bits_pr.comp .fst)) .snd))
      (memPR.comp (size_pr.comp (bits_pr.comp (bits_pr.comp .fst))) .snd)
  let T := (ℕ × List Word) × Bool
  have all : Primrec (fun z : T => expand z.1.1 z.1.2) := exp.comp (.comp .fst .fst) (.comp .snd .fst)
  have ok : Primrec (fun z : T =>
      (expand z.1.1 z.1.2).filter (fun w => decide (equation z.1.1 w))) := by
    simp only [List.filter_eq_foldr]
    exact Primrec.list_foldr (h := fun (z : T) (p : Word × List Word) =>
      bif decide (equation z.1.1 p.1) then p.1 :: p.2 else p.2) all (.const [])
      (Primrec.cond (eq.comp (.comp .fst (.comp .fst .fst)) (.comp .fst .snd)).decide
        (Primrec.list_cons.comp (.comp .fst .snd) (.comp .snd .snd)) (.comp .snd .snd))
  have adv : Primrec (fun z : T => advance z.1.1 z.2 z.1.2) :=
    Primrec.ite ((Primrec.eq.comp Primrec.snd (.const true)).and
      (Primrec.eq.comp ok (.const [])).not) ok all
  exact Primrec.snd.comp (Primrec.list_foldl (h := fun (_ : Node) (z : T) =>
    (z.1.1+1,advance z.1.1 z.2 z.1.2)) Primrec.id (.const (0,[[0]]))
    ((Primrec.succ.comp (.comp .fst (.comp .fst .snd))).pair (adv.comp .snd)))

private theorem belowPR {o : X → Node} {x y : X → Word}
    (ho : Primrec o) (hx : Primrec x) (hy : Primrec y) :
    PrimrecPred (fun z => Below (o z) (x z) (y z)) := by
  have holds : PrimrecRel Holds := memPR.forall_mem_list
  exact each (r := fun z m => Holds (y z) m → Holds (x z) m) (models_pr.comp ho)
    (imp (holds.comp (hy.comp .snd) .fst) (holds.comp (hx.comp .snd) .fst))

private theorem smallPR {o : X → Node} {x : X → Word}
    (ho : Primrec o) (hx : Primrec x) : PrimrecPred (fun z => Small (o z) (x z)) :=
  each (r := fun z a => a < (o z).length + 2) hx
    (Primrec.nat_lt.comp .fst (Primrec.nat_add.comp
      (Primrec.list_length.comp (ho.comp .snd)) (.const 2)))

private theorem identityPR : Primrec (fun x : X => x) := Primrec.id

local macro "check_guess" : tactic => `(tactic|
  with_reducible repeat' first
    | exact identityPR
    | exact Primrec.const _
    | apply left
    | apply right
    | apply PrimrecPred.and
    | apply imp
    | apply iffPR
    | apply allFin
    | apply someFin
    | apply belowPR
    | apply smallPR
    | apply PrimrecRel.comp Primrec.eq
    | apply PrimrecRel.comp Primrec.nat_lt
    | apply Primrec₂.comp get_pr
    | apply Primrec₂.comp (Primrec.list_getD ([] : Word))
    | apply Primrec₂.comp Primrec.list_append
    | apply Primrec₂.comp Primrec.list_cons
    | apply Primrec₂.comp Primrec.nat_add
    | apply Primrec.comp Primrec.list_length)

set_option maxHeartbeats 1500000 in
theorem valid_pr : PrimrecPred (fun z : Node × Data => Valid z.1 z.2.1 z.2.2) := by
  unfold Valid Same Code.sup Code.inf row
  check_guess

abbrev Edge := Node × Data × Data
def Matches (z : Edge) (f : ℕ) :=
  All (get z.2.1.1 0) fun i => get f i < get z.2.2.1 0 ∧
    Same z.1 (row z.2.1.2 i) (row z.2.2.2 (get f i))

theorem matches_pr : PrimrecRel Matches := by
  change PrimrecPred (fun z : Edge × ℕ => Matches z.1 z.2)
  unfold Matches Same row
  check_guess

end LIS.Guess
