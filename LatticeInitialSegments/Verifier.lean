module
public import LatticeInitialSegments.Codes

/-! Primitive recursiveness of the finite certificate verifier. -/
@[expose] public section
namespace LIS.Code

variable {X : Type} [Primcodable X] {p q : X → Prop} {a b : X → ℕ}

theorem get_pr : Primrec₂ get :=
  (Primrec.list_getD 0).comp (Primrec.option_getD.comp
    (Primrec.decode.comp Primrec.fst) (.const [])) Primrec.snd

private theorem all_pr {r : X → ℕ → Prop} (ha : Primrec a)
    (h : PrimrecPred fun z : ℕ × X => r z.2 z.1) :
    PrimrecPred fun x => All (a x) (r x) := by
  have g : PrimrecRel (fun i x => r x i) := h
  exact (g.forall_mem_list.comp (Primrec.list_range.comp ha) Primrec.id).of_eq
    (fun x => by simp [All,Fin.forall_iff])

private theorem ex_pr {r : X → ℕ → Prop} (ha : Primrec a)
    (h : PrimrecPred fun z : ℕ × X => r z.2 z.1) :
    PrimrecPred fun x => Ex (a x) (r x) := by
  have g : PrimrecRel (fun i x => r x i) := h
  exact (g.exists_mem_list.comp (Primrec.list_range.comp ha) Primrec.id).of_eq
    (fun x => by simp [Ex,Fin.exists_iff])

private theorem imp_pr (h : PrimrecPred p) (g : PrimrecPred q) :
    PrimrecPred fun x => p x → q x :=
  (h.not.or g).of_eq fun _ => or_iff_not_imp_left.trans (by simp)

private theorem iff_pr (h : PrimrecPred p) (g : PrimrecPred q) :
    PrimrecPred fun x => p x ↔ q x :=
  ((imp_pr h g).and (imp_pr g h)).of_eq fun _ => iff_iff_implies_and_implies.symm

theorem size_pr : Primrec size := Primrec.fst.comp Primrec.unpair
theorem bits_pr : Primrec bits := Primrec.snd.comp Primrec.unpair

private theorem prFst {Y Z : Type} [Primcodable Y] [Primcodable Z] {f : X → Y × Z}
    (h : Primrec f) : Primrec fun x => (f x).1 := Primrec.fst.comp h
private theorem prSnd {Y Z : Type} [Primcodable Y] [Primcodable Z] {f : X → Y × Z}
    (h : Primrec f) : Primrec fun x => (f x).2 := Primrec.snd.comp h

private theorem prId : Primrec (fun x : X => x) := Primrec.id

local macro "verify" : tactic => `(tactic|
  with_reducible repeat' first
    | assumption
    | exact prId
    | exact Primrec.const _
    | apply Primrec.comp size_pr
    | apply Primrec.comp bits_pr
    | apply prFst
    | apply prSnd
    | apply all_pr
    | apply ex_pr
    | apply PrimrecPred.and
    | apply PrimrecPred.not
    | apply imp_pr
    | apply iff_pr
    | apply PrimrecRel.comp Primrec.eq
    | apply PrimrecRel.comp Primrec.nat_lt
    | apply PrimrecRel.comp Primrec.nat_le
    | apply Primrec₂.comp get_pr)

set_option maxHeartbeats 4000000
theorem valid_pr :
    PrimrecPred fun x : ℕ × ℕ => Valid x.1 x.2 := by
  unfold Valid R sup
  verify

theorem start_pr : PrimrecPred fun z : ℕ × ℕ => Start z.1 z.2 := by
  unfold Start
  apply PrimrecPred.and valid_pr
  unfold R sup
  verify

theorem step_pr : PrimrecPred fun z : (ℕ × ℕ × ℕ) × ℕ =>
    Step z.1.1 z.1.2.1 z.1.2.2 z.2 := by
  unfold Step Prefix Meet Hom Copy R inf
  have v : PrimrecRel Valid := valid_pr
  refine PrimrecPred.and (v.comp ?_ ?_) (.and ?_ (.and ?_ (.and ?_ (.and (imp_pr (v.comp ?_ ?_) ?_) ?_))))
  all_goals verify

/-- Test an embedding after reindexing source labels by the map code a. -/
def Matches (d t a u f : ℕ) :=
  (All (size t) fun x => get f x < size u) ∧
  (All (get d 0) fun k => All (size t) fun x => All (size t) fun y =>
    (R u k (get f x) (get f y) ↔ R t (get a k) x y))

theorem matches_pr : PrimrecRel (fun z : ℕ × ℕ × ℕ × ℕ =>
    Matches z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  change PrimrecPred (fun z : (ℕ × ℕ × ℕ × ℕ) × ℕ =>
    Matches z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2)
  unfold Matches R
  verify

end LIS.Code
