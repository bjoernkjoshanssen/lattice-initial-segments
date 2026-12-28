module
public import LatticeInitialSegments.PairMachine

/-! Computability of the full controller, uniformly in the current label,
both stems, the coordinate and letters, and the finite reply history. -/
@[expose] public section
namespace LIS.Full.Dialogue.Choices

private theorem if_diff {X Y : Type} [Primcodable X] [Primcodable Y] {a b : X → ℕ}
    {f g : X → Y} (u : Primrec a) (v : Primrec b) (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => if a x ≠ b x then f x else g x) :=
  Primrec.ite (Primrec.eq.comp u v).not hf hg

local macro "pair_pr" : tactic => `(tactic|
  with_reducible repeat' first
    | exact Primrec.id
    | exact Primrec.fst
    | exact Primrec.snd
    | exact Primrec.const _
    | apply Primrec.fst.comp
    | apply Primrec.snd.comp
    | apply Primrec.pair
    | apply PrimrecPred.and
    | apply PrimrecPred.not
    | apply Primrec.eq.comp
    | apply Primrec.list_append.comp
    | apply (Primrec.list_getD ([] : Word)).comp)

theorem select_pr :
    Primrec (fun x : Link × Maps × Interior => select x.1 x.2.1 x.2.2) := by
  let T := Link × Maps × Interior
  have a : Primrec (fun x : T => x.1.2.1.2) := by pair_pr
  have i : Primrec (fun x : T => x.2.2.2.1) := by pair_pr
  have j : Primrec (fun x : T => x.2.2.2.2.1) := by pair_pr
  have k : Primrec (fun x : T => x.2.2.2.2.2) := by pair_pr
  have u : Primrec (fun x : T => (x.2.1.1,x.2.2.1)) := by pair_pr
  have v : Primrec (fun x : T => (x.2.1.2.1,x.2.2.1)) := by pair_pr
  have w : Primrec (fun x : T => (x.2.1.2.2,x.2.2.1)) := by pair_pr
  have last : Primrec (fun x : T => (([] : ArrayMap),x.1.2.2.1 ++ x.2.2.1)) := by pair_pr
  have ans := if_diff a i u (if_diff j i v (if_diff j k w last))
  exact ans

theorem link_pr :
    Primrec (fun x : Query.Pair × Vertices × Interior => link x.1 x.2.1 x.2.2) := by
  let T := Query.Pair × Vertices × Interior
  have a : Primrec (fun x : T => x.1.2.1.2.1) := by pair_pr
  have j : Primrec (fun x : T => x.2.2.2.2.1) := by pair_pr
  have first : Primrec (fun x : T => (x.1.1,(x.2.1.1 ++ x.2.2.1,x.1.2.1.2.1),
      x.2.1.2.1 ++ x.2.2.1,x.2.2.2.2.1)) := by pair_pr
  have last : Primrec (fun x : T => (x.1.1,(x.2.1.2.2 ++ x.2.2.1,x.1.2.1.2.1),
      x.1.2.2.1 ++ x.2.2.1,x.1.2.2.2.1)) := by pair_pr
  have ans := if_diff a j first last
  exact ans

theorem homInput_pr : Primrec₂ homInput := by
  change Primrec (fun x : Stems × Link => homInput x.1 x.2)
  unfold homInput
  pair_pr

theorem vertices_pr :
    Primrec (fun x : (Stems × Link) × Maps => vertices x.1.1 x.1.2 x.2) := by
  unfold vertices entry
  pair_pr

variable {L : Type} [Primcodable L] {F : Choices L}

theorem meetInput_pr :
    Primrec (fun t : (L × Job L) × Query.Pair => meetInput t.1.1 t.1.2 t.2) := by
  unfold meetInput
  pair_pr

theorem Effective.transport (h : F.Effective) :
    Computable₂ (fun x : Stems × Link => F.transport x.1 x.2) := by
  have f : Computable (fun x : Stems × Link => F.hom (homInput x.1 x.2)) :=
    h.hom.comp homInput_pr.to_comp
  have v := vertices_pr.to_comp.comp (Computable.id.pair f)
  have z : Computable (fun x : Stems × Link => x.2.1) := Computable.fst.comp Computable.snd
  let T := ((Stems × Link) × Interior) × List ℕ
  have x : Computable (fun t : T => t.1.1) := Computable.fst.comp Computable.fst
  have a : Computable (fun t : T => t.1.2) := Computable.snd.comp Computable.fst
  have out := (done_pr (L := L)).to_comp.comp (select_pr.to_comp.comp
    ((Computable.snd.comp x).pair ((f.comp x).pair a)))
  have ans := middle_comp (X := Stems × Link) (L := L) (A := Patch)
    (go := fun t a _ => done (select t.2 (F.hom (homInput t.1 t.2)) a))
    (.const 0) z v out
  unfold Choices.transport
  exact ans

abbrev AfterMeet := (Stems × Query.Pair × Vertices) × Interior

theorem consistent_pr :
    PrimrecPred (fun t : AfterMeet × List ℕ => consistent t.1.1.2.1 t.1.2) := by
  unfold consistent
  pair_pr

theorem Effective.resume (h : F.Effective) :
    Computable₂ (fun x : AfterMeet => F.resume x.1.1 x.1.2.1 x.1.2.2 x.2) := by
  have data : Primrec (fun t : AfterMeet × List ℕ => (t.1.1.2.1,t.1.1.2.2,t.1.2)) := by
    pair_pr
  have w : Computable (fun t : AfterMeet × List ℕ => t.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have ok := h.transport.comp (w.pair (link_pr.to_comp.comp data.to_comp)) Computable.snd
  refine (Computable.cond consistent_pr.decide.to_comp ok (.const none)).of_eq ?_
  intro t
  by_cases a : consistent t.1.1.2.1 t.1.2 <;> simp [Choices.resume,a]

theorem Effective.interpolate (h : F.Effective) :
    Computable₂ (fun t : (L × Job L) × Query.Pair => F.interpolate t.1.1 t.1.2 t.2) := by
  let T := (L × Job L) × Query.Pair
  have b : Computable (fun t : T => F.meet (meetInput t.1.1 t.1.2 t.2)) :=
    h.meet.comp meetInput_pr.to_comp
  have data : Primrec (fun t : T => t.1.2.2) := by pair_pr
  have s := (Computable.fst.comp Computable.fst).comp data.to_comp
  have v := (Computable.list_append.comp s (Computable.fst.comp b)).pair
    ((Computable.list_append.comp s (Computable.fst.comp (Computable.snd.comp b))).pair
      (Computable.list_append.comp s (Computable.snd.comp (Computable.snd.comp b))))
  have z : Computable (fun t : T => t.2.1) := Computable.fst.comp Computable.snd
  have f := data.to_comp.pair (Computable.snd.pair b)
  have arg : Computable (fun t : (T × Interior) × List ℕ => t.1.1) :=
    Computable.fst.comp Computable.fst
  have next := h.resume.comp ((f.comp arg).pair (Computable.snd.comp Computable.fst)) Computable.snd
  have ans := middle_comp (X := T) (L := L) (A := Patch) (go := fun t =>
    F.resume t.1.2.2 t.2 (F.meet (meetInput t.1.1 t.1.2 t.2))) (.const 1) z v next
  unfold Choices.interpolate
  exact ans

theorem Effective.run [Lattice L] [Finite L] (h : F.Effective) : Computable₂ F.run := by
  have s : Primrec (fun x : Job L => x.2.1.1) := by pair_pr
  have letters : Primrec (fun x : Job L => x.2.2.2) := by pair_pr
  have m := h.label.comp letters.to_comp
  have cmd := (split_pr (A := Patch)).to_comp.comp s.to_comp
    (inf_comp.comp Computable.fst m)
  have arg : Computable (fun t : (Job L × Query.Pair) × List ℕ => t.1.1) :=
    Computable.fst.comp Computable.fst
  have cont := h.interpolate.comp (((m.comp arg).pair arg).pair
    (Computable.snd.comp Computable.fst)) Computable.snd
  have ans := ask_comp (X := Job L) (L := L) (A := Patch) (B := Query.Pair) (next := fun x => F.interpolate (F.label x.2.2.2) x) cmd cont
  unfold Choices.run
  exact ans

end LIS.Full.Dialogue.Choices
