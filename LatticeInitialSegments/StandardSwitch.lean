module
public import LatticeInitialSegments.SwitchBlocks
public import LatticeInitialSegments.Restart

/-! Tree laws for an edge of the diagram, allowing the transition to
identify labels. A switch can be rooted at any legal current commitment.
The empty input has exactly that image. -/
@[expose] public section
namespace LIS.Full.Switch
open Guess
open scoped Computability

variable (z : Edge)

theorem block_rel (k : Stage z.1) {n a b : ℕ}
    (ha : a < (space (child z)).width n) (hb : b < (space (child z)).width n) :
    (space z.1).tab.project k (block (Push.vector z n) a) =
      (space z.1).tab.project k (block (Push.vector z n) b) ↔
    (space (child z)).tab.project ((arrow z).toFun k) [a] =
      (space (child z)).tab.project ((arrow z).toFun k) [b] := by
  obtain ⟨j,hj⟩ := Code.switch_spec (table z.1) (table (child z)) (arrow z) n
  let x : Fin (Code.size ((table (child z)).seq n)) := ⟨a,ha⟩
  let y : Fin (Code.size ((table (child z)).seq n)) := ⟨b,hb⟩
  simp only [block,Table.project,List.map_append,List.map_cons,List.map_nil,
    List.append_cancel_left_eq,List.cons.injEq,and_true,Table.rep_eq]
  rw [← show (j.fn x).val = Code.get (Code.bits (Push.vector z n)) a from hj x,
      ← show (j.fn y).val = Code.get (Code.bits (Push.vector z n)) b from hj y]
  exact (((table z.1).intoUnion _).exact_rel k (j.fn x) (j.fn y)).trans
    ((j.exact_rel k x y).trans
      (((table (child z)).intoUnion n).exact_rel ((arrow z).toFun k) x y).symm)

theorem transfer (k : Stage z.1) {n : ℕ} {x y : Word}
    (hx : x ∈ (space (child z)).level n) (hy : y ∈ (space (child z)).level n) :
    (space z.1).tab.project k (node z x) = (space z.1).tab.project k (node z y) ↔
      (space (child z)).tab.project ((arrow z).toFun k) x =
      (space (child z)).tab.project ((arrow z).toFun k) y := by
  induction n generalizing x y with
  | zero =>
    rw [List.length_eq_zero_iff.mp ((space _).length_of_mem hx),
      List.length_eq_zero_iff.mp ((space _).length_of_mem hy)]
    exact iff_of_true rfl rfl
  | succ n ih =>
    obtain ⟨u,hu,a,ha,rfl⟩ := (space _).parent hx
    obtain ⟨v,hv,b,hb,rfl⟩ := (space _).parent hy
    have l := (space _).length_of_mem hu
    have r := (space _).length_of_mem hv
    have eq : (node z u).length = (node z v).length := by rw [length_eq,length_eq,l,r]
    rw [snoc,snoc,l,r,Table.project_append_iff _ _ eq,
      Table.project_append_iff _ _ (l.trans r.symm),ih hu hv,block_rel z k ha hb]

theorem reflects {m n : ℕ} {x y : Word} (hx : x ∈ (space (child z)).level m)
    (hy : y ∈ (space (child z)).level n) (pre : node z x <+: node z y) : x <+: y := by
  have l := (space _).length_of_mem hx
  have le := pre.length_le
  rw [length_eq,length_eq,l,(space _).length_of_mem hy] at le
  obtain ⟨v,hv,q⟩ := (space _).ancestor hy ((strict z).le_iff_le.mp le)
  have len : (node z x).length = (node z v).length := by
    rw [length_eq,length_eq,l,(space _).length_of_mem hv]
  have eq := List.prefix_iff_eq_take.mp pre
  rw [len,← List.prefix_iff_eq_take.mp (prefix_node z q)] at eq
  have g := (transfer z ⊤ hx hv).mp (congrArg ((space z.1).tab.project ⊤) eq)
  have same : x = v := by
    simpa only [(arrow z).one,Table.project,
      show (space (child z)).tab.rep ⊤ = id from funext (space _).tab.rep_top,List.map_id] using g
  exact same.symm ▸ q

noncomputable def tree : Tree (space (child z)) (space z.1) (arrow z) where
  node := node z
  computable := node_comp.comp (.const z) .id
  legal := fun h => legal z h
  order := fun h g => ⟨reflects z h g,prefix_node z⟩
  lengths := by
    intro n x y hx hy
    rw [length_eq,length_eq,(space _).length_of_mem hx,(space _).length_of_mem hy]
  transfer := fun k {_ _ _} h g => transfer z k h g

noncomputable def atStem (x : Word) (hx : (space z.1).Legal x) :
    Tree (space (child z)) (space z.1) (arrow z) :=
  (cone (table z.1) x hx).comp (tree z)

theorem root (x : Word) (hx : (space z.1).Legal x) : (atStem z x hx).node [] = x :=
  List.append_nil _

theorem projection {x : Word} (hx : (space z.1).Legal x) (a : Stage z.1)
    {Y : RealSeq} (hy : (space (child z)).Path Y) :
    oracle ((space z.1).tab.proj a ((atStem z x hx).image Y)) ≡ᵀ
      oracle ((space (child z)).tab.proj (Stage.move (List.prefix_append z.1 [z.2]) a) Y) :=
  (atStem z x hx).projection_equiv a hy

end LIS.Full.Switch
