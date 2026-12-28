module
public import LatticeInitialSegments.SwitchCompiler
public import LatticeInitialSegments.CoverRequest

/-! Change lattices between two standard products. The forcing switch
paces the source schedule. Here every source stays standard, so a saved
extension request uses the same alphabets after any number of switches.
Instead, insert the padding before the letter which needs it. -/
@[expose] public section
namespace LIS.Full.Switch
open Guess

abbrev Edge := Node × Bool
noncomputable abbrev space (o : Node) := product (table o)

/-- One letter of the source is embedded at the end of the block.
The stage of the embedding bounds the amount of padding needed even
if the preceding image is empty. -/
def block (v a : ℕ) : Word :=
  initial (fun _ => 0) (Code.size v) ++ [Code.get (Code.bits v) a]

theorem block_pr : Primrec₂ block := by
  have z : Primrec (initial (fun _ => 0)) :=
    Primrec.list_map (g := fun _ _ => 0) Primrec.list_range (.const 0)
  exact Primrec.list_concat.comp (z.comp (Code.size_pr.comp .fst))
    (Code.get_pr.comp (Code.bits_pr.comp .fst) .snd)

variable (z : Edge)

noncomputable def write (x : Word) : ℕ → Word :=
  Nat.rec [] fun i w => w ++ block (Push.vector z i) (x.getD i 0)

noncomputable def node (x : Word) := write z x x.length

noncomputable def length : ℕ → ℕ :=
  Nat.rec 0 fun i k => k + (Code.size (Push.vector z i) + 1)

theorem strict : StrictMono (length z) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact Nat.lt_add_of_pos_right (Nat.succ_pos _)

theorem node_comp : Computable₂ node := by
  let T := (Edge × Word) × ℕ × Word
  have v : Computable (fun t : T => Push.vector t.1.1 t.2.1) :=
    Push.vector_comp.comp (.comp .fst .fst) (.comp .fst .snd)
  have a : Computable (fun t : T => t.1.2.getD t.2.1 0) :=
    (Primrec.list_getD 0).to_comp.comp (.comp .snd .fst) (.comp .fst .snd)
  let step := fun (t : Edge × Word) (p : ℕ × Word) =>
    p.2 ++ block (Push.vector t.1 p.1) (t.2.getD p.1 0)
  have h : Computable₂ step :=
    Computable.list_append.comp (.comp .snd .snd) (block_pr.to_comp.comp v a)
  exact Computable.nat_rec (Computable.list_length.comp .snd) (.const []) h

theorem write_eq {x y : Word} (e : x <+: y) {n : ℕ} (h : n ≤ x.length) :
    write z x n = write z y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change write z x n ++ block _ (x.getD n 0) = write z y n ++ block _ (y.getD n 0)
    rw [ih (by omega),prefix_get e h]

theorem snoc (x : Word) (a : ℕ) :
    node z (x ++ [a]) = node z x ++ block (Push.vector z x.length) a := by
  unfold node
  rw [List.length_append,List.length_singleton]
  change write z (x ++ [a]) x.length ++
    block (Push.vector z x.length) ((x ++ [a]).getD x.length 0) = _
  rw [← write_eq z (List.prefix_append x [a]) le_rfl]
  simp [List.getD]

theorem prefix_node {x y : Word} (pre : x <+: y) : node z x <+: node z y := by
  obtain ⟨w,rfl⟩ := pre
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    rw [← List.append_assoc,snoc]
    exact ih.trans (List.prefix_append _ _)

theorem length_eq (x : Word) : (node z x).length = length z x.length := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    rw [snoc,List.length_append,ih,List.length_append,List.length_singleton]
    simp only [block,List.length_append,initial_length,List.length_singleton]
    rfl

theorem block_legal {n a : ℕ} (ha : a < (space (child z)).width n) (m : ℕ) :
    ((space z.1).shift m).Legal (block (Push.vector z n) a) := by
  let v := Push.vector z n
  let D := (space z.1).shift m
  have pad := D.zero_mem (Code.size v)
  obtain ⟨j,hj⟩ := Code.switch_spec (table z.1) (table (child z)) (arrow z) n
  have b : Code.get (Code.bits v) a < D.width (Code.size v) := by
    rw [← show (j.fn ⟨a,ha⟩).val = Code.get (Code.bits v) a from hj _]
    exact lt_of_lt_of_le (j.fn _).isLt ((table z.1).grows (Nat.le_add_left _ m))
  apply D.legal_of_mem (n := Code.size v + 1)
  exact List.mem_flatMap.mpr ⟨_,pad,List.mem_map.mpr ⟨_,List.mem_range.mpr b,rfl⟩⟩

theorem legal {n : ℕ} {x : Word} (hx : x ∈ (space (child z)).level n) :
    (space z.1).Legal (node z x) := by
  induction n generalizing x with
  | zero =>
    rw [List.length_eq_zero_iff.mp ((space (child z)).length_of_mem hx)]
    exact (space z.1).zero_mem 0
  | succ n ih =>
    obtain ⟨u,hu,a,ha,rfl⟩ := (space (child z)).parent hx
    rw [snoc,(space (child z)).length_of_mem hu]
    exact (space z.1).append_legal (ih hu) (block_legal z ha _)

end LIS.Full.Switch
