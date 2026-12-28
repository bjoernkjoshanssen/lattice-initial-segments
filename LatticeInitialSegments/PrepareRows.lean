module
public import LatticeInitialSegments.RowCorrect

/-! Prepare an unpublished batch from the actual saved list of rows.
The number of intervening levels is computed from its current length. -/
@[expose] public section
namespace LIS.Full.Dialogue

variable {L : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  {d : ℕ} (P : Code.Presentation L d)

def copyEntry (l : List Rows) (x : Word) : Word × Word :=
  let n := l.length - 1
  (x,read l (x.take n) ++ [x.getD n 0,0,0])

noncomputable def copyRow (l : List Rows) : Rows :=
  ((product P).level l.length).map (copyEntry l)

noncomputable def fill (l : List Rows) : ℕ → List Rows :=
  Nat.rec l fun _ r => r ++ [copyRow P r]

theorem copyEntry_pr : Primrec₂ copyEntry := by
  have n : Primrec (fun t : List Rows × Word => t.1.length - 1) :=
    Primrec.nat_sub.comp (.comp .list_length .fst) (.const 1)
  have pre := read_pr.comp Primrec.fst (Primrec.list_take.comp n .snd)
  have extra := Primrec.list_cons.comp ((Primrec.list_getD 0).comp .snd n) (.const [0,0])
  exact Primrec.snd.pair (Primrec.list_append.comp pre extra)

theorem copyRow_comp : Computable (copyRow P) := by
  have c : Primrec (fun t : List Rows × List Word => t.2.map (copyEntry t.1)) :=
    Primrec.list_map (g := fun t : List Rows × List Word => copyEntry t.1) .snd
      (copyEntry_pr.comp (.comp .fst .fst) .snd)
  have s : Computable (fun l : List Rows => (product P).level l.length) :=
    (product P).level_comp.comp Computable.list_length
  have result := c.to_comp.comp (Computable.id.pair s)
  unfold copyRow
  exact result

theorem fill_comp : Computable₂ (fill P) := by
  have ext := Computable.list_concat.comp Computable.id (copyRow_comp P)
  exact Computable.nat_rec (h := fun (_ : List Rows × ℕ) (z : ℕ × List Rows) =>
    z.2 ++ [copyRow P z.2]) .snd .fst (ext.comp (Computable.snd.comp Computable.snd))

variable {P} {l : List Rows} {n : ℕ}

theorem copyRow_spec (g : Good P l) (len : l.length = n+1) :
    ∃ A : Trial P (n+1), A.Attaches l ∧ copyRow P l = table A := by
  obtain ⟨A,a,e⟩ := Trial.copy_spec g (show n < l.length by omega)
  refine ⟨A,a,?_⟩
  unfold copyRow table
  rw [len]
  apply List.map_congr_left
  intro x _
  simp only [copyEntry,len,Nat.add_sub_cancel,e]

theorem fill_spec (g : Good P l) (pos : 0 < l.length) (n : ℕ) :
    l <+: fill P l n ∧ (fill P l n).length = l.length + n ∧ Good P (fill P l n) := by
  induction n with
  | zero => exact ⟨List.prefix_refl _,rfl,g⟩
  | succ n ih =>
    obtain ⟨pre,len,good⟩ := ih
    change l <+: fill P l n ++ [copyRow P (fill P l n)] ∧
      (fill P l n ++ [copyRow P (fill P l n)]).length = _ ∧
      Good P (fill P l n ++ [copyRow P (fill P l n)])
    have eq : (fill P l n).length = (l.length + n - 1) + 1 := by omega
    obtain ⟨A,a,row⟩ := copyRow_spec good eq
    rw [row]
    exact ⟨pre.trans (List.prefix_append _ _),by simp [len,Nat.add_assoc],
      Trial.commit_good good eq a⟩

end LIS.Full.Dialogue
