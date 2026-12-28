module
public import LatticeInitialSegments.PrepareRows

/-! A uniform program for the complete local extension. Its inputs are
saved rows, commitment, requested depth, label, and a list of reply codes.
A returned list is tentative until the older layer grants coverage. -/
@[expose] public section
namespace LIS.Full.Dialogue
variable {L : Type}

/-- Saved rows, commitment, requested depth and current label. -/
abbrev Request (L : Type) := List Rows × Word × ℕ × L

def height (r : Request L) := max r.1.length r.2.2.1

def finish (l : List Rows) (c : Command L Rows) : Command L (List Rows) :=
  relay c fun last => done (l ++ [last])

theorem finish_pr [Primcodable L] : Primrec₂ (finish (L := L)) := by
  change Primrec (fun t : List Rows × Command L Rows => relay t.2 (fun last => done (t.1 ++ [last])))
  apply relay_pr Primrec.snd
  exact done_pr.comp (Primrec.list_concat.comp (Primrec.fst.comp .fst) .snd)

variable [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  {d : ℕ} (P : Code.Presentation L d)

noncomputable def extend (f : Runner L) (r : Request L) : Play L (List Rows) :=
  let l := fill P r.1 (height r - r.1.length)
  let todo := tasks P (height r) r.2.1 r.2.2.2
  fun hist => finish l (loop f r.2.2.2 todo (copyRow P l) hist)

theorem extend_comp [Primcodable L] {f : Runner L} (c : Computable₂ f) :
    Computable₂ (extend P f) := by
  let T := Request L × List ℕ
  have old : Computable (fun t : T => t.1.1) := Computable.fst.comp Computable.fst
  have depth : Computable (fun t : T => t.1.2.2.1) :=
    .comp .fst (.comp .snd (.comp .snd .fst))
  have p : Computable (fun t : T => t.1.2.1) := .comp .fst (.comp .snd .fst)
  have k : Computable (fun t : T => t.1.2.2.2) := .comp .snd (.comp .snd (.comp .snd .fst))
  have len := Computable.list_length.comp old
  have H := Primrec.nat_max.to_comp.comp len depth
  have l := (fill_comp P).comp old (Primrec.nat_sub.to_comp.comp H len)
  have todo := (tasks_comp P).comp (H.pair (p.pair k))
  have start := (copyRow_comp P).comp l
  have call := (loop_comp c).comp ((k.pair (todo.pair start)).pair Computable.snd)
  have result := finish_pr.to_comp.comp l call
  unfold extend height
  exact result

theorem extend_drives {F : Choices L} (ok : F.Correct P) (r : Request L)
    (g : Good P r.1) (hp : (product P).Legal r.2.1) (b : r.2.1.length < r.1.length) :
    Drives P (read r.1 r.2.1) r.2.2.2 (Batch P r.1 r.2.1 (height r) r.2.2.2)
      (extend P F.run r) (7 * (tasks P (height r) r.2.1 r.2.2.2).length) (fun _ => True) := by
  obtain ⟨l,p,depth,k⟩ := r
  dsimp only at b g hp
  simp only [extend,height,finish]
  generalize he : max l.length depth = H
  have le : l.length ≤ H := (le_max_left _ _).trans_eq he
  cases H with
  | zero => omega
  | succ n =>
    let a := fill P l (n+1-l.length)
    obtain ⟨pr,len,ga⟩ := fill_spec g (by omega) (n+1-l.length)
    have eq : a.length = n+1 := len.trans (Nat.add_sub_of_le le)
    obtain ⟨A,att,row⟩ := copyRow_spec ga eq
    have above : A.Above p (read l p) := by
      intro x hx px
      rw [read_prefix pr p b]
      exact (att.before ga (show n < a.length by omega) (show p.length ≤ n by omega) hp hx).2.mpr px
    rw [row]
    apply (level_drives ok A above k).map (g := fun t => a ++ [t])
    rintro E _ _ ⟨B,ext,rfl,sep⟩
    have count : (B.commit a).length = n+1+1 := by simp [Trial.commit,eq]
    refine ⟨pr.trans (List.prefix_append _ _),count,Trial.commit_good ga eq (att.extend ext),
      count.symm ▸ Nat.lt_succ_self _,?_⟩
    intro x y hx hy px py ne
    change E.Clash (read (B.commit a) x) (read (B.commit a) y)
    rw [B.commit_read eq hx,B.commit_read eq hy]
    exact sep hx hy px py ne

/-- One total computable controller works for every valid request in P.
The bound is on the number of replies, independently of the times at which
their witnesses become available. The controller has no log oracle. -/
theorem extension_controller [Primcodable L] :
    ∃ f : Request L → Play L (List Rows), Computable₂ f ∧
      ∀ r, Good P r.1 → (product P).Legal r.2.1 → r.2.1.length < r.1.length →
        ∃ n ≤ 7 * ((product P).level (height r)).length ^ 2,
          Drives P (read r.1 r.2.1) r.2.2.2 (Batch P r.1 r.2.1 (height r) r.2.2.2)
            (f r) n (fun _ => True) := by
  let _ : Inhabited L := ⟨⊥⟩
  obtain ⟨F,c,ok⟩ := Choices.exists_effective P
  refine ⟨extend P F.run,extend_comp P c.run,?_⟩
  intro r g hp b
  exact ⟨_,Nat.mul_le_mul_left _ (tasks_length P _ _ _),extend_drives P ok r g hp b⟩

end LIS.Full.Dialogue
