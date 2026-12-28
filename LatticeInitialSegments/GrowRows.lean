module
public import LatticeInitialSegments.PublishedTree
public import LatticeInitialSegments.LocalLevel

/-! Grow a finite tree of complete levels without changing any old row.
A request from a short stem may arrive after arbitrarily many speculative
publications. Copy up to a fresh height, then refine just the final level. -/
@[expose] public section
namespace LIS.Full
variable {L : Type} [Lattice L] [BoundedOrder L]
section
variable {l : List Rows} {n m : ℕ}
variable {M : Type} [Lattice M] [BoundedOrder M] {S : Space L} {D : Space M} {φ : Map M L}

theorem GoodRows.monotone_length (g : GoodRows S D φ l) (b : n < l.length) (le : m ≤ n)
    {x y : Word} (hx : x ∈ S.level m) (hy : y ∈ S.level n) :
    (read l x).length ≤ (read l y).length := by
  obtain ⟨w,hw,p⟩ := S.ancestor hy le
  rw [g.lengths (lt_of_le_of_lt le b) hx hw]
  exact ((g.order (lt_of_le_of_lt le b) b hw hy).mpr p).length_le

theorem GoodRows.growth (g : GoodRows S D φ l) (b : n < l.length)
    {x : Word} (hx : x ∈ S.level n) : n ≤ (read l x).length := by
  induction n generalizing x with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨y,hy,p⟩ := S.ancestor hx (Nat.le_succ n)
    have u : n < l.length := by omega
    have a := ih u hy
    have q := (g.order u b hy hx).mpr p
    have strict : (read l y).length ≠ (read l x).length := by
      intro e
      have rev := (g.order b u hx hy).mp
        (show read l x <+: read l y by rw [q.eq_of_length e])
      have len := rev.length_le
      rw [S.length_of_mem hx,S.length_of_mem hy] at len
      omega
    exact Nat.succ_le_of_lt (lt_of_le_of_lt a (lt_of_le_of_ne q.length_le strict))

end

variable [Finite L] [Nontrivial L]
  {d : ℕ} (P : Code.Presentation L d)

abbrev Good (l : List Rows) := GoodRows (product P) (product P) (Map.ident L) l

variable {P} {l : List Rows} {n m : ℕ}

/-- The initial row contains just the image of the empty word. -/
theorem root_good {b : Word} (legal : (product P).Legal b) : Good P [[([],b)]] := by
  have only {j : ℕ} {x : Word} (hj : j < [[(([] : Word),b)]].length)
      (hx : x ∈ (product P).level j) : x = [] := by
    have e : j = 0 := by simpa using hj
    exact List.length_eq_zero_iff.mp (((product P).length_of_mem hx).trans e)
  constructor
  · intro j x hj hx
    obtain rfl := only hj hx
    exact legal
  · intro i j x y hi hj hx hy
    rw [only hi hx,only hj hy]
    simp
  · intro j x y hj hx hy
    rw [only hj hx,only hj hy]
  · intro k j x y hj hx hy
    rw [only hj hx,only hj hy]
    simp

namespace Trial

/-- An attachment strictly extends the previous image on every branch. -/
def Attaches (A : Trial P (n+1)) (l : List Rows) :=
  ∀ ⦃x⦄, x ∈ (product P).level (n+1) → read l (x.take n) <+: A.node x ∧
    (read l (x.take n)).length < (A.node x).length

theorem Attaches.extend {A B : Trial P (n+1)} (a : A.Attaches l) (ext : A.Extends B) :
    B.Attaches l := fun _ hx =>
  ⟨(a hx).1.trans (ext hx),lt_of_lt_of_le (a hx).2 (ext hx).length_le⟩

/-- Copy the next source letter and reserve two table stages for interpolation. -/
theorem copy_spec (g : Good P l) (b : n < l.length) :
    ∃ A : Trial P (n+1), A.Attaches l ∧
      ∀ x, A.node x = read l (x.take n) ++ [x.getD n 0,0,0] := by
  let h := (read l (initial (fun _ => 0) n)).length
  have sz := g.growth b ((product P).zero_mem n)
  let f := fun x : Word => read l (x.take n) ++ [x.getD n 0,0,0]
  have same {x : Word} (hx : x ∈ (product P).level (n+1)) :
      (read l (x.take n)).length = h :=
    g.lengths b (Space.take_level hx (Nat.le_succ _)) ((product P).zero_mem n)
  refine ⟨⟨f,h+3,by unfold h; omega,?_,?_,?_⟩,?_,fun _ => rfl⟩
  · intro x hx
    apply Tail.legal (g.legal b (Space.take_level hx (Nat.le_succ n))) (h := 0)
    rw [same hx]
    intro i hi
    have lim : x.getD n 0 < Code.size (P.seq n) := (product P).legal hx n (Nat.lt_succ_self _)
    by_cases iz : i = 0
    · subst i
      exact lt_of_lt_of_le lim (P.grows sz)
    · have z : [x.getD n 0,0,0].getD i 0 = 0 := by
        cases i with
        | zero => contradiction
        | succ i =>
          change i + 1 < 3 at hi
          have disj : i = 0 ∨ i = 1 := by omega
          rcases disj with rfl | rfl <;> rfl
      rw [z]
      exact lt_of_lt_of_le (by decide : 0 < 2) (P.two_letters _)
  · intro x hx
    simp only [f,List.length_append,same hx,List.length_cons,List.length_nil]
  · intro k x y hx hy
    have tx := Space.take_level hx (Nat.le_succ n)
    have ty := Space.take_level hy (Nat.le_succ n)
    have decomp (w : Word) (hw : w ∈ (product P).level (n+1)) :
        w.take n ++ [w.getD n 0] = w := by
      have len := (product P).length_of_mem hw
      have lt : n < w.length := by omega
      simpa [List.getD,lt] using
        ((List.take_succ_eq_append_getElem lt).symm.trans
          (List.take_of_length_le (le_of_eq len)))
    have eq := P.unionTable.project_append_iff k
      (((product P).length_of_mem tx).trans ((product P).length_of_mem ty).symm)
      [x.getD n 0] [y.getD n 0]
    rw [decomp x hx,decomp y hy] at eq
    unfold f
    rw [P.unionTable.project_append_iff k (g.lengths b tx ty)]
    refine Iff.trans (and_congr (g.transfer k b tx ty) ?_) eq.symm
    simp [Table.project]
  · intro x _
    exact ⟨List.prefix_append _ _,by simp [f]⟩

theorem copy (g : Good P l) (b : n < l.length) :
    ∃ A : Trial P (n+1), A.Attaches l := by
  obtain ⟨A,a,_⟩ := copy_spec g b
  exact ⟨A,a⟩

private theorem through {u v w : Word} (q : v <+: w) (le : u.length ≤ v.length) :
    (u <+: w ↔ u <+: v) := by
  refine ⟨fun h => ?_,fun h => h.trans q⟩
  rcases List.prefix_or_prefix_of_prefix h q with a|a
  · exact a
  · rw [a.eq_of_length_le le]

/-- An old node is below a new node exactly when its input is below the
new input. This also applies to old nodes on a different branch. -/
theorem Attaches.before {A : Trial P (n+1)} (a : A.Attaches l)
    (g : Good P l) (b : n < l.length) (le : m ≤ n)
    {x y : Word} (hx : x ∈ (product P).level m) (hy : y ∈ (product P).level (n+1)) :
    (read l x).length < (A.node y).length ∧ (read l x <+: A.node y ↔ x <+: y) := by
  have ty := Space.take_level hy (Nat.le_succ n)
  have sz := g.monotone_length b le hx ty
  obtain ⟨q,lt⟩ := a hy
  have xy : x.length ≤ (y.take n).length := by
    rwa [(product P).length_of_mem hx,(product P).length_of_mem ty]
  refine ⟨lt_of_le_of_lt sz lt,?_⟩
  rw [through q sz,g.order (lt_of_le_of_lt le b) b hx ty,through (List.take_prefix n y) xy]

variable {H : ℕ}

noncomputable def commit (A : Trial P H) (l : List Rows) : List Rows :=
  l ++ [((product P).level H).map fun x => (x,A.node x)]

theorem commit_read (A : Trial P H) (len : l.length = H) {x : Word}
    (hx : x ∈ (product P).level H) : read (A.commit l) x = A.node x := by
  have ll := ((product P).length_of_mem hx).trans len.symm
  rw [read,ll]
  simp only [commit,List.getD_eq_getElem?_getD,List.getElem?_append_right le_rfl,
    Nat.sub_self,List.getElem?_cons_zero,Option.getD_some]
  exact lookup_eq (key := id) (value := A.node) hx fun _ _ e => congrArg A.node e

theorem order (A : Trial P H) {x y : Word}
    (hx : x ∈ (product P).level H) (hy : y ∈ (product P).level H) :
    A.node x <+: A.node y ↔ x <+: y := by
  have eq := A.transfer ⊤ hx hy
  have top : P.unionTable.rep ⊤ = id := funext P.unionTable.rep_top
  simp only [Table.project,top,List.map_id] at eq
  constructor
  · intro p
    rw [eq.mp (p.eq_of_length ((A.len hx).trans (A.len hy).symm))]
  · intro p
    rw [p.eq_of_length (((product P).length_of_mem hx).trans ((product P).length_of_mem hy).symm)]

theorem commit_good (g : Good P l) (len : l.length = n+1) {A : Trial P (n+1)}
    (a : A.Attaches l) : Good P (A.commit l) := by
  have bound : (A.commit l).length = n+1+1 := by simp [commit,len]
  have b : n < l.length := by omega
  have prev {j : ℕ} {x : Word} (h : j < l.length) (hx : x ∈ (product P).level j) :
      read (A.commit l) x = read l x :=
    (read_prefix (List.prefix_append l _) x (by rwa [(product P).length_of_mem hx])).symm
  constructor
  · intro j x hj hx
    by_cases e : j < l.length
    · rw [prev e hx]
      exact g.legal e hx
    · obtain rfl : j = n+1 := by omega
      rw [A.commit_read len hx]
      exact A.legal hx
  · intro i j x y hi hj hx hy
    by_cases u : i < l.length
    · rw [prev u hx]
      by_cases v : j < l.length
      · rw [prev v hy]
        exact g.order u v hx hy
      · obtain rfl : j = n+1 := by omega
        rw [A.commit_read len hy]
        exact (a.before g b (by omega) hx hy).2
    · obtain rfl : i = n+1 := by omega
      rw [A.commit_read len hx]
      by_cases v : j < l.length
      · rw [prev v hy]
        have lt := (a.before g b (by omega) hy hx).1
        refine iff_of_false (fun p => (not_le.mpr lt) p.length_le) ?_
        intro p
        have h := p.length_le
        rw [(product P).length_of_mem hx,(product P).length_of_mem hy] at h
        omega
      · obtain rfl : j = n+1 := by omega
        rw [A.commit_read len hy]
        exact A.order hx hy
  · intro j x y hj hx hy
    by_cases e : j < l.length
    · rw [prev e hx,prev e hy]
      exact g.lengths e hx hy
    · obtain rfl : j = n+1 := by omega
      rw [A.commit_read len hx,A.commit_read len hy,A.len hx,A.len hy]
  · intro k j x y hj hx hy
    by_cases e : j < l.length
    · rw [prev e hx,prev e hy]
      exact g.transfer k e hx hy
    · obtain rfl : j = n+1 := by omega
      rw [A.commit_read len hx,A.commit_read len hy]
      exact A.transfer k hx hy

end Trial

/-- Intervening levels need only preserve the tree laws. -/
theorem GoodRows.fill (g : Good P l) (pos : 0 < l.length) (le : l.length ≤ m) :
    ∃ r, l <+: r ∧ r.length = m ∧ Good P r := by
  induction m,le using Nat.le_induction with
  | base => exact ⟨l,List.prefix_refl _,rfl,g⟩
  | succ m le ih =>
    cases m with
    | zero => omega
    | succ n =>
      obtain ⟨r,pr,len,gr⟩ := ih
      obtain ⟨A,a⟩ := Trial.copy gr (show n < r.length by omega)
      exact ⟨A.commit r,pr.trans (List.prefix_append _ _),by simp [Trial.commit,len],
        Trial.commit_good gr len a⟩

end LIS.Full
