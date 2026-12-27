module
public import LatticeInitialSegments.Computation

/-! Local splitting in a surviving tree. Levels are full products, but a record only
certifies separation above its stem. There is no uniform convergence hypothesis.
The no-conflict promise, in contrast, applies to the whole formal tree. -/
@[expose] public section
namespace LIS
variable {L M : Type} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]
  {S : Space L} {D : Space M} {φ : Map M L}

theorem Space.take_level {w : Word} {n m : ℕ} (h : w ∈ S.level n) (le : m ≤ n) :
    w.take m ∈ S.level m := by
  obtain ⟨x,hx,p⟩ := S.ancestor h le
  have e := List.prefix_iff_eq_take.mp p
  rw [S.length_of_mem hx] at e
  rwa [← e]

/-- Replace the first j letters by a possibly different projected copy.
In particular the replacement need not have ever been committed. -/
theorem Space.splice {n j : ℕ} {x y : Word} {k : L}
    (hx : x ∈ S.level j) (hy : y ∈ S.level n) (le : j ≤ n)
    (eq : S.tab.project k x = S.tab.project k (y.take j)) :
    ∃ z ∈ S.level n, z.take j = x ∧ S.tab.project k z = S.tab.project k y := by
  have lx := S.length_of_mem hx
  have ly := S.length_of_mem hy
  have lt : (y.take j).length = j := List.length_take_of_le (by omega)
  have legal : S.Legal (y.take j ++ y.drop j) := by
    rw [List.take_append_drop]
    exact S.legal_of_mem hy
  have g := S.replace_stem legal (S.legal_of_mem hx) (lt.trans lx.symm)
  have len : (x ++ y.drop j).length = n := by
    simp only [List.length_append,List.length_drop,lx,ly]
    omega
  refine ⟨_,show x ++ y.drop j ∈ S.level n by rwa [← len],?_,?_⟩
  · simpa only [lx] using List.take_left (l₁ := x) (l₂ := y.drop j)
  · have e := (S.tab.project_append_iff k (lx.trans lt.symm) (y.drop j) (y.drop j)).mpr
      ⟨eq,rfl⟩
    rwa [List.take_append_drop] at e

namespace Tree
variable (T : Tree S D φ) (Ψ : Functional) (k : L)

def NoConflict := ∀ ⦃n : ℕ⦄ ⦃x y : Word⦄, x ∈ S.level n → y ∈ S.level n →
  S.tab.project k x = S.tab.project k y → ¬ T.Conflict Ψ x y

def LocalRecord (s : Word) (h : ℕ) :=
  s.length < h ∧ ∀ ⦃x y : Word⦄, x ∈ S.level h → y ∈ S.level h →
    s <+: x → s <+: y → S.tab.project k x ≠ S.tab.project k y → T.Conflict Ψ x y

def Covered (p : Word) := ∀ j < p.length, ∃ s h, s <+: p ∧
  s.length ≤ j ∧ j < h ∧ T.LocalRecord Ψ k s h

def OftenCovered (Z : RealSeq) := ∀ j, ∃ m > j, T.Covered Ψ k (initial Z m)

variable {T Ψ k} {Z Y : RealSeq}

theorem Covered.extend {s p : Word} {h : ℕ} (old : T.Covered Ψ k s)
    (rec : T.LocalRecord Ψ k s h) (e : s <+: p) (len : p.length ≤ h) :
    T.Covered Ψ k p := by
  intro j hj
  by_cases b : j < s.length
  · obtain ⟨r,m,hr,g⟩ := old j b
    exact ⟨r,m,hr.trans e,g⟩
  · exact ⟨s,h,e,le_of_not_gt b,lt_of_lt_of_le hj len,rec⟩

/-- The parent need only have the promise above the installation stem. -/
theorem noConflict_comp {A : Space L} (P : Tree A D φ) (F : Tree S A (Map.ident L))
    (h : ∀ ⦃n : ℕ⦄ ⦃r t : Word⦄, r ∈ A.level n → t ∈ A.level n →
      F.node [] <+: r → F.node [] <+: t →
      A.tab.project k r = A.tab.project k t → ¬ P.Conflict Ψ r t) :
    (P.comp F).NoConflict Ψ k := by
  intro n x y hx hy e
  exact h (F.at_height hx) (F.at_height hy)
    ((F.order (show [] ∈ S.level 0 from List.mem_cons_self) hx).mpr List.nil_prefix)
    ((F.order (show [] ∈ S.level 0 from List.mem_cons_self) hy).mpr List.nil_prefix)
    ((F.transfer k hx hy).mpr e)

/-- A computation anywhere in the correct projection class is correct, even
when its node lies outside every later committed cone. -/
theorem NoConflict.compatible (ns : T.NoConflict Ψ k) (hz : S.Path Z)
    (hy : Ψ.Computes (T.image Z) Y) {x : Word} {n i a : ℕ} (hx : x ∈ S.level n)
    (eq : S.tab.project k x = S.tab.project k (initial Z n))
    (ans : Ψ.eval (i,T.node x) = some a) : a = Y i := by
  obtain ⟨m,hm⟩ := hy i
  let H := max n m
  have l : n ≤ H := le_max_left _ _
  have tr := S.mem_level hz H
  have e := List.prefix_iff_eq_take.mp (initial_prefix Z l)
  rw [initial_length] at e
  obtain ⟨z,hz',pre,same⟩ := Space.splice hx tr l (eq.trans (congrArg _ e))
  have px : x <+: z := List.prefix_iff_eq_take.mpr (by rw [S.length_of_mem hx,pre])
  have left := Ψ.persists ((T.order hx hz').mpr px) ans
  have right := Ψ.persists (initial_prefix (T.image Z)
    (le_trans (le_max_right n m) (T.growth H))) hm
  rw [T.image_initial hz] at right
  by_contra ne
  exact ns hz' tr same ⟨i,by simp [left],by simp [right],by simp [left,right,ne]⟩

private theorem take_initial {j n : ℕ} (Z : RealSeq) (l : j ≤ n) :
    (initial Z n).take j = initial Z j := by
  simpa only [initial_length] using (List.prefix_iff_eq_take.mp (initial_prefix Z l)).symm

private theorem project_take {x y : Word} (e : S.tab.project k x = S.tab.project k y) (j : ℕ) :
    S.tab.project k (x.take j) = S.tab.project k (y.take j) := by
  simpa only [Table.project,List.map_take] using congrArg (List.take j) e

/-- Test only the answers actually given by a finite oracle. -/
def Matches (T : Tree S D φ) (Ψ : Functional) (x w : Word) :=
  ∀ i ∈ List.range (T.node x).length, Ψ.eval (i,T.node x) ≠ none →
    Ψ.eval (i,T.node x) = some (w.getD i 0)

theorem NoConflict.matches (ns : T.NoConflict Ψ k) (hz : S.Path Z)
    (hy : Ψ.Computes (T.image Z) Y) {x : Word} {n : ℕ} (hx : x ∈ S.level n)
    (eq : S.tab.project k x = S.tab.project k (initial Z n)) :
    T.Matches Ψ x (initial Y (T.height n)) := by
  intro i hi ne
  have b := List.mem_range.mp hi
  rw [T.height_eq hx] at b
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp ne
  rw [ha,initial_get _ b,ns.compatible hz hy hx eq ha]

theorem Matches.consistent {x y w : Word} (a : T.Matches Ψ x w) (b : T.Matches Ψ y w) :
    ¬ T.Conflict Ψ x y := by
  rintro ⟨i,hx,hy,ne⟩
  obtain ⟨_,ax⟩ := Option.ne_none_iff_exists'.mp hx
  obtain ⟨_,ay⟩ := Option.ne_none_iff_exists'.mp hy
  exact ne ((a i (List.mem_range.mpr (Ψ.bound ax)) hx).trans
    (b i (List.mem_range.mpr (Ψ.bound ay)) hy).symm)

/-- A single finite level can certify all the projection symbols up to n.
A candidate only tests alternatives that agree *literally* through position j-1. -/
def DecidesAt (T : Tree S D φ) (Ψ : Functional) (k : L) (x w : Word) (j : ℕ) :=
  ∀ y ∈ S.level x.length, y.take j = x.take j → T.Matches Ψ y w →
    S.tab.project k (x.take (j+1)) = S.tab.project k (y.take (j+1))

def Candidate (T : Tree S D φ) (Ψ : Functional) (k : L) (n : ℕ) (x w : Word) :=
  S.Legal x ∧ n < x.length ∧ ∀ j ∈ List.range (n+1), T.DecidesAt Ψ k x w j

/-- Any local record covering j continues to work at every larger level.
The computation deciding when to stop need not know the height of that record. -/
theorem OftenCovered.eventually_decides (h : T.OftenCovered Ψ k Z)
    (ns : T.NoConflict Ψ k) (hz : S.Path Z) (hy : Ψ.Computes (T.image Z) Y) (j : ℕ) :
    ∃ H > j, ∀ m ≥ H, T.DecidesAt Ψ k (initial Z m) (initial Y (T.height m)) j := by
  obtain ⟨d,hd,cover⟩ := h j
  obtain ⟨s,H,hs,ls,b,rec⟩ := cover j (by simpa using hd)
  have ps : s <+: initial Z j := by
    have p := hs.take j
    rwa [List.take_of_length_le ls,take_initial Z hd.le] at p
  refine ⟨H,b,?_⟩
  intro m hm y mem same matchY
  rw [initial_length] at mem
  have lj := b.le.trans hm
  have sy : s <+: y.take H := by
    have p : s <+: y.take j := by rwa [same,take_initial Z lj]
    -- The prefix of length j of y.take H is still y.take j.
    have r := List.take_prefix j (y.take H)
    rw [List.take_take,min_eq_left b.le] at r
    exact p.trans r
  have tr := S.mem_level hz m
  have tx := S.mem_level hz H
  have ty := Space.take_level mem hm
  have agree : S.tab.project k (initial Z H) = S.tab.project k (y.take H) := by
    by_contra bad
    have c := rec.2 tx ty (ps.trans (initial_prefix Z b.le)) sy bad
    exact (ns.matches hz hy tr rfl).consistent matchY
      (Tree.conflict_mono c (S.legal_of_mem tx) (S.legal_of_mem ty)
        (S.legal_of_mem tr) (S.legal_of_mem mem) (initial_prefix Z hm) (List.take_prefix _ _))
  have e := project_take agree (j+1)
  rw [take_initial Z b,List.take_take,min_eq_left b] at e
  rwa [take_initial Z (le_trans b hm)]

theorem OftenCovered.exists_candidate (h : T.OftenCovered Ψ k Z)
    (ns : T.NoConflict Ψ k) (hz : S.Path Z) (hy : Ψ.Computes (T.image Z) Y) (n : ℕ) :
    ∃ m > n, T.Candidate Ψ k n (initial Z m) (initial Y (T.height m)) := by
  suffices ∃ H > n, ∀ m ≥ H, ∀ j < n+1,
      T.DecidesAt Ψ k (initial Z m) (initial Y (T.height m)) j by
    obtain ⟨m,hm,e⟩ := this
    exact ⟨m,hm,S.legal_of_mem (S.mem_level hz m),by simpa using hm,
      fun j hj => e m le_rfl j (List.mem_range.mp hj)⟩
  induction n with
  | zero =>
    obtain ⟨H,b,g⟩ := h.eventually_decides ns hz hy 0
    exact ⟨H,b,fun m hm j hj => (show j = 0 by omega) ▸ g m hm⟩
  | succ n ih =>
    obtain ⟨H,_,a⟩ := ih
    obtain ⟨K,b,g⟩ := h.eventually_decides ns hz hy (n+1)
    refine ⟨max H K,by omega,?_⟩
    intro m hm j hj
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with l | rfl
    · exact a m (by omega) j l
    · exact g m (by omega)

/-- The successful candidate may be off the final path. At the induction
step splice its stem onto the actual tail to obtain a matching alternative. -/
theorem Candidate.correct (ns : T.NoConflict Ψ k) (hz : S.Path Z)
    (hy : Ψ.Computes (T.image Z) Y) {x : Word} {n : ℕ}
    (c : T.Candidate Ψ k n x (initial Y (T.height x.length))) :
    (S.tab.project k x).getD n 0 = S.tab.proj k Z n := by
  obtain ⟨hx,len,check⟩ := c
  have tr := S.mem_level hz x.length
  have step (j : ℕ) (l : j ≤ n+1) :
      S.tab.project k (x.take j) = S.tab.project k ((initial Z x.length).take j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨y,mem,pre,eq⟩ := Space.splice (Space.take_level hx (show j ≤ x.length by omega))
        tr (by omega) (ih (by omega))
      exact (check j (List.mem_range.mpr l) y mem pre (ns.matches hz hy mem eq)).trans
        (project_take eq _)
  have e := step (n+1) le_rfl
  rw [take_initial Z len,S.tab.project_initial] at e
  have p := (List.take_prefix (n+1) x).map (S.tab.rep k)
  have v := prefix_get p (i := n) (by simp [len])
  change (S.tab.project k (x.take (n+1))).getD n 0 = (S.tab.project k x).getD n 0 at v
  rw [← v,e,initial_get _ (Nat.lt_succ_self n)]

end Tree
end LIS
