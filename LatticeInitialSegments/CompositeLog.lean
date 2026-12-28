module
public import LatticeInitialSegments.CompositeLaws
public import LatticeInitialSegments.ParentEvidence

/-! A log for the physical composite, including at stages when the parent
is partial. Different frames may supply their rows at different times.
The clock value is common to the whole stack. -/
@[expose] public section
namespace LIS.Full.RowLog

def comp (a b : RowLog) : RowLog where
  rows t := composeRows (a.rows t) (b.rows t)
  inc := fun _ _ le => composeRows_prefix (a.inc le) (b.inc le)
  effective := composeRows_pr.to_comp.comp a.effective b.effective

/-- A finite input has some published image. -/
def Maps (p : RowLog) (x y : Word) :=
  ∃ t, x.length < (p.rows t).length ∧ read (p.rows t) x = y

variable {a b : RowLog} {x y z : Word}

theorem Maps.later (g : b.Maps x y) (s : ℕ) :
    ∃ t ≥ s, x.length < (b.rows t).length ∧ read (b.rows t) x = y := by
  obtain ⟨u,h,rfl⟩ := g
  have p := b.inc (le_max_right s u)
  exact ⟨_,le_max_left _ _,h.trans_le p.length_le,(read_prefix p x h).symm⟩

theorem Maps.unique (g : b.Maps x y) (h : b.Maps x z) : y = z := by
  obtain ⟨t,lt,rfl⟩ := g
  obtain ⟨s,le,_,rfl⟩ := h.later t
  exact read_prefix (b.inc le) _ lt

variable {L M N : Type} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]
  [Lattice N] [BoundedOrder N] {S : Space L} {A : Space M} {D : Space N}
  {φ : Map M L} {ψ : Map N M}

def Laws (p : RowLog) (S : Space L) (D : Space M) (φ : Map M L) :=
  ∀ t, GoodRows S D φ (p.rows t)

theorem Laws.comp (outer : a.Laws A D ψ) (inner : b.Laws S A φ) :
    (a.comp b).Laws S D (φ.comp ψ) :=
  fun t => (outer t).comp (inner t)

theorem Maps.legal (g : b.Maps x y) (good : b.Laws S A φ) (hx : S.Legal x) :
    A.Legal y := by
  obtain ⟨t,h,rfl⟩ := g
  exact (good t).legal h hx

/-- Availability means an actual chain of finite evaluations. Neither
factor needs to be total, and their witnesses need not be simultaneous. -/
theorem maps_comp (g : b.Laws S A φ) (hx : S.Legal x) :
    (a.comp b).Maps x z ↔ ∃ y, b.Maps x y ∧ a.Maps y z := by
  constructor
  · rintro ⟨t,h,rfl⟩
    obtain ⟨u,v⟩ := ((g t).available_at (a := a.rows t) hx).mp h
    exact ⟨_,⟨t,u,rfl⟩,⟨t,v,((g t).read_comp (a := a.rows t) h hx).symm⟩⟩
  · rintro ⟨y,⟨t,h,rfl⟩,out⟩
    obtain ⟨s,le,bound,eq⟩ := out.later t
    have e := read_prefix (b.inc le) _ h
    rw [e] at bound eq
    have fit := ((g s).available_at (a := a.rows s) hx).mpr
      ⟨h.trans_le (b.inc le).length_le,bound⟩
    exact ⟨s,fit,((g s).read_comp fit hx).trans eq⟩

/-- If the two surviving maps are total, a request at any fixed level
eventually fits in the composite. Conversely both logs below an unbounded
composite must be unbounded. -/
theorem unbounded_comp (g : b.Laws S A φ) :
    (a.comp b).Unbounded ↔ a.Unbounded ∧ b.Unbounded := by
  constructor
  · intro u
    have both (n : ℕ) : ∃ t, n < (a.rows t).length ∧ n < (b.rows t).length := by
      obtain ⟨t,h⟩ := u n
      obtain ⟨v,w⟩ := ((g t).available (a := a.rows t)).mp h
      exact ⟨t,((g t).growth v (S.zero_mem n)).trans_lt w,v⟩
    exact ⟨fun n => (both n).imp fun _ => And.left,fun n => (both n).imp fun _ => And.right⟩
  · rintro ⟨u,v⟩ n
    obtain ⟨s,h⟩ := v n
    obtain ⟨t,w⟩ := u (demand (b.rows s) n)
    have p := b.inc (le_max_left s t)
    rw [demand_prefix p h] at w
    exact ⟨max s t,((g _).available (a := a.rows (max s t))).mpr
      ⟨h.trans_le p.length_le,w.trans_le (a.inc (le_max_right _ _)).length_le⟩⟩

/-- Physical image lengths of available legal inputs are unbounded.
No effectiveness or coherence of the choice of these inputs is required. -/
def Progress (b : RowLog) (S : Space L) :=
  ∀ n, ∃ x y, S.Legal x ∧ b.Maps x y ∧ n < y.length

theorem Progress.unbounded (p : b.Progress S) (g : b.Laws S A φ) : b.Unbounded := by
  intro n
  induction n with
  | zero =>
    obtain ⟨_,_,_,⟨t,h,_⟩,_⟩ := p 0
    exact ⟨t,(Nat.zero_le _).trans_lt h⟩
  | succ n ih =>
    obtain ⟨t,h⟩ := ih
    obtain ⟨x,y,hx,seen,big⟩ := p (demand (b.rows t) n)
    obtain ⟨s,le,bound,rfl⟩ := seen.later t
    have pr := b.inc le
    rw [demand_prefix pr h] at big
    have grow : n < x.length := lt_of_not_ge fun small =>
      big.not_ge ((g s).monotone_length (h.trans_le pr.length_le) small hx (S.zero_mem n))
    exact ⟨s,(Nat.succ_le_of_lt grow).trans_lt bound⟩

theorem Unbounded.progress (u : b.Unbounded) (g : b.Laws S A φ) : b.Progress S := by
  intro n
  obtain ⟨t,h⟩ := u (n+1)
  have hx := S.zero_mem (n+1)
  exact ⟨_,_,S.legal_of_mem hx,⟨t,by simpa using h,rfl⟩,(g t).growth h hx⟩

/-- Recover the physical parent and interpret every finite-oracle test
in it, without computing the permanent history. -/
theorem Progress.recover (p : b.Progress S) (g : b.Laws S A φ) :
    ∃ T : Tree S A φ, b.Reads T ∧ ∀ Ψ, (observed b.rows Ψ).Realizes T Ψ := by
  have u := p.unbounded g
  obtain ⟨T,r⟩ := tree u g
  exact ⟨T,r,realizes u r⟩

end LIS.Full.RowLog
