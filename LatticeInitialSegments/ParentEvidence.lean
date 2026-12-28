module
public import LatticeInitialSegments.CoverRequest

/-! Questions on a possibly partial parent. A witness cites an actual stage
and a published prefix. When the parent survives, this has exactly the
ordinary finite-oracle semantics, including on discarded branches. -/
@[expose] public section
namespace LIS.Full

/-- A finite witness for a computation. The parent log may stop growing. -/
def Seen (log : ℕ → List Rows) (Ψ : Functional) (x : Word) (z a : ℕ) (w : ℕ × Word) :=
  w.2 <+: x ∧ w.2.length < (log w.1).length ∧ Ψ.eval (z,read (log w.1) w.2) = some a

def observed (log : ℕ → List Rows) (Ψ : Functional) : Evidence where
  holds x z a := ∃ w, Seen log Ψ x z a w
  mono := by
    rintro x y z a p ⟨w,e,b,v⟩
    exact ⟨w,e.trans p,b,v⟩

variable {L M : Type} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]
  {S : Space L} {D : Space M} {φ : Map M L} {E : Evidence} {Ψ : Functional}

def Evidence.Realizes (E : Evidence) (T : Tree S D φ) (Ψ : Functional) :=
  ∀ ⦃x z a⦄, S.Legal x → (E.holds x z a ↔ Ψ.eval (z,T.node x) = some a)

theorem legal_prefix {x y : Word} (hy : S.Legal y) (p : x <+: y) : S.Legal x := by
  apply (S.legal_iff _).mpr
  intro i hi
  rw [prefix_get p hi]
  exact S.legal hy i (hi.trans_le p.length_le)

/-- An available word already has its final answers, whether or not the
parent will ever be total. -/
theorem RowLog.at_row {q : RowLog} {t : ℕ}
    (good : ∀ t, GoodRows S D φ (q.rows t)) {x : Word} (hx : S.Legal x)
    (b : x.length < (q.rows t).length) (Ψ : Functional) (z a : ℕ) :
    (observed q.rows Ψ).holds x z a ↔ Ψ.eval (z,read (q.rows t) x) = some a := by
  refine ⟨?_,fun h => ⟨(t,x),List.prefix_refl _,b,h⟩⟩
  rintro ⟨⟨t',u⟩,p,bu,v⟩
  have pu := q.inc (le_max_left t' t)
  have px := q.inc (le_max_right t' t)
  have hu : S.Legal u := legal_prefix hx p
  have pre := ((good (max t' t)).order (lt_of_lt_of_le bu pu.length_le)
    (lt_of_lt_of_le b px.length_le) hu hx).mpr p
  rw [← read_prefix pu u bu,← read_prefix px x b] at pre
  exact Ψ.persists pre v

theorem RowLog.realizes {q : RowLog} {T : Tree S D φ}
    (u : q.Unbounded) (r : q.Reads T) (Ψ : Functional) :
    (observed q.rows Ψ).Realizes T Ψ := by
  intro x z a hx
  constructor
  · rintro ⟨⟨s,y⟩,p,b,v⟩
    apply Ψ.persists ((T.order (legal_prefix hx p) hx).mpr p)
    rw [r s y b]
    exact v
  · intro h
    obtain ⟨t,b⟩ := u x.length
    rw [r t x b] at h
    exact ⟨(t,x),List.prefix_refl _,b,h⟩

theorem Publication.at_row {q : Publication} {i t : ℕ}
    (good : ∀ t, GoodRows S D φ (q.rows i t)) {x : Word} (hx : S.Legal x)
    (b : x.length < (q.rows i t).length) (Ψ : Functional) (z a : ℕ) :
    (observed (q.rows i) Ψ).holds x z a ↔ Ψ.eval (z,read (q.rows i t) x) = some a :=
  RowLog.at_row (q := q.stream i) good hx b Ψ z a

theorem Publication.realizes {q : Publication} {i : ℕ} {T : Tree S D φ}
    (u : q.Unbounded i) (r : q.Reads i T) (Ψ : Functional) :
    (observed (q.rows i) Ψ).Realizes T Ψ :=
  RowLog.realizes (q := q.stream i) u r Ψ

theorem Evidence.Realizes.clash {T : Tree S D φ} (a : E.Realizes T Ψ)
    {x y : Word} (hx : S.Legal x) (hy : S.Legal y) :
    E.Clash x y ↔ T.Conflict Ψ x y := by
  constructor
  · rintro ⟨z,i,j,u,v,ne⟩
    refine ⟨z,?_⟩
    rw [(a hx).mp u,(a hy).mp v]
    simp [ne]
  · rintro ⟨z,h,g,diff⟩
    obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp h
    obtain ⟨j,hj⟩ := Option.ne_none_iff_exists'.mp g
    exact ⟨z,i,j,(a hx).mpr hi,(a hy).mpr hj,fun e => diff (hi.trans (by rw [e,hj]))⟩

variable [Finite L] [Nontrivial L] {d : ℕ} {P : Code.Presentation L d}
  {k : L} {T : Tree (product P) D φ}

/-- The top promise holds even if the log is bounded. Compare two
witnesses at the longer of their two available prefixes. -/
theorem RowLog.respects_top {q : RowLog}
    (good : ∀ t, GoodRows (product P) D φ (q.rows t)) (Ψ : Functional) (o : Word) :
    Respects P o ⊤ (observed q.rows Ψ) := by
  intro x y hx hy _ _ e
  have eq : x = y := by
    simpa [Table.project,show P.unionTable.rep ⊤ = id from funext P.unionTable.rep_top] using e
  subst y
  rintro ⟨z,a,b,⟨⟨s,u⟩,pu,bu,va⟩,⟨⟨t,v⟩,pv,bv,vb⟩,ne⟩
  apply ne
  rcases List.prefix_or_prefix_of_prefix pu pv with p|p
  · have h := (at_row good (legal_prefix hx pv) (t := t) bv Ψ z a).mp ⟨(s,u),p,bu,va⟩
    exact Option.some.inj (h.symm.trans vb)
  · have h := (at_row good (legal_prefix hx pu) (t := s) bu Ψ z b).mp ⟨(t,v),p,bv,vb⟩
    exact Option.some.inj (va.symm.trans h)

theorem Publication.respects_top {q : Publication} {i : ℕ}
    (good : ∀ t, GoodRows (product P) D φ (q.rows i t)) (Ψ : Functional) (o : Word) :
    Respects P o ⊤ (observed (q.rows i) Ψ) :=
  RowLog.respects_top (q := q.stream i) good Ψ o

/-- A stage with a covered prefix suffices for each coordinate. Neither
that stage nor the particular record used there needs to be recognized. -/
theorem Publication.records_of_covered {q : Publication} {i : ℕ} {Z : RealSeq}
    (a : E.Realizes T Ψ)
    (good : ∀ t, Good P (q.rows i t))
    (often : ∀ j, ∃ m > j, ∃ t, Covered P E k (q.rows i t) (initial Z m)) :
    q.Records i (product P) T Ψ k Z := by
  intro j
  obtain ⟨m,jm,t,c⟩ := often j
  obtain ⟨s,H,pre,sj,jh,b,sep⟩ := c j (by simpa)
  have short : s <+: initial Z j := by
    rcases List.prefix_or_prefix_of_prefix pre (initial_prefix Z jm.le) with u|u
    · exact u
    · rw [u.eq_of_length_le (by simpa)]
  refine ⟨t,s,H,short,jh,b,?_⟩
  intro x y hx hy px py ne
  exact (a.clash ((good t).legal b hx) ((good t).legal b hy)).mp (sep hx hy px py ne)

open scoped Computability

/-- The promise at installation and repeated successful coverage give the
hypotheses of the local-record decoder from the publication argument. -/
theorem Publication.capture_of_covered {q : Publication} {i : ℕ} {Z : RealSeq}
    (a : E.Realizes T Ψ) (good : ∀ t, Good P (q.rows i t))
    (often : ∀ j, ∃ m > j, ∃ t, Covered P E k (q.rows i t) (initial Z m))
    (hz : (product P).Path Z) {t₀ : ℕ} (root : 0 < (q.rows i t₀).length)
    (ns : Respects P (read (q.rows i t₀) []) k E) :
    ∃ F : Tree (product P) (product P) (Map.ident L), q.Reads i F ∧
      ∀ Y, Ψ.Computes (T.image (F.image Z)) Y →
        oracle Y ≡ᵀ oracle ((product P).tab.proj k (F.image Z)) := by
  apply capture good (records_of_covered a good often) hz root
  intro n x y hx hy px py eq clash
  have lx := (product P).legal_of_mem hx
  have ly := (product P).legal_of_mem hy
  exact ns lx ly px py eq ((a.clash lx ly).mpr clash)

end LIS.Full
