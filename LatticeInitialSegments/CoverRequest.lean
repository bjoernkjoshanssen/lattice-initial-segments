module
public import LatticeInitialSegments.GrowRows

/-! A growing layer's part of a coverage request. The new rows are still
tentative when this protocol finishes. Both possible calls to the parent
start at the image of the old commitment. -/
@[expose] public section
namespace LIS.Full
variable {L : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  {d : ℕ} (P : Code.Presentation L d)

/-- A record expressed in terms of the evidence seen by the local protocol. -/
def RowRecord (E : Evidence) (k : L) (l : List Rows) (s : Word) (H : ℕ) :=
  H < l.length ∧ ∀ ⦃x y⦄, x ∈ (product P).level H → y ∈ (product P).level H →
    s <+: x → s <+: y → P.unionTable.project k x ≠ P.unionTable.project k y →
      E.Clash (read l x) (read l y)

def Covered (E : Evidence) (k : L) (l : List Rows) (p : Word) :=
  ∀ j < p.length, ∃ s H, s <+: p ∧ s.length ≤ j ∧ j < H ∧ RowRecord P E k l s H

structure Batch (l : List Rows) (p : Word) (H : ℕ) (k : L) (E : Evidence)
    (r : List Rows) : Prop where
  earlier : l <+: r
  len : r.length = H+1
  good : Good P r
  record : RowRecord P E k r p H

variable {P} {l r : List Rows} {p s : Word} {k : L} {E : Evidence} {H : ℕ}

theorem RowRecord.extend (a : RowRecord P E k l s H) (pr : l <+: r) :
    RowRecord P E k r s H := by
  refine ⟨lt_of_lt_of_le a.1 pr.length_le,?_⟩
  intro x y hx hy sx sy ne
  rw [← read_prefix pr x (by rw [(product P).length_of_mem hx]; exact a.1),
      ← read_prefix pr y (by rw [(product P).length_of_mem hy]; exact a.1)]
  exact a.2 hx hy sx sy ne

/-- Reopen an arbitrary published input. H may be chosen much larger than
the depth actually requested. No commitment to a tentative leaf is used. -/
theorem extension_protocol (g : Good P l) (hp : (product P).Legal p)
    (b : p.length < l.length) (le : l.length ≤ H) (k : L) :
    Protocol P (read l p) k (Batch P l p H k)
      (7 * ((product P).level H).length ^ 2) (fun _ => True) := by
  cases H with
  | zero => omega
  | succ n =>
    obtain ⟨r,pr,len,gr⟩ := g.fill (by omega) le
    have bn : n < r.length := by omega
    obtain ⟨A,a⟩ := Trial.copy gr bn
    have above : A.Above p (read l p) := by
      intro x hx px
      rw [read_prefix pr p b]
      exact (a.before gr bn (show p.length ≤ n by omega) hp hx).2.mpr px
    rw [← Nat.zero_add (7 * _)]
    apply Protocol.bind (A.level_protocol above k)
    intro B
    apply Protocol.done (B.commit r)
    rintro E ⟨_,ext,sep⟩
    have count : (B.commit r).length = n+1+1 := by simp [Trial.commit,len]
    refine ⟨pr.trans (List.prefix_append _ _),count,Trial.commit_good gr len (a.extend ext),
      by omega,?_⟩
    intro x y hx hy px py ne
    rw [B.commit_read len hx,B.commit_read len hy]
    exact sep hx hy px py ne

/-- The width the older layer must cover before the batch can be published. -/
def demand (r : List Rows) (H : ℕ) := (read r (initial (fun _ => 0) H)).length

/-- The caller may choose any such w *after* the older layer replies.
Coverage below p is inherited, and the new record handles every new position. -/
theorem Batch.grant (a : Batch P l p H k E r) (b : p.length < l.length)
    (hp : (product P).Legal p) (old : Covered P E k l p)
    {w : Word} (hw : (product P).Legal w) (pw : p <+: w) (bound : w.length ≤ H) :
    w.length < r.length ∧ Covered P E k r w ∧
    (product P).Legal (read r w) ∧ read l p <+: read r w ∧
    (read r w).length ≤ demand r H := by
  have h := a.record.1
  have bw := lt_of_le_of_lt bound h
  refine ⟨bw,?_,a.good.legal bw hw,?_,a.good.monotone_length h bound hw ((product P).zero_mem H)⟩
  · intro j hj
    by_cases e : j < p.length
    · obtain ⟨s,m,sp,sj,jm,rec⟩ := old j e
      exact ⟨s,m,sp.trans pw,sj,jm,rec.extend a.earlier⟩
    · exact ⟨p,H,pw,le_of_not_gt e,lt_of_lt_of_le hj bound,a.record⟩
  · rw [read_prefix a.earlier p b]
    exact (a.good.order (lt_of_lt_of_le b a.earlier.length_le) bw hp hw).mpr pw

/-- A successful reply to a call at o authorizes every legal choice in
the specified range. The predicate can include all older coverage obligations. -/
def Room (P : Code.Presentation L d) (o : Word) (D : ℕ) (ready : Word → Prop) :=
  ∀ ⦃x⦄, (product P).Legal x → o <+: x → x.length ≤ D → ready x

/-- An intervening fixed tree translates the entire requested range by
a single height computation. This also works across a change of lattice. -/
theorem Room.fixed {M : Type} [Lattice M] [BoundedOrder M] [Finite M] [Nontrivial M]
    {e : ℕ} {Q : Code.Presentation M e} {φ : Map M L}
    (T : Tree (product P) (product Q) φ) (hp : (product P).Legal p)
    {ready : Word → Prop} (a : Room Q (T.node p) (T.height H) ready) :
    Room P p H (fun w => ready (T.node w)) := by
  intro w hw pw le
  apply a (T.legal hw) ((T.order hp hw).mpr pw)
  rw [T.height_eq hw]
  exact ((T.order ((product P).zero_mem w.length) ((product P).zero_mem H)).mpr
    (initial_prefix (fun _ => 0) le)).length_le

/-- The outgoing request can be fixed before learning which choices its
parent will authorize. Only a successful return licenses the local action. -/
theorem cover_step (g : Good P l) (hp : (product P).Legal p) (b : p.length < l.length)
    (old : Covered P E k l p) (ns : Respects P (read l p) k E) (depth : ℕ)
    (go : p.length < depth) :
    let h := max l.length depth
    ∃ D ≥ (read l p).length,
      (∃ r, Batch P l p h k E r ∧ D = demand r h ∧
        ∀ ready, Room P (read l p) D ready →
          Room P p depth (fun x =>
            x.length < r.length ∧ Covered P E k r x ∧ ready (read r x))) ∨
      (∃ w, read l p <+: w ∧ (product P).Legal w ∧ D = w.length ∧
        Reason P E k w ∧
        ∀ ready, Room P (read l p) D ready → ready w) := by
  let h := max l.length depth
  have bd : depth ≤ h := le_max_right _ _
  rcases (extension_protocol g hp b (le_max_left _ depth) k).sound E trivial ns with no|⟨r,a⟩
  · obtain ⟨w,q,hw,reason⟩ := no
    exact ⟨w.length,q.length_le,.inr ⟨w,q,hw,rfl,reason,fun _ ok => ok hw q le_rfl⟩⟩
  · have limit := (a.grant b hp old hp (List.prefix_refl _) (go.le.trans bd)).2.2.2.2
    rw [← read_prefix a.earlier p b] at limit
    refine ⟨demand r h,limit,.inl ⟨r,a,rfl,?_⟩⟩
    intro ready ok x hx px lx
    obtain ⟨br,c,legal,pre,len⟩ := a.grant b hp old hx px (lx.trans bd)
    exact ⟨br,c,ok legal pre len⟩

end LIS.Full
