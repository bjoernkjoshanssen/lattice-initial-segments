module
public import LatticeInitialSegments.JumpGraph
public import LatticeInitialSegments.Computation

/-! The real-stage clock of full approximation. A history records one event per
instruction. The oldest refuted negative answer wins, deleting everything after
it. The evidence can come from the construction's own growing log. No bound on
when a stage refutes a given answer, or on the number of revisions, is assumed. -/
@[expose] public section
namespace LIS.Full

variable {E : Type}

/-- The parameter E can include the entire control state at a checkpoint.
Ordinary instructions and witnessed positive answers are never refuted. -/
structure Monitor (E : Type) where
  bad : ℕ → E → Bool
  fix : ℕ → E → E
  persists : ∀ {s t e}, s ≤ t → bad s e = true → bad t e = true
  fixed : ∀ {s e}, bad s e = true → ∀ t, bad t (fix s e) = false

namespace Monitor
variable (m : Monitor E)

/-- Check old questions first. Append the next instruction only if no
checkpoint is refuted. A correction discards even younger corrections. -/
def advance (s : ℕ) (next : E) : List E → List E
  | [] => [next]
  | e :: rest => if m.bad s e then [m.fix s e] else e :: advance s next rest

theorem advance_pr [Primcodable E] (test : Primrec₂ m.bad) (correct : Primrec₂ m.fix) :
    Primrec (fun z : ℕ × E × List E => m.advance z.1 z.2.1 z.2.2) := by
  let f := fun (z : ℕ × E × List E) (p : E × List E) =>
    bif m.bad z.1 p.1 then [m.fix z.1 p.1] else p.1 :: p.2
  have a : Primrec₂ f := Primrec.cond (test.comp (.comp .fst .fst) (.comp .fst .snd))
    (Primrec.list_cons.comp (correct.comp (.comp .fst .fst) (.comp .fst .snd)) (.const []))
    (Primrec.list_cons.comp (.comp .fst .snd) (.comp .snd .snd))
  refine (Primrec.list_foldr (h := f) (.comp .snd .snd)
    (Primrec.list_cons.comp (.comp .fst .snd) (.const [])) a).of_eq ?_
  rintro ⟨s,e,xs⟩
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons,advance,f] at *
    rw [ih]
    cases m.bad s x <;> rfl

def Sound (p : List E) := ∀ e ∈ p, ∀ t, m.bad t e = false

structure Run (h : ℕ → List E) : Prop where
  start : h 0 = []
  step : ∀ s, ∃ e, h (s+1) = m.advance s e (h s)

/-- A sound prefix only needs to appear once. -/
def Permanent (h : ℕ → List E) (p : List E) := m.Sound p ∧ ∃ s, p <+: h s

variable {m} {h : ℕ → List E} {p : List E}

theorem Sound.snoc (g : m.Sound p) {e : E} (he : ∀ t, m.bad t e = false) :
    m.Sound (p ++ [e]) := by
  intro x hx
  rcases List.mem_append.mp hx with q|q
  · exact g x q
  · obtain rfl := List.mem_singleton.mp q
    exact he

theorem Sound.advance_append (g : m.Sound p) (s : ℕ) (e : E) (xs : List E) :
    m.advance s e (p ++ xs) = p ++ m.advance s e xs := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have clean := g a List.mem_cons_self s
    have tail : m.Sound p := fun x hx => g x (List.mem_cons_of_mem _ hx)
    simp [advance,clean,ih tail]

namespace Run

theorem retained (r : m.Run h) (g : m.Sound p) {s : ℕ} (a : p <+: h s) :
    ∀ t ≥ s, p <+: h t := by
  intro t le
  induction t,le using Nat.le_induction with
  | base => exact a
  | succ t _ ih =>
    obtain ⟨xs,e⟩ := ih
    obtain ⟨next,step⟩ := r.step t
    rw [step,← e,g.advance_append]
    exact List.prefix_append _ _

/-- Keep track of the actual event that follows a sound prefix. If it
needs correction, the permanent history uses the witness available at
the first refutation after this occurrence. -/
theorem settle_next (r : m.Run h) (g : m.Sound p) {t : ℕ} {e : E}
    (pre : p ++ [e] <+: h t) :
    ((∀ u, m.bad u e = false) ∧ m.Permanent h (p ++ [e])) ∨
      ∃ u ≥ t, m.bad u e = true ∧ m.Permanent h (p ++ [m.fix u e]) := by
  classical
  by_cases ok : ∀ u, m.bad u e = false
  · exact .inl ⟨ok,g.snoc ok,t,pre⟩
  have bad : ∃ u, t ≤ u ∧ m.bad u e = true := by
    push Not at ok
    obtain ⟨u,hu⟩ := ok
    exact ⟨max t u,le_max_left _ _,m.persists (le_max_right _ _) (by simpa using hu)⟩
  let b := Nat.find bad
  have hb : t ≤ b ∧ m.bad b e = true := Nat.find_spec bad
  have keep (u : ℕ) (l : t ≤ u) (k : u ≤ b) : p ++ [e] <+: h u := by
    induction u,l using Nat.le_induction with
    | base => exact pre
    | succ u l ih =>
      have clean : m.bad u e = false := by
        by_contra! ne
        exact Nat.find_min bad k ⟨l,by simpa using ne⟩
      obtain ⟨ys,d⟩ := ih (by omega)
      obtain ⟨v,step⟩ := r.step u
      rw [step,← d,List.append_assoc,g.advance_append,List.singleton_append,advance,ite_eq_right
        (by simp [clean])]
      exact ⟨_,List.append_assoc _ _ _⟩
  obtain ⟨ys,d⟩ := keep b hb.1 le_rfl
  obtain ⟨v,step⟩ := r.step b
  refine .inr ⟨b,hb.1,hb.2,g.snoc (m.fixed hb.2),b+1,?_⟩
  rw [step,← d,List.append_assoc,g.advance_append,List.singleton_append,advance,ite_eq_left hb.2]

/-- Once the preceding instructions settle, the next instruction can need
at most one replacement. This works even if that replacement is caused by
data published during the very computation about to be discarded. -/
theorem extend (r : m.Run h) (a : m.Permanent h p) :
    ∃ e, m.Permanent h (p ++ [e]) := by
  obtain ⟨g,s,xs,hxs⟩ := a
  have more : ∃ t e, p ++ [e] <+: h t := by
    cases xs with
    | nil =>
      obtain ⟨e,step⟩ := r.step s
      refine ⟨s+1,e,?_⟩
      rw [step,← hxs,g.advance_append,advance]
    | cons e xs => exact ⟨s,e,xs,by simpa using hxs⟩
  obtain ⟨t,e,pre⟩ := more
  rcases r.settle_next g pre with ⟨_,kept⟩ | ⟨_,_,_,kept⟩ <;> exact ⟨_,kept⟩

theorem permanent_length (r : m.Run h) (n : ℕ) :
    ∃ p, p.length = n ∧ m.Permanent h p := by
  induction n with
  | zero => exact ⟨[],rfl,by simp [Sound],0,List.nil_prefix⟩
  | succ n ih =>
    obtain ⟨p,len,a⟩ := ih
    obtain ⟨e,b⟩ := r.extend a
    exact ⟨_,by simp [len],b⟩

theorem stabilizes (r : m.Run h) (n : ℕ) :
    ∃ p, p.length = n ∧ m.Sound p ∧ ∃ s, ∀ t ≥ s, p <+: h t := by
  obtain ⟨p,len,g,s,a⟩ := r.permanent_length n
  exact ⟨p,len,g,s,r.retained g a⟩

end Run
end Monitor

open scoped Computability

/-- The upper-bound direction of the limit lemma for Baire space, using
the project's jump and its relativized Post theorem. -/
theorem limit_le_jump (X : RealSeq) {f : ℕ → ℕ → ℕ} {G : RealSeq} (c : Computable₂ f)
    (lim : ∀ i, ∃ s, ∀ t ≥ s, f t i = G i) : oracle G ≤ᵀ oracle (Post.jump X) := by
  let test := fun z : ℕ => bif decide (f (z.unpair.2.unpair.1 + z.unpair.2.unpair.2) z.unpair.1.unpair.1 =
      z.unpair.1.unpair.2) then 0 else 1
  have a : Computable (fun z : ℕ =>
      f (z.unpair.2.unpair.1 + z.unpair.2.unpair.2) z.unpair.1.unpair.1) :=
    c.comp (Primrec.nat_add.to_comp.comp (Code.size_pr.comp Code.bits_pr).to_comp
      (Code.bits_pr.comp Code.bits_pr).to_comp) (Code.size_pr.comp Code.size_pr).to_comp
  have ct : Computable test := Computable.cond
    (Primrec.eq.decide.to_comp.comp a (Code.bits_pr.comp Code.size_pr).to_comp)
    (.const 0) (.const 1)
  apply RecursiveIn.iff_nat.mpr
  apply Post.of_graph_ce
  apply Post.to_jump
  refine ⟨test,Oracle.liftComp ct,fun i => ?_⟩
  obtain ⟨s,hs⟩ := lim i.unpair.1
  simp [test,Post.graph]
  constructor
  · intro e
    exact ⟨s,fun z => (hs _ (Nat.le_add_right s z)).trans e⟩
  · rintro ⟨n,h⟩
    exact (hs _ (Nat.le_add_left s n)).symm.trans (h s)

/-- The remaining progress obligation concerns only the permanent history.
Speculative work may shorten the real-stage output arbitrarily on revision. -/
theorem Monitor.Run.limit {m : Monitor E} {h : ℕ → List E} (r : m.Run h)
    (stem : E → Word) {out : ℕ → Word} (c : Computable out)
    (kept : ∀ s e, e ∈ h s → stem e <+: out s)
    (growth : ∀ i, ∃ n, ∀ p : List E, p.length = n → m.Permanent h p →
      ∃ e ∈ p, i < (stem e).length) :
    ∃ G : RealSeq, (∀ i, ∃ s, ∀ t ≥ s, (out t).getD i 0 = G i) ∧
      oracle G ≤ᵀ oracle (Post.jump (fun _ => 0)) := by
  have settled (i : ℕ) : ∃ a s, ∀ t ≥ s, (out t).getD i 0 = a := by
    obtain ⟨n,b⟩ := growth i
    obtain ⟨p,len,g,s,hp⟩ := r.stabilizes n
    obtain ⟨e,he,hi⟩ := b p len ⟨g,s,hp s le_rfl⟩
    refine ⟨(stem e).getD i 0,s,fun t ht => ?_⟩
    exact (prefix_get (kept t e ((hp t ht).mem he)) hi).symm
  choose G hg using settled
  have comp : Computable₂ (fun t i => (out t).getD i 0) :=
    (Primrec.list_getD 0).to_comp.comp (c.comp .fst) .snd
  exact ⟨G,hg,limit_le_jump _ comp hg⟩

end LIS.Full
