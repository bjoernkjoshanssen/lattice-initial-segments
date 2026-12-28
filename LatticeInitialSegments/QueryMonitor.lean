module
public import LatticeInitialSegments.QueryTests
public import LatticeInitialSegments.Checkpoints

/-! Bounded refutation of a provisional negative answer. Enumerate both the
finite candidate and the snapshot it uses. Only compare the snapshot with
the current log, so an ever-growing log cannot outrun the simulation.
A successful correction retains the witness for the waiting continuation. -/
@[expose] public section
namespace LIS.Full.Query
open Encodable Nat.Partrec.Code

variable {Q W : Type} [Primcodable Q] [Primcodable W]

/-- A program accepting exactly the finite witnesses for this question. -/
def Accepts (c : Program) (test : Q → List Rows → W → Prop) :=
  ∀ q l w, encode true ∈ c.eval (encode (q,l,w)) ↔ test q l w

theorem compile {test : Q → List Rows → W → Prop}
    (check : Checks (@id ℕ) (fun _ (x : Q × List Rows × W) => test x.1 x.2.1 x.2.2)) :
    ∃ c, Accepts c test := by
  obtain ⟨f,u,h⟩ := check
  obtain ⟨c,hc⟩ := index_exists (u.compute 0)
  refine ⟨c,?_⟩
  intro q l w
  rw [hc,Part.mem_some_iff,encode_injective.eq_iff,eq_comm]
  exact h 0 _

/-- A snapshot, the stage clock, and the question are the sole inputs.
The proposed prefix and witness are decoded from one natural number. -/
abbrev Input (Q : Type) := List Rows × ℕ × Q

def attempt (W : Type) [Primcodable W] [Inhabited W] (c : Program)
    (x : Input Q) (i : ℕ) : Option ℕ :=
  let y : List Rows × W := unpack i
  if y.1 = x.1.take y.1.length ∧
      evaln x.2.1 c (encode (x.2.2,y)) = some (encode true) then some i else none

variable [Inhabited W] {c : Program} {x : Input Q} {i n : ℕ}

theorem attempt_pr (c : Program) : Primrec₂ (attempt (Q := Q) W c) := by
  have v : Primrec (fun z : Input Q × ℕ => (unpack z.2 : List Rows × W)) :=
    unpack_pr.comp .snd
  have l := Primrec.fst.comp v
  have p := Primrec.eq.comp l (Primrec.list_take.comp (Primrec.list_length.comp l)
    (.comp .fst .fst))
  have yes := Primrec.eq.comp (primrec_evaln.comp
    (((Primrec.fst.comp (.comp .snd .fst)).pair (.const c)).pair
      (Primrec.encode.comp ((Primrec.snd.comp (.comp .snd .fst)).pair v)))) (.const (some (encode true)))
  exact Primrec.ite (p.and yes) (Primrec.option_some.comp .snd) (.const none)

theorem attempt_iff {j : ℕ} :
    attempt W c x i = some j ↔ i = j ∧
      (unpack j : List Rows × W).1 <+: x.1 ∧
      evaln x.2.1 c (encode (x.2.2,(unpack j : List Rows × W))) = some (encode true) := by
  simp only [attempt,List.prefix_iff_eq_take]
  split
  · rename_i h
    simp only [Option.some.injEq]
    exact ⟨by rintro rfl; exact ⟨rfl,h⟩,And.left⟩
  · rename_i h
    simp only [reduceCtorEq,false_iff,not_and]
    rintro rfl f g
    exact h ⟨f,g⟩

def scan (W : Type) [Primcodable W] [Inhabited W] (c : Program) (x : Input Q) :
    ℕ → Option ℕ :=
  Nat.rec none fun i old => Option.casesOn old (attempt W c x i) some

theorem scan_pr (c : Program) : Primrec₂ (scan (Q := Q) W c) :=
  Primrec.nat_rec (g := fun x p => Option.casesOn (motive := fun _ => Option ℕ) p.2
      (attempt W c x p.1) some)
    (.const none) (Primrec.option_casesOn (g := fun _ a => some a) (.comp .snd .snd)
      ((attempt_pr c).comp .fst (.comp .fst .snd)) (Primrec.option_some.comp .snd))

theorem scan_sound (a : scan W c x n = some i) : i < n ∧ attempt W c x i = some i := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    change Option.casesOn (motive := fun _ => Option ℕ) (scan W c x n)
      (attempt W c x n) some = some i at a
    cases h : scan W c x n with
    | none =>
      rw [h] at a
      have e := (attempt_iff.mp (show attempt W c x n = some i from a)).1
      subst i
      exact ⟨Nat.lt_succ_self _,a⟩
    | some j =>
      rw [h] at a
      obtain rfl := Option.some.inj (show some j = some i from a)
      exact ⟨(ih h).1.trans (Nat.lt_succ_self _),(ih h).2⟩

theorem scan_complete (b : i < n) (h : attempt W c x i = some i) :
    ∃ j, scan W c x n = some j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases lt : i < n
    · obtain ⟨j,e⟩ := ih lt
      exact ⟨j,by simp [scan] at e ⊢; rw [e]⟩
    · obtain rfl : i = n := by omega
      change ∃ j, Option.casesOn (motive := fun _ => Option ℕ) (scan W c x i)
        (attempt W c x i) some = some j
      cases g : scan W c x i with
      | none => exact ⟨i,h⟩
      | some j => exact ⟨j,rfl⟩

/-- A negative answer stores none. A correction stores a code for the
snapshot and the precise witness to pass to the positive continuation. -/
abbrev Event (Q : Type) := Q × Option ℕ

def correct (W : Type) [Primcodable W] [Inhabited W] (c : Program)
    (l : List Rows) (t : ℕ) (e : Event Q) : Event Q :=
  (e.1,scan W c (l,t,e.1) t)

def refuted (W : Type) [Primcodable W] [Inhabited W] (c : Program)
    (l : List Rows) (t : ℕ) (e : Event Q) :=
  !e.2.isSome && (correct W c l t e).2.isSome

/-- Bounded work given the current rows, with no hypothesis on the
computability of the sequence of logs. -/
theorem correct_pr (c : Program) :
    Primrec (fun z : List Rows × ℕ × Event Q => correct W c z.1 z.2.1 z.2.2) := by
  have q : Primrec (fun z : List Rows × ℕ × Event Q => z.2.2.1) := .comp .fst (.comp .snd .snd)
  have t : Primrec (fun z : List Rows × ℕ × Event Q => z.2.1) := .comp .fst .snd
  exact q.pair ((scan_pr c).comp (Primrec.fst.pair (t.pair q)) t)

theorem refuted_pr (c : Program) :
    Primrec (fun z : List Rows × ℕ × Event Q => refuted W c z.1 z.2.1 z.2.2) :=
  Primrec.and.comp (Primrec.not.comp (Primrec.option_isSome.comp
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    (Primrec.option_isSome.comp (Primrec.snd.comp (correct_pr c)))

variable {e : Event Q} {l : List Rows} {t : ℕ}

theorem refuted_iff :
    refuted W c l t e = true ↔ e.2 = none ∧ ∃ i, scan W c (l,t,e.1) t = some i := by
  simp [refuted,correct,Option.isSome_iff_exists]

theorem refuted_mono {r : List Rows} {u : ℕ} (p : l <+: r) (le : t ≤ u)
    (a : refuted W c l t e = true) : refuted W c r u e = true := by
  obtain ⟨no,i,h⟩ := refuted_iff.mp a
  obtain ⟨b,yes⟩ := scan_sound h
  obtain ⟨_,pre,ev⟩ := attempt_iff.mp yes
  exact refuted_iff.mpr ⟨no,scan_complete (b.trans_le le)
    (attempt_iff.mpr ⟨rfl,pre.trans p,evaln_mono le ev⟩)⟩

theorem corrected (a : refuted W c l t e = true) (r : List Rows) (u : ℕ) :
    refuted W c r u (correct W c l t e) = false := by
  obtain ⟨_,i,h⟩ := refuted_iff.mp a
  simp [refuted,correct,h]

variable (W) (c) (log : ℕ → List Rows)

def monitor (inc : ∀ ⦃s t⦄, s ≤ t → log s <+: log t) : Monitor (Event Q) where
  bad t := refuted W c (log t) t
  fix t := correct W c (log t) t
  persists le := refuted_mono (inc le) le
  fixed a _ := corrected a _ _

variable {W c log} {test : Q → List Rows → W → Prop}

theorem Accepts.correction (ok : Accepts c test) (a : refuted W c l t e = true) :
    ∃ i, correct W c l t e = (e.1,some i) ∧
      (unpack i : List Rows × W).1 <+: l ∧
      test e.1 (unpack i : List Rows × W).1 (unpack i : List Rows × W).2 := by
  obtain ⟨_,i,h⟩ := refuted_iff.mp a
  obtain ⟨_,pre,ev⟩ := attempt_iff.mp (scan_sound h).2
  exact ⟨i,Prod.ext rfl h,pre,(ok _ _ _).mp (evaln_sound ev)⟩

/-- Every positive witness refutes a retained negative eventually. The
witness can have come from an arbitrarily old, later discarded history. -/
theorem Accepts.eventually (ok : Accepts c test)
    (inc : ∀ ⦃s t⦄, s ≤ t → log s <+: log t) (q : Q) :
    (∃ t, (monitor W c log inc).bad t (q,none) = true) ↔ Found test log q := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨i,_,pre,v⟩ := ok.correction (l := log t) (t := t) (e := (q,none)) h
    exact ⟨t,_,_,pre,v⟩
  · rintro ⟨s,l,w,pre,v⟩
    obtain ⟨n,ev⟩ := evaln_complete.mp ((ok q l w).mpr v)
    let i := encode (l,w)
    let u := max (max s n) (i+1)
    have su : s ≤ u := le_trans (le_max_left _ _) (le_max_left _ _)
    have nu : n ≤ u := le_trans (le_max_right _ _) (le_max_left _ _)
    have b : i < u := le_max_right (max s n) (i+1)
    refine ⟨u,?_⟩
    change refuted W c (log u) u (q,none) = true
    rw [refuted_iff]
    refine ⟨rfl,scan_complete b (attempt_iff.mpr ⟨rfl,?_⟩)⟩
    simp only [i,unpack_encode]
    exact ⟨pre.trans (inc su),evaln_mono nu ev⟩

variable {L : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  {d : ℕ} (P : Code.Presentation L d)

/-- A single program works for all increasing logs. A permanently
unrefuted splitting question has exactly the silence used at restart. -/
theorem splitting_monitor [Primcodable L] :
    ∃ c, Accepts c (splitting P) ∧
      ∀ (log : ℕ → List Rows) (inc : ∀ ⦃s t⦄, s ≤ t → log s <+: log t) (q : Splitting L),
        (∀ t, (monitor Pair c log inc).bad t (q,none) = false) ↔
          Silent P ((observed log (FiniteUse.numbered q.1.1)).above q.1.2) q.2.1 2 q.2.2 := by
  obtain ⟨c,ok⟩ := compile (test := splitting P) (splitting_check P)
  refine ⟨c,ok,?_⟩
  intro log inc q
  simpa using not_congr ((ok.eventually inc q).trans (splitting_iff inc q))

/-- The same construction for convergence gives the negative fact used
at a divergence exit, without assuming parent totality. -/
theorem convergence_monitor :
    ∃ c, Accepts c (convergence P) ∧
      ∀ (log : ℕ → List Rows) (inc : ∀ ⦃s t⦄, s ≤ t → log s <+: log t) (q : Convergence),
        (∀ t, (monitor Answer c log inc).bad t (q,none) = false) ↔
          ∀ w, Tail P q.2.1.1.length q.2.1.2 w → ∀ a,
            ¬ ((observed log (FiniteUse.numbered q.1.1)).above q.1.2).holds (q.2.1.1 ++ w) q.2.2 a := by
  obtain ⟨c,ok⟩ := compile (test := convergence P) (convergence_check P)
  refine ⟨c,ok,?_⟩
  intro log inc q
  have eq := not_congr ((ok.eventually inc q).trans (convergence_iff q))
  simp only [not_exists,Bool.not_eq_true] at eq
  rw [eq]
  exact ⟨fun h w hw a g => h w a ⟨hw,g⟩,fun h w a g => h w g.1 a g.2⟩

end LIS.Full.Query
