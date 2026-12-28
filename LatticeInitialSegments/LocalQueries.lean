module
public import LatticeInitialSegments.LocalRecords

/-! The local questions in a request for a new splitting level.

An oracle here is just persistent evidence for finite computations. An answer at
a prefix is also evidence at an extension, even if the latter has no published
image yet. The query protocol does not assume a total parent or total functional.
A negative answer immediately interrupts the request at its question stem. -/
@[expose] public section
namespace LIS.Full

/-- Evidence includes all answers already witnessed on shorter prefixes. -/
structure Evidence where
  holds : Word → ℕ → ℕ → Prop
  mono : ∀ ⦃x y z a⦄, x <+: y → holds x z a → holds y z a

def Evidence.Clash (E : Evidence) (x y : Word) :=
  ∃ z a b, E.holds x z a ∧ E.holds y z b ∧ a ≠ b

theorem Evidence.Clash.extend {E : Evidence} {x y u v : Word}
    (h : E.Clash x y) (l : x <+: u) (r : y <+: v) : E.Clash u v := by
  obtain ⟨z,a,b,f,g,ne⟩ := h
  exact ⟨z,a,b,E.mono l f,E.mono r g,ne⟩

variable {L : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  {d : ℕ} (P : Code.Presentation L d)

noncomputable abbrev product := P.alphabet Schedule.standard

/-- Delay h at absolute position m. The meet and homogeneity operations
will spend one stage of slack each. -/
def Tail (m h : ℕ) (w : Word) := P.Fits (fun i => m+i-h) w

variable {P}

theorem legal_iff (x : Word) : (product P).Legal x ↔ Tail P 0 0 x := by
  rw [Space.legal_iff]
  simp [Tail,Code.Presentation.Fits,product,Code.Presentation.alphabet,
    Code.Presentation.space,Schedule.standard]

namespace Tail
variable {s x y : Word} {m h : ℕ}

theorem relax (f : Tail P m h x) {a : ℕ} (le : a ≤ h) : Tail P m a x :=
  fun i hi => lt_of_lt_of_le (f i hi) (P.grows (Nat.sub_le_sub_left le _))

theorem append (f : Tail P m h x) (g : Tail P (m+x.length) h y) :
    Tail P m h (x ++ y) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases b : i < x.length
  · simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_left b] using f i b
  · have l := g (i-x.length) (by omega)
    dsimp at l
    rw [show m + x.length + (i-x.length) = m+i by omega] at l
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega : x.length ≤ i)]
      using l

theorem legal (hs : (product P).Legal s) (f : Tail P s.length h x) :
    (product P).Legal (s ++ x) := by
  rw [legal_iff] at hs ⊢
  exact hs.append (by simpa using f.relax (Nat.zero_le h))

end Tail

variable (P)

/-- This is the promise carried over from the last rank drop. -/
def Respects (o : Word) (k : L) (E : Evidence) :=
  ∀ ⦃x y⦄, (product P).Legal x → (product P).Legal y → o <+: x → o <+: y →
    P.unionTable.project k x = P.unionTable.project k y → ¬ E.Clash x y

/-- No conflicting evidence modulo k anywhere in the delayed cone. -/
def Silent (E : Evidence) (s : Word) (h : ℕ) (k : L) :=
  ∀ ⦃u v⦄, Tail P s.length h u → Tail P s.length h v →
    P.unionTable.project k u = P.unionTable.project k v → ¬ E.Clash (s ++ u) (s ++ v)

/-- The two reasons for interrupting a call at r. -/
def Reason (E : Evidence) (k : L) (r : Word) :=
  (∃ l < k, 2 ≤ r.length ∧ Silent P E r 2 l) ∨
    ∃ h ≤ 1, h ≤ r.length ∧ ∃ z, ∀ w, Tail P r.length h w → ∀ a, ¬ E.holds (r ++ w) z a

/-- Both negative replies supply a legal place for the parent to act,
extending the actual commitment o. -/
def Interrupted (o : Word) (k : L) (E : Evidence) :=
  ∃ r, o <+: r ∧ (product P).Legal r ∧ Reason P E k r

/-- A bounded decision tree specified by its introduction rules. C is the
information known from earlier replies. An output must work for *all* E
consistent with C. A question must handle every positive witness, while its
negative reply goes directly to Interrupted. The wait case must refute
the promise from the replies alone. This counts queries, not time. -/
inductive Protocol (o : Word) (k : L) {B : Type} (R : Evidence → B → Prop) :
    ℕ → (Evidence → Prop) → Prop where
  | done {n C} (b : B) (ok : ∀ E, C E → R E b) : Protocol o k R n C
  | wait {n C} (refuted : ∀ E, C E → ¬ Respects P o k E) : Protocol o k R n C
  | split {n C} (s : Word) (l : L) (pre : o <+: s) (hs : (product P).Legal s)
      (lt : l < k) (room : 2 ≤ s.length)
      (yes : ∀ u v z a b, Tail P s.length 2 u → Tail P s.length 2 v →
        P.unionTable.project l u = P.unionTable.project l v → a ≠ b →
        Protocol o k R n (fun E => C E ∧ E.holds (s ++ u) z a ∧ E.holds (s ++ v) z b)) :
      Protocol o k R (n+1) C
  | converge {n C} (s : Word) (h z : ℕ) (pre : o <+: s) (hs : (product P).Legal s)
      (le : h ≤ 1) (room : h ≤ s.length)
      (yes : ∀ w a, Tail P s.length h w →
        Protocol o k R n (fun E => C E ∧ E.holds (s ++ w) z a)) :
      Protocol o k R (n+1) C

variable {P} {o : Word} {k : L} {B : Type} {R : Evidence → B → Prop}
  {n : ℕ} {C : Evidence → Prop}

/-- The same conclusion is justified both in the union and at every
sufficiently late finite stage. -/
def Supported (E : Evidence) (f : ℕ → Evidence) (C : Evidence → Prop) :=
  C E ∧ ∃ t, ∀ s ≥ t, C (f s)

variable {E : Evidence} {f : ℕ → Evidence}

theorem Supported.map {D : Evidence → Prop} (a : Supported E f C) (h : ∀ F, C F → D F) :
    Supported E f D := by
  obtain ⟨c,t,b⟩ := a
  exact ⟨h _ c,t,fun s le => h _ (b s le)⟩

theorem Supported.conj {D : Evidence → Prop} (a : Supported E f C) (b : Supported E f D) :
    Supported E f (fun F => C F ∧ D F) := by
  obtain ⟨u,i,hi⟩ := a
  obtain ⟨v,j,hj⟩ := b
  exact ⟨⟨u,v⟩,max i j,fun s h =>
    ⟨hi s (le_trans (le_max_left _ _) h),hj s (le_trans (le_max_right _ _) h)⟩⟩

namespace Protocol

/-- Each successful output, and also each reason for waiting, follows
from finite evidence. A negative reply refers to the union alone. -/
theorem resolve (p : Protocol P o k R n C)
    (stage : ∀ ⦃x z a⦄, E.holds x z a → Supported E f (fun F => F.holds x z a))
    (known : Supported E f C) :
    Interrupted P o k E ∨ Supported E f (fun F => ¬ Respects P o k F) ∨
      ∃ b, Supported E f (fun F => R F b) := by
  induction p with
  | done b ok => exact .inr (.inr ⟨b,known.map ok⟩)
  | wait refuted => exact .inr (.inl (known.map refuted))
  | split s l pre hs lt room _ ih =>
    by_cases no : Silent P E s 2 l
    · exact .inl ⟨s,pre,hs,.inl ⟨l,lt,room,no⟩⟩
    unfold Silent at no
    push Not at no
    obtain ⟨u,v,hu,hv,e,z,a,b,h,g,ne⟩ := no
    exact ih u v z a b hu hv e ne (known.conj ((stage h).conj (stage g)))
  | converge s h z pre hs le room _ ih =>
    by_cases hit : ∃ w a, Tail P s.length h w ∧ E.holds (s ++ w) z a
    · obtain ⟨w,a,hw,ans⟩ := hit
      exact ih w a hw (known.conj (stage ans))
    exact .inl ⟨s,pre,hs,.inr ⟨h,le,room,z,fun w hw a e => hit ⟨w,a,hw,e⟩⟩⟩

theorem sound (p : Protocol P o k R n C) (E : Evidence) (known : C E)
    (ns : Respects P o k E) :
    Interrupted P o k E ∨ ∃ b, R E b := by
  rcases p.resolve (E := E) (f := fun _ => E) (fun _ _ _ h => ⟨h,0,fun _ _ => h⟩)
      ⟨known,0,fun _ _ => known⟩ with no|wait|⟨b,good⟩
  · exact .inl no
  · exact (wait.1 ns).elim
  · exact .inr ⟨b,good.1⟩

theorem weaken {D : Evidence → Prop} (p : Protocol P o k R n C) (le : ∀ E, D E → C E) :
    Protocol P o k R n D := by
  induction p generalizing D with
  | done b ok => exact .done b fun E he => ok E (le E he)
  | wait refuted => exact .wait fun E he => refuted E (le E he)
  | split s l pre hs lt room _ ih =>
    exact .split s l pre hs lt room fun u v z a b hu hv eq ne =>
      ih u v z a b hu hv eq ne (fun E h => ⟨le E h.1,h.2⟩)
  | converge s h z pre hs l room _ ih =>
    exact .converge s h z pre hs l room fun w a hw =>
      ih w a hw (fun E e => ⟨le E e.1,e.2⟩)

theorem extra (m : ℕ) (p : Protocol P o k R n C) :
    Protocol P o k R (m+n) C := by
  induction p with
  | done b ok => exact .done b ok
  | wait refuted => exact .wait refuted
  | split s l pre hs lt room _ ih => exact .split s l pre hs lt room ih
  | converge s h z pre hs le room _ ih => exact .converge s h z pre hs le room ih

theorem bind {A : Type} {S : Evidence → A → Prop} {m : ℕ}
    (p : Protocol P o k R n C)
    (go : ∀ b, Protocol P o k S m (fun E => C E ∧ R E b)) :
    Protocol P o k S (m+n) C := by
  induction p with
  | done b ok =>
    rw [Nat.add_comm]
    exact extra _ ((go b).weaken fun E e => ⟨e,ok E e⟩)
  | wait refuted => exact .wait refuted
  | split s l pre hs lt room _ ih =>
    exact .split s l pre hs lt room fun u v z a b hu hv eq ne =>
      ih u v z a b hu hv eq ne (fun b => (go b).weaken fun _ e => ⟨e.1.1,e.2⟩)
  | converge s h z pre hs l room _ ih =>
    exact .converge s h z pre hs l room fun w a hw =>
      ih w a hw (fun b => (go b).weaken fun _ e => ⟨e.1.1,e.2⟩)

/-- At the three interior vertices, append each new suffix to all three
words. Thus the negative exit, if any, remains in the original cone. -/
theorem middle {x y w : Word} {m h : ℕ} (z : ℕ) (le : h ≤ 1) (room : h ≤ m)
    (hx : (product P).Legal x) (hy : (product P).Legal y) (hw : (product P).Legal w)
    (px : o <+: x) (py : o <+: y) (pw : o <+: w)
    (lx : x.length = m) (ly : y.length = m) (lw : w.length = m)
    (go : ∀ v a b c, Tail P m h v → Protocol P o k R n (fun E => C E ∧
      E.holds (x ++ v) z a ∧ E.holds (y ++ v) z b ∧ E.holds (w ++ v) z c)) :
    Protocol P o k R (n+3) C := by
  apply Protocol.converge x h z px hx le (by omega)
  intro u a hu
  rw [lx] at hu
  apply Protocol.converge (y ++ u) h z (py.trans (List.prefix_append _ _))
    (Tail.legal hy (by rwa [ly])) le (by rw [List.length_append]; omega)
  intro v b hv
  rw [List.length_append,ly] at hv
  have huv := hu.append hv
  apply Protocol.converge (w ++ (u ++ v)) h z (pw.trans (List.prefix_append _ _))
    (Tail.legal hw (by rwa [lw])) le (by rw [List.length_append]; omega)
  intro t c ht
  rw [List.length_append,lw] at ht
  apply (go _ a b c (huv.append ht)).weaken
  rintro E ⟨⟨⟨e,f⟩,g⟩,i⟩
  refine ⟨e,?_,?_,?_⟩
  · simpa only [List.append_assoc] using E.mono (List.prefix_append _ (v ++ t)) f
  · simpa only [List.append_assoc] using E.mono (List.prefix_append _ t) g
  · simpa only [List.append_assoc] using i

end Protocol
end LIS.Full
