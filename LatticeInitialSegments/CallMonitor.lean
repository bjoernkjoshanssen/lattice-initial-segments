module
public import LatticeInitialSegments.ReplayLimit

/-! The oldest-first revision machine can keep a specific positive
reply forever. A checkpoint records the transcript before the question.
Its correction adds exactly the witness for the resumed computation. -/
@[expose] public section
namespace LIS.Full

theorem Query.reply_mono {Q W : Type} [Primcodable Q] [Primcodable W] [Inhabited W]
    {c : Program} {l r : List Rows} {s t : ℕ} {q : Q} (pr : l <+: r) (le : s ≤ t)
    (hit : (reply W c (l,s,q)).isSome = true) :
    (reply W c (r,t,q)).isSome = true := by
  simp only [reply,Option.isSome_map] at hit ⊢
  have bad : refuted W c l s (q,none) = true := hit
  exact refuted_mono pr le bad

namespace Dialogue
variable {L A : Type}

/-- Source, saved positive transcript, next command, and optional correction. -/
abbrev Ticket (L A : Type) := (Query.Source × List ℕ × Command L A) × Option ℕ

def save (src : Query.Source) (f : Play L A) (hist : List ℕ) : Ticket L A :=
  ((src,hist,f hist),none)

variable [Primcodable L] (codes : Codes)

theorem save_comp [Primcodable A] {X : Type} [Primcodable X] {f : X → Play L A}
    (hf : Computable₂ f) :
    Computable (fun z : X × Query.Source × List ℕ => save z.2.1 (f z.1) z.2.2) := by
  have src : Computable (fun z : X × Query.Source × List ℕ => z.2.1) := .comp .fst .snd
  have h : Computable (fun z : X × Query.Source × List ℕ => z.2.2) := .comp .snd .snd
  exact (src.pair (h.pair (hf.comp .fst h))).pair (.const none)

def correct (l : List Rows) (t : ℕ) (e : Ticket L A) : Ticket L A :=
  (e.1,answer codes (e.1.1,l,t) e.1.2.2)

def refuted (l : List Rows) (t : ℕ) (e : Ticket L A) :=
  !e.2.isSome && (correct codes l t e).2.isSome

theorem correct_pr [Primcodable A] :
    Primrec (fun z : List Rows × ℕ × Ticket L A => correct codes z.1 z.2.1 z.2.2) := by
  have e : Primrec (fun z : List Rows × ℕ × Ticket L A => z.2.2.1) :=
    .comp .fst (.comp .snd .snd)
  exact e.pair ((answer_pr codes).comp ((Primrec.fst.comp e).pair
    (Primrec.fst.pair (.comp .fst .snd))) (.comp .snd (.comp .snd e)))

theorem refuted_pr [Primcodable A] :
    Primrec (fun z : List Rows × ℕ × Ticket L A => refuted codes z.1 z.2.1 z.2.2) :=
  Primrec.and.comp (Primrec.not.comp (Primrec.option_isSome.comp
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    (Primrec.option_isSome.comp (Primrec.snd.comp (correct_pr codes)))

variable {codes} {s t : ℕ} {l r : List Rows} {e : Ticket L A}

theorem refuted_mono (pr : l <+: r) (le : s ≤ t)
    (h : refuted codes l s e = true) : refuted codes r t e = true := by
  obtain ⟨old,hit⟩ := Bool.and_eq_true_iff.mp h
  refine Bool.and_eq_true_iff.mpr ⟨old,?_⟩
  rcases e with ⟨⟨src,hist,_|⟨_|a,w,_|j,m,z⟩⟩,v⟩
  · contradiction
  · exact Query.reply_mono (W := Query.Answer) (c := codes.2)
      (q := (src,(w,m),z)) pr le hit
  · exact Query.reply_mono (W := Query.Pair) (c := codes.1) (q := (src,w,j)) pr le hit
  · contradiction
  · contradiction

/-- Both question types can occur in the same monitored history. -/
def watch (codes : Codes) (log : ℕ → List Rows)
    (inc : ∀ ⦃s t⦄, s ≤ t → log s <+: log t) : Monitor (Ticket L A) where
  bad t := refuted codes (log t) t
  fix t := correct codes (log t) t
  persists le := refuted_mono (inc le) le
  fixed h _ := by
    obtain ⟨_,hit⟩ := Bool.and_eq_true_iff.mp h
    simp only [refuted,hit,Bool.not_true,Bool.false_and]

end Dialogue
end LIS.Full
