module
public import LatticeInitialSegments.ParentStack
public import LatticeInitialSegments.ResumeCall

/-! Allow one history to mix different finite lattices, functionals and
parents. The monitor needs the encoded question and the finite test
program. It never has to reconstruct the lattice type. -/
@[expose] public section
namespace LIS.Full
open Encodable Nat.Partrec.Code

namespace Query
variable {Q W : Type} [Primcodable Q] [Primcodable W] [Inhabited W]

/-- The bounded scan is uniform in the program as well as its data. -/
theorem attempt_uniform : Primrec₂ (fun z : Program × Input ℕ => attempt W z.1 z.2) := by
  let T := (Program × Input ℕ) × ℕ
  have v : Primrec (fun z : T => (unpack z.2 : List Rows × W)) := unpack_pr.comp .snd
  have l := Primrec.fst.comp v
  have x : Primrec (fun z : T => z.1.2) := .comp .snd .fst
  have p := Primrec.eq.comp l (Primrec.list_take.comp (Primrec.list_length.comp l)
    (.comp .fst x))
  have yes := Primrec.eq.comp (primrec_evaln.comp
    (((Primrec.fst.comp (.comp .snd x)).pair (.comp .fst .fst)).pair
      (Primrec.encode.comp ((Primrec.snd.comp (.comp .snd x)).pair v)))) (.const (some (encode true)))
  exact Primrec.ite (p.and yes) (Primrec.option_some.comp .snd) (.const none)

theorem reply_uniform : Primrec (fun z : Program × Input ℕ => reply W z.1 z.2) := by
  let T := Program × Input ℕ
  have sc : Primrec₂ (fun z : T => scan W z.1 z.2) :=
    Primrec.nat_rec (g := fun (x : T) p => Option.casesOn (motive := fun _ => Option ℕ) p.2
      (attempt W x.1 x.2 p.1) some) (.const none)
      (Primrec.option_casesOn (g := fun _ a => some a) (.comp .snd .snd)
        (attempt_uniform.comp .fst (.comp .fst .snd)) (Primrec.option_some.comp .snd))
  exact Primrec.option_map (g := fun _ i => encode (unpack i : List Rows × W).2)
    (sc.comp .id (.comp .fst (.comp .snd .snd)))
    (Primrec.encode.comp (Primrec.snd.comp (unpack_pr.comp .snd)))

theorem reply_encoded (c : Program) (l : List Rows) (t : ℕ) (q : Q) :
    reply W c (l,t,encode q) = reply W c (l,t,q) := by
  have eq (i : ℕ) : attempt W c (l,t,encode q) i = attempt W c (l,t,q) i := by
    simp only [attempt,encode_prod_val,encode_nat]
    rfl
  have same (n : ℕ) : scan W c (l,t,encode q) n = scan W c (l,t,q) n := by
    unfold scan
    simp only [eq]
  exact congrArg (Option.map (fun i => encode (unpack i : List Rows × W).2)) (same t)

end Query

namespace Machine

/-- Immutable route, kind of witness, test program, encoded question. -/
abbrev Question := Route × Bool × Program × ℕ

def ask (r : Route) (codes : Dialogue.Codes) (src : Query.Source)
    {L A : Type} [Primcodable L] : Dialogue.Command L A → Option Question
  | some (none,s,some l,_,_) => some (r,true,codes.1,encode (src,s,l))
  | some (none,s,none,h,z) => some (r,false,codes.2,encode (src,(s,h),z))
  | _ => none

abbrev Reader := Route → List Rows

def inspect (v : Reader) (t : ℕ) (q : Question) : Option ℕ :=
  let x := (v q.1,t,q.2.2.2)
  bif q.2.1 then Query.reply Query.Pair q.2.2.1 x
  else Query.reply Query.Answer q.2.2.1 x

def supply (v : Reader) (t : ℕ) (q : Option Question) : Option ℕ :=
  q.bind fun y => inspect v t y

theorem supply_ask {L A : Type} [Primcodable L] (v : Reader) (t : ℕ) (r : Route)
    (codes : Dialogue.Codes) (src : Query.Source) (cmd : Dialogue.Command L A) :
    supply v t (ask r codes src cmd) = Dialogue.answer codes (src,v r,t) cmd := by
  rcases cmd with _|⟨_|a,s,_|j,h,z⟩
  · rfl
  · exact Query.reply_encoded (W := Query.Answer) codes.2 _ _ (src,(s,h),z)
  · exact Query.reply_encoded (W := Query.Pair) codes.1 _ _ (src,s,j)
  · rfl
  · rfl

theorem supply_mono {v u : Reader} {s t : ℕ} {q : Option Question}
    (inc : ∀ r, v r <+: u r) (le : s ≤ t) (h : (supply v s q).isSome = true) :
    (supply u t q).isSome = true := by
  rcases q with _|⟨r,_|_,c,n⟩
  · contradiction
  · exact Query.reply_mono (W := Query.Answer) (c := c) (q := n) (inc r) le h
  · exact Query.reply_mono (W := Query.Pair) (c := c) (q := n) (inc r) le h

theorem inspect_pr : Primrec (fun z : Memory × ℕ × Question =>
    inspect (view z.1 z.2.1) z.2.1 z.2.2) := by
  let T := Memory × ℕ × Question
  have q : Primrec (fun z : T => z.2.2) := .comp .snd .snd
  have t : Primrec (fun z : T => z.2.1) := .comp .fst .snd
  have l := view_pr.comp (Primrec.fst.pair (t.pair (.comp .fst q)))
  have b := Primrec.snd.comp (Primrec.snd.comp q)
  have x := (Primrec.fst.comp b).pair (l.pair (t.pair (.comp .snd b)))
  exact Primrec.cond (.comp .fst (.comp .snd q))
    ((Query.reply_uniform (W := Query.Pair)).comp x)
    ((Query.reply_uniform (W := Query.Answer)).comp x)

private theorem bind_tail {A B C D : Type} [Primcodable A] [Primcodable B] [Primcodable C] [Primcodable D]
    {g : A × B × C → Option D} (h : Primrec g) :
    Primrec (fun z : A × B × Option C => z.2.2.bind fun y => g (z.1,z.2.1,y)) := by
  let T := A × B × Option C
  have q : Primrec (fun z : T => z.2.2) := .comp .snd .snd
  have l : Primrec (fun z : T × C => (z.1.1,z.1.2.1,z.2)) :=
    (Primrec.fst.comp .fst).pair ((Primrec.fst.comp (.comp .snd .fst)).pair .snd)
  exact Primrec.option_bind (g := fun z : T => fun y : C => g (z.1,z.2.1,y)) q (h.comp l)

theorem supply_pr : Primrec (fun z : Memory × ℕ × Option Question =>
    supply (view z.1 z.2.1) z.2.1 z.2.2) :=
  bind_tail inspect_pr

end Machine
end LIS.Full
