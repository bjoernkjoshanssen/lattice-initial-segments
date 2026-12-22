module
public import LatticeInitialSegments.Guessable

/-! From the two relative Σ₂ normal forms in the proof of Proposition
2.34 to an X-recursive predicate on guesses. Names may repeat. -/
@[expose] public section
namespace LIS.Guess
open Encodable

/-- The oracle program answers yes exactly on codes of positive instances.
Values at invalid input codes do not affect the specification. -/
def Relative {A : Type} [Primcodable A] (X : RealSeq) (p : A → Prop) :=
  ∃ f, Nat.RecursiveIn {oracle X} (oracle f) ∧ ∀ a, f (encode a) = 1 ↔ p a

namespace Relative
variable {A B : Type} [Primcodable A] [Primcodable B] {X : RealSeq}

private theorem pair {f g : ℕ → ℕ} (h : Nat.RecursiveIn {oracle X} (oracle f))
    (k : Nat.RecursiveIn {oracle X} (oracle g)) :
    Nat.RecursiveIn {oracle X} (oracle fun n => Nat.pair (f n) (g n)) :=
  (h.pair k).of_eq fun n => by
    simp only [oracle,Part.map_eq_map,Part.map_some]
    exact (pure_seq (f := Part) (Nat.pair (f n)) (Part.some (g n))).trans (Part.map_some _ _)

theorem pre [Inhabited B] {p : A → Prop} (h : Relative X p) {u : B → A} (hu : Primrec u) :
    Relative X (fun b => p (u b)) := by
  obtain ⟨f,hf,e⟩ := h
  let g := fun n => encode (u (unpack n))
  have hg : Nat.RecursiveIn {oracle X} (oracle g) :=
    RecursiveIn.iff_nat.mp (Primrec.encode.comp (hu.comp unpack_pr)).computableIn
  exact ⟨fun n => f (g n),(hf.comp hg).of_eq (fun n => Part.bind_some _ (oracle f)),
    fun b => by simp [g,e]⟩

theorem conj {p q : A → Prop} (h : Relative X p) (k : Relative X q) :
    Relative X (fun a => p a ∧ q a) := by
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,hg,d⟩ := k
  let t := fun n : ℕ => if n.unpair.1 = 1 ∧ n.unpair.2 = 1 then 1 else 0
  have ht : Primrec t := Primrec.ite ((Primrec.eq.comp Code.size_pr (.const 1)).and
    (Primrec.eq.comp Code.bits_pr (.const 1))) (.const 1) (.const 0)
  have a : Nat.RecursiveIn {oracle X} (oracle t) := RecursiveIn.iff_nat.mp ht.computableIn
  exact ⟨fun n => t (Nat.pair (f n) (g n)),
    (a.comp (pair hf hg)).of_eq (fun n => Part.bind_some _ (oracle t)),
    fun b => by simp [t,e,d]⟩

end Relative

/-- The order and the graph of the chosen join operation are given by
existential-universal formulas with X-recursive matrices. -/
structure SigmaTwo (X : RealSeq) (L : Type) [SemilatticeSup L] [BoundedOrder L] where
  val : ℕ → L
  onto : Function.Surjective val
  join : ℕ → ℕ → ℕ
  join_spec : ∀ a b, val (join a b) = val a ⊔ val b
  V : ℕ × ℕ × ℕ × ℕ → Prop
  U : ℕ × ℕ × ℕ × ℕ × ℕ → Prop
  order : ∀ a b, val a ≤ val b ↔ ∃ n, ∀ z, V (a,b,n,z)
  graph : ∀ a b c, join a b = c ↔ ∃ n, ∀ z, U (a,b,c,n,z)
  order_rel : Relative X V
  graph_rel : Relative X U

variable {X : RealSeq} {L : Type} [SemilatticeSup L] [BoundedOrder L]

def rename (b t i : ℕ) := [b,t].getD i (i-2)

theorem rename_pr (b t : ℕ) : Primrec (rename b t) := by
  have e : rename b t = fun i => if i = 0 then b else if i = 1 then t else i-2 := by
    funext i
    match i with
    | 0 | 1 | _+2 => simp [rename,List.getD]
  rw [e]
  exact Primrec.ite (Primrec.eq.comp .id (.const 0)) (.const b)
    (Primrec.ite (Primrec.eq.comp .id (.const 1)) (.const t) (Primrec.nat_sub.comp .id (.const 2)))

abbrev Query := ℕ × ℕ × ℕ × ℕ × ℕ
def effective (X : RealSeq) (N : Names L) :=
  Relative X (fun z : Query => N.test z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)

theorem normal (S : SigmaTwo X L) : ∃ N : Names L, effective X N := by
  obtain ⟨b,hb⟩ := S.onto ⊥
  obtain ⟨t,ht⟩ := S.onto ⊤
  let f := rename b t
  let test := fun a b c (n : ℕ) z =>
    S.U (f a,f b,n.unpair.1,n.unpair.2.unpair.1,z) ∧
    S.V (n.unpair.1,f c,n.unpair.2.unpair.2.unpair.1,z) ∧
    S.V (f c,n.unpair.1,n.unpair.2.unpair.2.unpair.2,z)
  have spec (a b c : ℕ) : S.val (f a) ⊔ S.val (f b) = S.val (f c) ↔ ∃ n, ∀ z, test a b c n z := by
    rw [← S.join_spec]
    constructor
    · intro e
      obtain ⟨u,g⟩ := (S.graph (f a) (f b) _).mp rfl
      obtain ⟨v,h⟩ := (S.order _ _).mp e.le
      obtain ⟨w,k⟩ := (S.order _ _).mp e.ge
      exact ⟨Nat.pair (S.join (f a) (f b)) (Nat.pair u (Nat.pair v w)),fun z =>
        by simp [test,g z,h z,k z]⟩
    · rintro ⟨n,h⟩
      rw [(S.graph _ _ _).mpr ⟨_,fun z => (h z).1⟩]
      exact le_antisymm ((S.order _ _).mpr ⟨_,fun z => (h z).2.1⟩)
        ((S.order _ _).mpr ⟨_,fun z => (h z).2.2⟩)
  have onto : Function.Surjective (fun a => S.val (f a)) := by
    intro x
    obtain ⟨i,rfl⟩ := S.onto x
    exact ⟨i+2,by simp [f,rename,List.getD]⟩
  refine ⟨⟨_,onto,hb,ht,test,spec⟩,?_⟩
  have a : Primrec (fun z : Query => f z.1) := (rename_pr _ _).comp .fst
  have g : Primrec (fun z : Query => f z.2.1) := (rename_pr _ _).comp (.comp .fst .snd)
  have c : Primrec (fun z : Query => f z.2.2.1) := (rename_pr _ _).comp (.comp .fst (.comp .snd .snd))
  have n : Primrec (fun z : Query => z.2.2.2.1.unpair) :=
    Primrec.unpair.comp (.comp .fst (.comp .snd (.comp .snd .snd)))
  have d := Primrec.fst.comp n
  have r := Primrec.snd.comp n
  have v := Code.bits_pr.comp r
  have z : Primrec (fun z : Query => z.2.2.2.2) := .comp .snd (.comp .snd (.comp .snd .snd))
  exact (S.graph_rel.pre (a.pair (g.pair (d.pair ((Code.size_pr.comp r).pair z))))).conj
    ((S.order_rel.pre (d.pair (c.pair ((Code.size_pr.comp v).pair z)))).conj
      (S.order_rel.pre (c.pair (d.pair ((Code.bits_pr.comp v).pair z)))))

theorem test_relative {N : Names L} (h : effective X N) :
    Relative X (fun z : Node × ℕ => N.R z.1 z.2) := by
  have n : Primrec (fun z : Node × ℕ => z.1.length) := Primrec.list_length.comp .fst
  have r := Code.bits_pr.comp n
  have v := Code.bits_pr.comp r
  exact Relative.pre h ((Code.size_pr.comp n).pair ((Code.size_pr.comp r).pair
    ((Code.size_pr.comp v).pair ((Code.bits_pr.comp v).pair .snd))))

end LIS.Guess
