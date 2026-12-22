module
public import LatticeInitialSegments.Representation
public import LatticeInitialSegments.GuessNormal
public import LatticeInitialSegments.TotalitySearch

/-! The jump for total Baire-space oracles, using the same numbering as
the forcing construction. We code affirmative answers by zero. -/
@[expose] public section
namespace LIS.Post
open Encodable FiniteUse
open scoped Classical Computability

abbrev Rec (X f : RealSeq) := Nat.RecursiveIn {oracle X} (oracle f)
def CE (X : RealSeq) (P : ℕ → Prop) :=
  ∃ f : ℕ →. ℕ, Nat.RecursiveIn {oracle X} f ∧ ∀ n, P n ↔ (f n).Dom

def hit (i : ℕ) (w : Word) :=
  if ((numbered i.unpair.1).eval (i.unpair.2,w)).isSome = true then 0 else 1

theorem hit_pr : Primrec₂ hit :=
  Primrec.ite (Primrec.eq.comp (.comp .option_isSome (numbered_pr.comp
    ((Code.size_pr.comp .fst).pair ((Code.bits_pr.comp .fst).pair .snd)))) (.const true))
    (.const 0) (.const 1)

theorem hit_iff (i : ℕ) (w : Word) :
    hit i w = 0 ↔ ∃ b, (numbered i.unpair.1).eval (i.unpair.2,w) = some b := by
  unfold hit
  cases (numbered i.unpair.1).eval (i.unpair.2,w) <;> simp

def Halt (X : RealSeq) (i : ℕ) := ∃ n, hit i (initial X n) = 0
noncomputable def jump (X : RealSeq) : RealSeq := fun i => if Halt X i then 0 else 1

@[simp] theorem jump_zero (X : RealSeq) (i : ℕ) : jump X i = 0 ↔ Halt X i := by
  simp [jump]

theorem stable (X : RealSeq) (i : ℕ) :
    ∃ n, ∀ m ≥ n, hit i (initial X m) = jump X i := by
  by_cases h : Halt X i
  · obtain ⟨n,a⟩ := h
    obtain ⟨b,e⟩ := (hit_iff _ _).mp a
    refine ⟨n,fun m l => ?_⟩
    rw [(jump_zero X i).mpr ⟨n,a⟩,hit_iff]
    exact ⟨b,(numbered _).persists (initial_prefix X l) e⟩
  · refine ⟨0,fun m _ => ?_⟩
    have ne : hit i (initial X m) ≠ 0 := fun e => h ⟨m,e⟩
    rw [jump,ite_eq_right h]
    unfold hit at *
    split <;> simp_all

variable {X : RealSeq} {P : ℕ → Prop}

theorem CE.index (h : CE X P) : ∃ e, ∀ i, P i ↔ Halt X (Nat.pair e i) := by
  obtain ⟨f,hf,d⟩ := h
  obtain ⟨M,hm,u⟩ := Simulates.of_recursive hf
  obtain ⟨e,he⟩ := machine_index hm
  refine ⟨e,fun i => ?_⟩
  simp only [d,Part.dom_iff_mem,Halt,hit_iff,Nat.unpair_pair]
  constructor
  · rintro ⟨a,t⟩
    obtain ⟨k,g⟩ := (u i).complete t
    exact FiniteUse.halts (X := X) he (g k le_rfl)
  · rintro ⟨k,b,t⟩
    obtain ⟨_,g⟩ := sound (X := X) he t
    exact ⟨b,(u i).sound g⟩

theorem exists_ce {f : RealSeq} (h : Rec X f) (d : ∀ i, P i ↔ ∃ n, f (Nat.pair i n) = 0) :
    CE X P := by
  refine ⟨_,h.rfind,fun i => ?_⟩
  rw [d]
  refine Iff.trans ?_ Nat.rfind_dom.symm
  simp [oracle]

theorem recPrefix {f t : ℕ → ℕ} (hf : Computable f) (ht : Computable t)
    {g : ℕ → Word → ℕ} (hg : Computable₂ g) (X : RealSeq) :
    Rec X (fun i => g (f i) (initial X (t i))) := by
  have c : Computable (fun n : ℕ => g n.unpair.1 (unpack n.unpair.2)) :=
    hg.comp Code.size_pr.to_comp (unpack_pr.to_comp.comp Code.bits_pr.to_comp)
  refine (Oracle.comp (Oracle.liftComp c) (Oracle.pair (Oracle.liftComp hf)
    (Oracle.comp (Oracle.prefix_recursive X) (Oracle.liftComp ht)))).of_eq ?_
  intro i
  simp [oracle]

theorem halt_ce (X : RealSeq) : CE X (Halt X) := by
  apply exists_ce (recPrefix Code.size_pr.to_comp Code.bits_pr.to_comp hit_pr.to_comp X)
  intro i
  simp [Code.size,Code.bits,Halt]

theorem CE.query (h : CE X P) :
    ∃ f, Rec (jump X) f ∧ ∀ i, P i ↔ f i = 0 := by
  obtain ⟨e,d⟩ := h.index
  have o : Rec (jump X) (jump X) := .oracle _ (by simp)
  exact ⟨_,Oracle.comp o (Oracle.liftComp (Primrec₂.natPair.comp (.const e) .id).to_comp),
    fun i => (d i).trans (jump_zero _ _).symm⟩

end LIS.Post
