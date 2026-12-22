module
public import LatticeInitialSegments.Actions

/-! Run (D) only when the two words are names at the saved level and
their proposed inequality still fails at the current level. -/
@[expose] public section
namespace LIS.Guess
open Encodable

theorem level_compiler : ∃ f : Programs → Program, Primrec f ∧
    ∀ p E, Presents p E → Index (f p) E.src.level := by
  let I := {z : Programs × Condition // Presents z.1 z.2}
  let ix := fun i : I => i.val.1
  have w : Uniform ix (fun i => i.val.2.src.width) :=
    .fromIndex .fst (fun i => i.property.1)
  obtain ⟨f,hf,e⟩ := w.levels.compile
  exact ⟨f,hf,fun p E h => e ⟨(p,E),h⟩⟩

namespace Execute

abbrev Book := Node × Programs
abbrev Input := Book × ℕ × Book

structure Task where
  w : History
  E : Condition
  fit : Fits w E
  p : Programs
  present : Presents p E
  A : Condition
  a : Programs
  old : Presents a A
  saved : ∃ v j, Saved w v j A ∧ v.length = (request (w.length - 1)).1

def ix (i : Task) : Input := ((i.E.o,i.p),i.w.length - 1,i.A.o,i.a)

def doneD (s : ℕ →. ℕ) (i : Task) (p : Programs) :=
  ∃ F, Presents p F ∧ F.o = i.E.o ∧ i.E.Refines F ∧ diagonalReq s i.w i.E F

def gate (z : Input) := active (z.2.2.1,z.1.1,z.2.1)

theorem gate_pr : PrimrecPred gate :=
  active_pr.comp ((Primrec.fst.comp (.comp .snd .snd)).pair
    ((Primrec.fst.comp .fst).pair (.comp .fst .snd)))

def prepare (lev : Programs → Program) (z : Input) : Condition.InputD :=
  (((lev z.2.2.2,z.2.2.2.2.1),lev z.1.2,z.1.2.2.1),z.2.2.1,(request z.2.1).2)

theorem prepare_pr {lev : Programs → Program} (h : Primrec lev) : Primrec (prepare lev) := by
  have p : Primrec (fun z : Input => z.1.2) := .comp .snd .fst
  have a : Primrec (fun z : Input => z.2.2.2) := .comp .snd (.comp .snd .snd)
  exact (((h.comp a).pair (.comp .fst (.comp .snd a))).pair
    ((h.comp p).pair (.comp .fst (.comp .snd p)))).pair
    ((Primrec.fst.comp (.comp .snd .snd)).pair
      (.comp .snd (request_pr.comp (.comp .fst .snd))))

theorem diagonal {s : ℕ →. ℕ} (hs : RecursiveIn {oracle halts} s)
    (ok : Diagonal.Procedure s) : Action halts ix (doneD s) := by
  obtain ⟨lev,hl,l⟩ := level_compiler
  obtain ⟨f,hf,u⟩ := Condition.uniformD
  obtain ⟨r,hr,t⟩ := restrict_programs
  obtain ⟨b,hb⟩ := gate_pr
  let _ : DecidablePred gate := b
  apply Action.branch hb.to_comp
  · let I := {i : Task // decide (gate (ix i)) = true}
    let entry := fun i : I => ix i.val
    let R := fun (i : I) (n : ℕ) => doneD s i.val (r (i.val.p,Diagonal.stem n))
    have get : Action halts entry R := by
      let arg := fun z => encode (f (prepare lev (unpack z)))
      have ha : Computable arg := (Primrec.encode.comp
        (hf.comp ((prepare_pr hl).comp unpack_pr))).to_comp
      refine ⟨_,RecursiveIn.iff_nat.mpr ((RecursiveIn.iff_nat.mp hs).comp
        (Oracle.liftComp ha)),?_⟩
      rintro ⟨i,on⟩
      obtain ⟨v,j,saved,len⟩ := i.saved
      let q := request (i.w.length - 1)
      have g : gate (ix i) := of_decide_eq_true on
      obtain ⟨hx,hy,d⟩ := g
      let job : Factor.Task := ⟨i.A,i.E,(i.fit.previous _ _ _ saved).2.1,
        ((lev i.a,i.a.2.1),lev i.p,i.p.2.1),l _ _ i.old,i.old.2.1,l _ _ i.present,i.present.2.1⟩
      obtain ⟨n,hn,hx',a⟩ := u s ok job q.2.1 q.2.2.1 q.2.2.2 hx hy d
      refine ⟨n,?_,i.E.restrict _ hx' 0,t _ _ i.present _ hx',rfl,i.E.restrict_refines _ hx' 0,?_⟩
      · change n ∈ (Part.some (arg (encode (ix i)))).bind s
        rw [Part.bind_some _ s]
        simp only [arg,unpack_encode]
        exact hn
      · intro v' j' A' p' l' _ _ _
        have eq : A' = i.A := saved_unique p' saved (l'.trans len.symm)
        subst A'
        exact a
    apply get.seq
    exact Action.pure (f := fun z : Input × ℕ => r (z.1.1.2,Diagonal.stem z.2))
      (hr.comp ((Primrec.snd.comp (.comp .fst .fst)).pair
        (Diagonal.word_pr.comp (Code.size_pr.comp .snd)))).to_comp (fun i => i.property)
  · apply Action.pure (f := fun z : Input => z.1.2) (.comp .snd .fst)
    rintro ⟨i,off⟩
    refine ⟨i.E,i.present,rfl,Condition.refl _,?_⟩
    intro v j A h l hx hy d
    obtain ⟨v',j',p',l'⟩ := i.saved
    have e : A = i.A := saved_unique h p' (l.trans l'.symm)
    subst A
    have g : gate (ix i) := ⟨hx,hy,d⟩
    exact (of_decide_eq_false off g).elim

end Execute
end LIS.Guess
