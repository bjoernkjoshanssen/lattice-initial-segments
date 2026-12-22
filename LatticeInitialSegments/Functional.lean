module
public import LatticeInitialSegments.Uniform

/-! Finite-oracle convention of Section 3.2. A decoder waits until the
query coordinate and its entire use are available. -/
@[expose] public section
namespace LIS

def answer (n : ℕ) (w : Word) (use value : ℕ) : Option ℕ :=
  if n < w.length ∧ use ≤ w.length then some value else none

def Decoder.eval (D : Decoder) (z : ℕ × Word) :=
  answer z.1 z.2 (D.use z.1) (D.read z.1 (z.2.take (D.use z.1)))

theorem Decoder.eval_bound (D : Decoder) {n a : ℕ} {w : Word}
    (h : D.eval (n,w) = some a) : n < w.length ∧ D.use n ≤ w.length := by
  by_contra e
  simp [eval,answer,e] at h

theorem Decoder.persistent (D : Decoder) {n a : ℕ} {w v : Word} (e : w <+: v)
    (h : D.eval (n,w) = some a) : D.eval (n,v) = some a := by
  obtain ⟨b,c⟩ := D.eval_bound h
  have same : v.take (D.use n) = w.take (D.use n) := by
    conv => rhs; rw [List.prefix_iff_eq_take.mp e]
    rw [List.take_take,min_eq_left c]
  simpa [eval,answer,same,lt_of_lt_of_le b e.length_le,c.trans e.length_le] using
    (show D.read n (w.take (D.use n)) = a by simpa [eval,answer,b,c] using h)

theorem Decoder.realizes {D : Decoder} {X Y : RealSeq} (h : D.computes X Y) (n a : ℕ) :
    (∃ m, D.eval (n,initial X m) = some a) ↔ Y n = a := by
  have spec (m : ℕ) (b : n < m) (c : D.use n ≤ m) :
      D.eval (n,initial X m) = some (Y n) := by
    have e : (initial X m).take (D.use n) = initial X (D.use n) := by
      apply List.ext_getElem (by simp [min_eq_left c])
      intro j hj hk
      simp [initial]
    simp [eval,answer,b,c,e,h n]
  constructor
  · rintro ⟨m,hm⟩
    have e := D.eval_bound hm
    simp only [initial_length] at e
    exact Option.some.inj ((spec m e.1 e.2).symm.trans hm)
  · rintro rfl
    exact ⟨n + D.use n + 1,spec _ (by omega) (by omega)⟩

namespace Uniform
variable {I : Type*} {P : Type} [Primcodable P] {ix : I → P}

theorem functional {D : I → Decoder}
    (hu : Uniform ix (fun i => (D i).use))
    (hr : Uniform ix (fun i (z : ℕ × Word) => (D i).read z.1 z.2)) :
    Uniform ix (fun i => (D i).eval) := by
  have n : Uniform ix (fun _ => @Prod.fst ℕ Word) := fixed Computable.fst
  have w : Uniform ix (fun _ => @Prod.snd ℕ Word) := fixed Computable.snd
  have take : Computable (fun z : ℕ × Word => z.2.take z.1) := Primrec.list_take.to_comp
  have ans : Primrec (fun z : (ℕ × Word) × ℕ × ℕ =>
      answer z.1.1 z.1.2 z.2.1 z.2.2) :=
    Primrec.ite ((Primrec.nat_lt.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))).and
      (Primrec.nat_le.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))))
      (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd)) (.const none)
  have u := hu.comp n
  have r := hr.comp (n.pair ((fixed take).comp (u.pair w)))
  exact (fixed ans.to_comp).comp ((fixed Computable.id).pair (u.pair r))

end Uniform
end LIS
