module
public import LatticeInitialSegments.Approximation

/-! Replace each oracle call by a partial lookup in the supplied word. -/
@[expose] public section
namespace LIS

abbrev Machine := ℕ × Word →. ℕ

def Simulates (X : RealSeq) (p : ℕ →. ℕ) :=
  ∃ M : Machine, Partrec M ∧ ∀ i, Approx (p i) (fun n => M (i,initial X n))

namespace Simulates
variable {X : RealSeq} {p q : ℕ →. ℕ}

theorem fixed {f : RealSeq} (h : Computable f) : Simulates X (oracle f) :=
  ⟨fun z => Part.some (f z.1),(h.comp Computable.fst).partrec,fun _ => Approx.const _⟩

theorem query (X : RealSeq) : Simulates X (oracle X) := by
  refine ⟨fun z => Part.ofOption z.2[z.1]?,
    Computable.ofOption (Primrec.list_getElem?.to_comp.comp .snd .fst),fun i => ?_⟩
  constructor
  · intro n a h
    have e : (initial X n)[i]? = some a := Part.mem_ofOption.mp h
    have l : i < (initial X n).length := List.getElem?_eq_some_iff.mp e |>.choose
    rw [List.getElem?_eq_getElem l] at e
    simpa [oracle,initial] using (Option.some.inj e).symm
  · intro a h
    have e : a = X i := by simpa [oracle] using h
    subst a
    exact ⟨i+1,fun n l => Part.mem_ofOption.mpr (show (initial X n)[i]? = some (X i) by
      rw [List.getElem?_eq_getElem (by rw [initial_length]; omega)]; simp [initial])⟩

theorem pair (h : Simulates X p) (g : Simulates X q) :
    Simulates X (fun i => Nat.pair <$> p i <*> q i) := by
  obtain ⟨M,hm,m⟩ := h
  obtain ⟨N,hn,n⟩ := g
  refine ⟨fun z => Nat.pair <$> M z <*> N z,?_,fun i => (m i).pair (n i)⟩
  have e (u v : Part ℕ) : (Nat.pair <$> u <*> v) = u.bind (fun a => Part.map (Nat.pair a) v) := by
    rw [seq_eq_bind_map,Part.bind_eq_bind,Part.map_eq_map]
    exact Part.ext fun _ => by simp [Part.mem_bind_iff,Part.mem_map_iff]
  simp only [e]
  exact hm.bind ((hn.comp Computable.fst).map
    (Primrec₂.natPair.to_comp.comp (.comp .snd .fst) .snd).to₂)

theorem comp (h : Simulates X p) (g : Simulates X q) :
    Simulates X (fun i => q i >>= p) := by
  obtain ⟨M,hm,m⟩ := h
  obtain ⟨N,hn,n⟩ := g
  exact ⟨fun z => (N z).bind fun a => M (a,z.2),
    hn.bind (hm.comp (Computable.snd.pair (.comp .snd .fst))),fun i => (n i).bind m⟩

theorem prec (h : Simulates X p) (g : Simulates X q) :
    Simulates X (fun z => z.unpair.2.rec (p z.unpair.1) fun y ih =>
      ih.bind fun a => q (Nat.pair z.unpair.1 (Nat.pair y a))) := by
  obtain ⟨M,hm,m⟩ := h
  obtain ⟨N,hn,n⟩ := g
  let step := fun (z : ℕ × Word) (v : ℕ × ℕ) => N (Nat.pair z.1.unpair.1 (Nat.pair v.1 v.2),z.2)
  have hs : Partrec₂ step := hn.comp ((Primrec₂.natPair.to_comp.comp
    (Code.size_pr.to_comp.comp (.comp .fst .fst))
    (Primrec₂.natPair.to_comp.comp (.comp .fst .snd) (.comp .snd .snd))).pair (.comp .snd .fst))
  refine ⟨_,Partrec.nat_rec (Code.bits_pr.to_comp.comp Computable.fst)
    (hm.comp ((Code.size_pr.to_comp.comp Computable.fst).pair .snd)) hs,?_⟩
  intro i
  simp only [Code.bits,Code.size,step]
  induction i.unpair.2 with
  | zero => exact m _
  | succ k ih => exact ih.bind fun _ => n _

theorem rfind (h : Simulates X p) :
    Simulates X (fun i => Nat.rfind fun j => (fun a => a = 0) <$> p (Nat.pair i j)) := by
  obtain ⟨M,hm,m⟩ := h
  let test := fun (z : ℕ × Word) (j : ℕ) =>
    Part.map (fun a => decide (a = 0)) (M (Nat.pair z.1 j,z.2))
  have ht : Partrec₂ test := (hm.comp ((Primrec₂.natPair.to_comp.comp
    (Computable.fst.comp .fst) .snd).pair (.comp .snd .fst))).map
      (Primrec.eq.decide.to_comp.comp Computable.snd (.const 0)).to₂
  exact ⟨_,Partrec.rfind ht,fun i => Approx.rfind fun j => (m (Nat.pair i j)).map _⟩

theorem of_recursive (h : Nat.RecursiveIn {oracle X} p) : Simulates X p := by
  induction h with
  | zero => exact fixed (.const 0)
  | succ => exact fixed Computable.succ
  | left => exact fixed Code.size_pr.to_comp
  | right => exact fixed Code.bits_pr.to_comp
  | oracle f hf => obtain rfl : f = oracle X := hf; exact query _
  | pair _ _ a b => exact a.pair b
  | comp _ _ a b => exact a.comp b
  | prec _ _ a b => exact a.prec b
  | rfind _ a => exact a.rfind

end Simulates
end LIS
