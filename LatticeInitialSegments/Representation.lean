module
public import LatticeInitialSegments.Numbering

/-! A single effective list covers all reductions between total oracles. -/
@[expose] public section
namespace LIS.FiniteUse
open Encodable Denumerable Nat.Partrec.Code
open scoped Computability

def Implements (e : ℕ) (M : Machine) :=
  ∀ z : ℕ × Word, (ofNat Program e).eval (encode z) = M z

theorem machine_index {M : Machine} (h : Partrec M) : ∃ e, Implements e M := by
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.bind_decode₂_iff.mp h)
  refine ⟨encode c,fun z => ?_⟩
  rw [ofNat_encode,hc]
  simp only [decode₂_encode,Part.coe_some,Part.bind_some]
  exact Part.map_id' encode_nat _

variable {e i a n : ℕ} {M : Machine} {X Y : RealSeq}

theorem sound (h : Implements e M) (ans : (numbered e).eval (i,initial X n) = some a) :
    ∃ k, a ∈ M (i,initial X k) := by
  obtain ⟨s,l,t⟩ := witness ans
  simp only [initial_length] at l
  have b : s.unpair.1 ≤ n := by
    have g := Nat.left_le_pair s.unpair.1 s.unpair.2
    rw [Nat.pair_unpair] at g
    omega
  have eq : (initial X n).take s.unpair.1 = initial X s.unpair.1 := by
    simpa only [initial_length] using (List.prefix_iff_eq_take.mp (initial_prefix X b)).symm
  simp only [trial,eq] at t
  split at t
  · refine ⟨s.unpair.1,?_⟩
    rw [← h]
    exact evaln_sound (k := s) t
  · contradiction

theorem halts (h : Implements e M) (ans : a ∈ M (i,initial X n)) :
    ∃ m b, (numbered e).eval (i,initial X m) = some b := by
  rw [← h] at ans
  obtain ⟨k,t⟩ := evaln_complete.mp ans
  let s := Nat.pair n (k+i+1)
  have l : k+i+1 ≤ s := Nat.right_le_pair _ _
  have b : n ≤ s+1 := Nat.le_succ_of_le (Nat.left_le_pair _ _)
  have eq : (initial X (s+1)).take n = initial X n := by
    simpa only [initial_length] using (List.prefix_iff_eq_take.mp (initial_prefix X b)).symm
  have g : trial (e,i,initial X (s+1)) s = some a := by
    simp only [trial,ite_eq_left (show i < s by omega),show s.unpair.1 = n by simp [s],eq]
    exact evaln_mono (c := ofNat Program e) (show k ≤ s by omega) t
  exact ⟨s+1,success g (show s < (initial X (s+1)).length by simp)⟩

theorem represents (le : oracle Y ≤ᵀ oracle X) :
    ∃ e, (numbered e).Computes X Y := by
  obtain ⟨M,hm,u⟩ := Simulates.of_recursive (RecursiveIn.iff_nat.mp le)
  obtain ⟨e,h⟩ := machine_index hm
  refine ⟨e,fun i => ?_⟩
  obtain ⟨k,t⟩ := (u i).complete (a := Y i) (by simp [oracle])
  obtain ⟨m,b,g⟩ := halts h (t k le_rfl)
  obtain ⟨_,f⟩ := sound h g
  have eq : b = Y i := by simpa [oracle] using (u i).sound f
  exact ⟨m,eq ▸ g⟩

/-- Reindexing respects every total computation, simultaneously for all oracles. -/
theorem covers (Ψ : Functional) : ∃ e, ∀ X Y, Ψ.Computes X Y → (numbered e).Computes X Y := by
  obtain ⟨e,h⟩ := machine_index (Computable.ofOption Ψ.comp)
  refine ⟨e,fun X Y hy i => ?_⟩
  obtain ⟨n,u⟩ := hy i
  obtain ⟨m,b,g⟩ := halts (i := i) (X := X) (n := n) (a := Y i) h (Part.mem_ofOption.mpr u)
  obtain ⟨k,t⟩ := sound h g
  have f : Ψ.eval (i,initial X k) = some b := Part.mem_ofOption.mp t
  have eq : b = Y i := by
    rcases le_total n k with l|l
    · exact Option.some.inj (f.symm.trans (Ψ.persists (initial_prefix _ l) u))
    · exact Option.some.inj ((Ψ.persists (initial_prefix _ l) f).symm.trans u)
  exact ⟨m,eq ▸ g⟩

end LIS.FiniteUse
