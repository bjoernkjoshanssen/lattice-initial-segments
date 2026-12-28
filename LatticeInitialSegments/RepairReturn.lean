module
public import LatticeInitialSegments.SwitchRepair

/-! The retirement and lookup loop terminates on a sound history as soon
as the retained partial route has an image of the current word. Its only
steps are ordinary instructions, so the physical commitment is unchanged. -/
@[expose] public section
namespace LIS.Full.Repair
open Machine Encodable
set_option synthInstance.maxSize 2048

variable {p : Policy} {hp : Computable₂ p} {j : ℕ} {d : Target}
  {w x : Word} {t : ℕ} {extra : List ℕ}

structure Moving (hp : Computable₂ p) (j : ℕ) (d : Target)
    (w : Word) (extra : List ℕ) (t : ℕ) : Prop where
  clean : (watch (publication hp)).Sound (history p t)
  stem : out p t = w
  pile : (run p t).1.2 = ([],extra ++ active d.2.2)
  ins : p t (run p t) = step j d t (run p t)

structure Done (hp : Computable₂ p) (j : ℕ) (d : Target) (w x : Word) (u : ℕ) : Prop where
  clean : (watch (publication hp)).Sound (history p u)
  stem : out p u = w
  pile : (run p u).1.2 = ([],active d.2.2)
  event : top (history p u) = (((none,([],active d.2.2)),tag j d,[encode x],w),none)

private theorem Moving.again (g : Moving hp j d w extra t) (handle : Continues p j)
    {op : ℕ} (eq : step j d t (run p t) = emit j d op [])
    {rest : List ℕ} (pile : (act (run p t).1 (op,[])).2 = ([],rest ++ active d.2.2)) :
    Moving hp j d w rest (t+1) := by
  obtain ⟨clean,reg,stem,last⟩ := ordinary hp g.clean (g.ins.trans eq)
  have topEq : top (run p (t+1)).2 = _ := last
  refine ⟨clean,by rw [stem,List.append_nil,g.stem],by rw [reg,pile],?_⟩
  exact handle _ _ _ (by rw [topEq]) (by rw [topEq]) (by rw [topEq])

theorem Moving.retire (g : Moving hp j d w extra t) (handle : Continues p j) :
    Moving hp j d w [] (t + extra.length) := by
  induction extra generalizing t with
  | nil => exact g
  | cons i l ih =>
    have pop : (active d.2.2).length < (run p t).1.2.2.length := by
      rw [g.pile]; simp; omega
    have eq : step j d t (run p t) = emit j d 2 [] := by simp [step,pop]
    have next : Moving hp j d w l (t+1) := g.again handle eq (by
      change (Machine.retire ((run p t).1.1,(run p t).1.2)).2 = _
      rw [g.pile]
      rfl)
    rw [List.length_cons,← Nat.add_assoc,show t + l.length + 1 = t + 1 + l.length by omega]
    exact ih next

private theorem Moving.lookup (g : Moving hp j d w [] t) :
    p t (run p t) = emit j d 0
      (answer (Switch.inverse d.2.1 (((publication hp).parent d.2.2).rows t) w)) := by
  have stop : ¬ (active d.2.2).length < (run p t).1.2.2.length := by rw [g.pile]; simp
  rw [g.ins,step,ite_eq_right stop,parent_rows]
  rw [show Machine.stem (top (run p t).2) = w from g.stem]

private theorem Moving.complete (g : Moving hp j d w [] t)
    (eq : Switch.inverse d.2.1 (((publication hp).parent d.2.2).rows t) w = some x) :
    Done hp j d w x (t+1) := by
  have ins := g.lookup
  rw [eq] at ins
  obtain ⟨clean,reg,stem,last⟩ := ordinary hp g.clean ins
  refine ⟨clean,by rw [stem,List.append_nil,g.stem],?_,?_⟩
  · rw [reg]
    exact g.pile
  · rw [last,g.pile,g.stem,List.append_nil]
    rfl

private theorem Moving.waitFor (g : Moving hp j d w [] t) (handle : Continues p j)
    {M : Type} [Lattice M] [BoundedOrder M] {D : Space M}
    {φ : Map M (Guess.Stage d.2.1)}
    (laws : ((publication hp).parent d.2.2).Laws (Switch.space d.2.1) D φ)
    (hx : (Switch.space d.2.1).Legal x) (seen : ((publication hp).parent d.2.2).Maps x w) :
    ∃ u > t, Done hp j d w x u := by
  obtain ⟨s,stable⟩ := Switch.inverse_later laws hx seen
  suffices ∀ n, s ≤ t+n → ∃ u > t, Done hp j d w x u from this s (Nat.le_add_left _ _)
  intro n
  induction n generalizing t with
  | zero =>
    intro le
    exact ⟨_,Nat.lt_succ_self _,g.complete (stable _ le)⟩
  | succ n ih =>
    intro le
    cases eq : Switch.inverse d.2.1 (((publication hp).parent d.2.2).rows t) w with
    | some y =>
      obtain ⟨hy,by',ev⟩ := (Switch.inverse_iff (laws t)).mp eq
      obtain ⟨u,tu,bx,b⟩ := seen.later t
      have pre := ((publication hp).parent d.2.2).inc tu
      have same := (laws u).injective_on hy hx (by'.trans_le pre.length_le) bx
        (((read_prefix pre y by').symm.trans ev).trans b.symm)
      subst y
      exact ⟨_,Nat.lt_succ_self _,g.complete eq⟩
    | none =>
      have ins := g.lookup
      rw [eq] at ins
      have next : Moving hp j d w [] (t+1) := g.again handle
        (op := 0) (g.ins.symm.trans ins) g.pile
      obtain ⟨u,gt,h⟩ := ih next (by omega)
      exact ⟨u,by omega,h⟩

theorem Moving.finish (g : Moving hp j d w extra t) (handle : Continues p j)
    {M : Type} [Lattice M] [BoundedOrder M] {D : Space M}
    {φ : Map M (Guess.Stage d.2.1)}
    (laws : ((publication hp).parent d.2.2).Laws (Switch.space d.2.1) D φ)
    (hx : (Switch.space d.2.1).Legal x) (seen : ((publication hp).parent d.2.2).Maps x w) :
    ∃ u > t + extra.length, Done hp j d w x u :=
  (g.retire handle).waitFor handle laws hx seen

end LIS.Full.Repair
