module
public import LatticeInitialSegments.PairCorrect

/-! Sequencing exact-length successful conversations. A wait or a pending
question is relayed unchanged. Only a completed computation passes control
and the unconsumed part of the reply list to the next one. -/
@[expose] public section
namespace LIS.Full.Dialogue
variable {L A B : Type}

def relay (c : Command L A) (g : A → Command L B) : Command L B :=
  match c with
  | none => none
  | some (none,q) => some (none,q)
  | some (some a,_) => g a

def chain (n : ℕ) (f : Play L A) (g : A → Play L B) : Play L B :=
  fun hist => relay (f (hist.take n)) (fun a => g a (hist.drop n))

variable [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
  {d : ℕ} {P : Code.Presentation L d} {o : Word} {k : L}
  {R : Evidence → A → Prop} {S : Evidence → B → Prop}
  {C : Evidence → Prop} {n m : ℕ} {f : Play L A} {g : A → Play L B}

theorem Drives.chain (h : Drives P o k R f n C)
    (next : ∀ a, Drives P o k S (g a) m (fun E => C E ∧ R E a)) :
    Drives P o k S (Dialogue.chain n f g) (m+n) C := by
  induction h with
  | @done play _ a out ok =>
    have same : Dialogue.chain 0 play g = g a := by
      funext hist
      simp [Dialogue.chain,out,Dialogue.done,relay]
    rw [same]
    exact (next a).weaken fun E e => ⟨e,ok E e⟩
  | impossible no => exact .impossible no
  | wait out no => exact .wait (by simp [Dialogue.chain,out,relay]) no
  | split s l out p hs lt room _ ih =>
    apply Drives.split s l (by simp [Dialogue.chain,out,Dialogue.split,relay]) p hs lt room
    intro u v z a b x y hu hv eq ne
    exact ih u v z a b x y hu hv eq ne fun w =>
      (next w).weaken fun _ e => ⟨e.1.1,e.2⟩
  | converge s h z out p hs le room _ ih =>
    apply Drives.converge s h z (by simp [Dialogue.chain,out,Dialogue.converge,relay]) p hs le room
    intro u a x hu
    exact ih u a x hu fun w => (next w).weaken fun _ e => ⟨e.1.1,e.2⟩

/-- A result can be postprocessed without using any additional replies. -/
theorem Drives.map {g : A → B} (h : Drives P o k R f n C)
    (ok : ∀ E a, C E → R E a → S E (g a)) :
    Drives P o k S (fun t => relay (f t) (fun a => Dialogue.done (g a))) n C := by
  induction h with
  | done a out ha => exact .done (g a) (by rw [out]; rfl) fun E e => ok E a e (ha E e)
  | impossible no => exact .impossible no
  | wait out no => exact .wait (by rw [out]; rfl) no
  | split s l out p hs lt room _ ih =>
    apply Drives.split s l (by rw [out]; rfl) p hs lt room
    intro u v z a b x y hu hv eq ne
    exact ih u v z a b x y hu hv eq ne fun E w e => ok E w e.1
  | converge s h z out p hs le room _ ih =>
    apply Drives.converge s h z (by rw [out]; rfl) p hs le room
    intro u a x hu
    exact ih u a x hu fun E w e => ok E w e.1

section Computation
variable {X U V W : Type} [Primcodable X] [Primcodable U] [Primcodable V]
  [Primcodable W]

theorem relay_pr {c : X → Command U V} {g : X → V → Command U W}
    (hc : Primrec c) (hg : Primrec₂ g) :
    Primrec (fun x => relay (c x) (g x)) := by
  let K := Option V × Word × Option U × ℕ × ℕ
  let k := fun x (t : K) => Option.casesOn (motive := fun _ => Command U W)
    t.1 (some (none,t.2)) (g x)
  have step : Primrec₂ k :=
    Primrec.option_casesOn (g := fun z : X × K => g z.1) (.comp .fst .snd)
      (Primrec.option_some.comp ((Primrec.const none).pair (.comp .snd .snd)))
      (hg.comp (.comp .fst .fst) .snd)
  refine (Primrec.option_casesOn hc (Primrec.const none) step).of_eq ?_
  intro x
  cases c x with
  | none => rfl
  | some t => rcases t with ⟨_|a,r⟩ <;> rfl

/-- Evaluate a finite list of jobs using a total computable transition. -/
theorem fold_comp [Inhabited V] {l : X → List V} {a : X → U} {b : X → U × V → U}
    (cl : Computable l) (ca : Computable a) (cb : Computable₂ b) :
    Computable (fun x => (l x).foldl (fun y z => b x (y,z)) (a x)) := by
  let step := fun x (p : ℕ × U) => b x (p.2,(l x).getD p.1 default)
  have c : Computable₂ step := cb.comp .fst ((Computable.snd.comp .snd).pair
    ((Primrec.list_getD default).to_comp.comp (cl.comp .fst) (.comp .fst .snd)))
  refine (Computable.nat_rec (Computable.list_length.comp cl) ca c).of_eq ?_
  intro x
  suffices ∀ n ≤ (l x).length,
      Nat.rec (motive := fun _ => U) (a x) (fun i y => step x (i,y)) n =
        ((l x).take n).foldl (fun y z => b x (y,z)) (a x) by
    simpa only [List.take_length] using this _ le_rfl
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : n < (l x).length := hn
    rw [List.take_succ_eq_append_getElem e,List.foldl_append]
    simp only [ih e.le]
    simp [step,List.getD,e]

end Computation
end LIS.Full.Dialogue
