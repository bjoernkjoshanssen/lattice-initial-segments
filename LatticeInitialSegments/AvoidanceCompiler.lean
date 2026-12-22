module
public import LatticeInitialSegments.AvoidanceSearch

/-! Compile a stem restriction on a varying schedule, width function and
tree. All three output programs are ordinary, unrelativized indices. -/
@[expose] public section
namespace LIS.Guess.AvoidanceSearch
open Encodable

theorem specialize {A B : Type} [Primcodable A] [Primcodable B]
    (op : Word → A → A) (h : Computable₂ op) :
    ∃ c : Program × Word → Program, Primrec c ∧
      ∀ p x (f : A → B), Index p f → Index (c (p,x)) (fun y => f (op x y)) := by
  let I := {z : (Program × Word) × (A → B) // Index z.1.1 z.2}
  let ix := fun i : I => i.val.1
  have u : Uniform ix (fun i => i.val.2) := .fromIndex .fst (fun i => i.property)
  have v : Uniform ix (fun i y => op i.val.1.2 y) :=
    ⟨_,(h.comp (Computable.snd.comp .fst) .snd).partrec,fun _ _ => rfl⟩
  obtain ⟨c,hc,e⟩ := (u.comp v).compile
  exact ⟨c,hc,fun p x f hf => e ⟨((p,x),f),hf⟩⟩

theorem descriptions (E : Condition) (e : ℕ) : ∃ i : Task, i.E = E ∧ i.ix.2.2.1 = e := by
  obtain ⟨w,hw⟩ := index_exists E.src.width_comp
  obtain ⟨n,hn⟩ := index_exists E.tree.computable
  obtain ⟨s,hs⟩ := index_exists E.c.comp
  exact ⟨⟨E,(w,n,e,s),hw,hs,hn⟩,rfl,rfl⟩

abbrev Output := Word × Program × Program × Program

def Realizes (i : Task) (o : Output) :=
  ∃ hx : i.E.src.Legal o.1,
    let F := i.E.restrict o.1 hx 0
    F.Avoids i.Ψ halts ∧ Index o.2.1 F.src.width ∧ Index o.2.2.1 F.tree.node ∧
      Index o.2.2.2 F.c.stage

theorem uniformN :
    ∃ g : ℕ →. ℕ, RecursiveIn {oracle tot} g ∧
      ∀ i : Task, ∃ o, encode o ∈ g (encode i.ix) ∧ Realizes i o := by
  obtain ⟨shift,hs,es⟩ := specialize (B := ℕ) (fun w n => w.length + n)
    (Primrec.nat_add.to_comp.comp (Computable.list_length.comp .fst) .snd)
  obtain ⟨prepend,hp,ep⟩ := specialize (B := Word) (fun w x => w ++ x)
    Primrec.list_append.to_comp
  let out := fun z : Description × Candidate =>
    (z.2.1,shift (z.1.1,z.2.1),prepend (z.1.2.1,z.2.1),shift (z.1.2.2.2,z.2.1))
  have ho : Primrec out := by
    have x : Primrec (fun z : Description × Candidate => z.2.1) := .comp .fst .snd
    exact x.pair ((hs.comp ((Primrec.fst.comp .fst).pair x)).pair
      ((hp.comp ((Primrec.fst.comp (.comp .snd .fst)).pair x)).pair
        (hs.comp ((Primrec.snd.comp (.comp .snd (.comp .snd .fst))).pair x))))
  obtain ⟨s,h,ok⟩ := search
  obtain ⟨g,hg,spec⟩ := postprocess h ho
  refine ⟨g,hg,fun i => ?_⟩
  obtain ⟨n,hn,hx,a⟩ := ok i
  exact ⟨_,spec i.ix n hn,hx,a,es _ _ _ i.width,ep _ _ _ i.nodes,es _ _ _ i.schedule⟩

end LIS.Guess.AvoidanceSearch
