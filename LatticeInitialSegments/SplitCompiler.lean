module
public import LatticeInitialSegments.SplitTests

/-! A single totality-oracle procedure for (S) and (E). Its output
contains ordinary width, node and schedule programs for the next step. -/
@[expose] public section
namespace LIS.Guess
open Encodable

abbrev Programs := Program × Program × Program

def Presents (p : Programs) (E : Condition) :=
  Index p.1 E.src.width ∧ Index p.2.1 E.tree.node ∧ Index p.2.2 E.c.stage

theorem presents_exists (E : Condition) : ∃ p, Presents p E := by
  obtain ⟨w,hw⟩ := index_exists E.src.width_comp
  obtain ⟨n,hn⟩ := index_exists E.tree.computable
  obtain ⟨s,hs⟩ := index_exists E.c.comp
  exact ⟨(w,n,s),hw,hn,hs⟩

theorem restrict_programs :
    ∃ f : Programs × Word → Programs, Primrec f ∧
      ∀ p E, Presents p E → ∀ x (h : E.src.Legal x),
        Presents (f (p,x)) (E.restrict x h 0) := by
  obtain ⟨shift,hs,es⟩ := AvoidanceSearch.specialize (B := ℕ) (fun w n => w.length + n)
    (Primrec.nat_add.to_comp.comp (Computable.list_length.comp .fst) .snd)
  obtain ⟨prepend,hp,ep⟩ := AvoidanceSearch.specialize (B := Word) (fun w x => w ++ x)
    Primrec.list_append.to_comp
  let f := fun z : Programs × Word =>
    (shift (z.1.1,z.2),prepend (z.1.2.1,z.2),shift (z.1.2.2,z.2))
  have hf : Primrec f := (hs.comp ((Primrec.fst.comp .fst).pair .snd)).pair
    ((hp.comp ((Primrec.fst.comp (.comp .snd .fst)).pair .snd)).pair
      (hs.comp ((Primrec.snd.comp (.comp .snd .fst)).pair .snd)))
  exact ⟨f,hf,fun _ _ h _ _ => ⟨es _ _ _ h.1,ep _ _ _ h.2.1,es _ _ _ h.2.2⟩⟩

namespace Split

def Result (i : Task) (p : Programs) :=
  ∃ F : Condition, Presents p F ∧ F.o = i.E.o ∧ i.E.Refines F ∧
    i.E.root.length < F.root.length ∧ F.Captures i.Ψ

theorem compile :
    ∃ f : Input × Program × Answer → Programs, Primrec f ∧
      ∀ i : Job, Ready i → Result i.1 (f (desc i)) := by
  obtain ⟨width,hw,w⟩ := widthU.compile
  obtain ⟨nodes,hn,n⟩ := compositeU.compile
  obtain ⟨sch,hs,s⟩ := stageU.compile
  obtain ⟨r,hr,spec⟩ := restrict_programs
  refine ⟨_,hr.comp ((hw.pair (hn.pair hs)).pair (.const [0])),fun i h => ?_⟩
  obtain ⟨F,e,g,c,a,b,d⟩ := ready_sound i h
  have p : Presents (width (desc i),nodes (desc i),sch (desc i)) F := by
    unfold Presents
    rw [a,b,d]
    exact ⟨w i,n i,s i⟩
  have l : F.src.Legal [0] := F.src.legal_of_mem (F.src.zero_mem 1)
  have t := F.restrict_refines _ l 0
  refine ⟨_,spec _ _ p _ l,e,g.trans t,lt_of_le_of_lt g.roots.length_le ?_,c.mono t⟩
  rw [Condition.restrict_root]
  exact F.tree.root_lt l (by simp)

def Procedure (s : ℕ →. ℕ) :=
  ∀ i : Task, ∃ p, encode p ∈ s (encode (input i)) ∧ Result i p

theorem uniformSE : ∃ s : ℕ →. ℕ, RecursiveIn {oracle tot} s ∧ Procedure s := by
  obtain ⟨g,hg,ok⟩ := search
  obtain ⟨f,hf,t⟩ := compile
  obtain ⟨s,hs,d⟩ := postprocess hg hf
  refine ⟨s,hs,fun i => ?_⟩
  obtain ⟨n,hn,u,a,eq,h⟩ := ok i
  have m := d (input i) n hn
  rw [eq] at m
  exact ⟨_,m,t (i,u,a) h⟩

end Split
end LIS.Guess
