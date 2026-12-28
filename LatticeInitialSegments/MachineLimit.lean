module
public import LatticeInitialSegments.MachineRun

/-! Physical commitments. On a clean step append the proposed suffix.
Revision returns to the stem saved at the corrected question. Thus the
stem of each retained event is an initial segment of the current output. -/
@[expose] public section
namespace LIS.Full.Machine
open scoped Computability
set_option synthInstance.maxSize 2048

def Linked (l : List Event) := l.Pairwise fun a b => stem a <+: stem b

theorem Linked.kept {l : List Event} (g : Linked l) {e : Event} (mem : e ∈ l) :
    stem e <+: stem (top l) := by
  induction l using List.reverseRecOn with
  | nil => contradiction
  | append_singleton p a _ =>
    rw [top_snoc]
    rcases List.mem_append.mp mem with h|h
    · exact (List.pairwise_append.mp g).2.2 e h a List.mem_cons_self
    · rw [List.mem_singleton.mp h]

theorem Linked.snoc {l : List Event} (g : Linked l) {e : Event}
    (pre : stem (top l) <+: stem e) : Linked (l ++ [e]) := by
  refine List.pairwise_append.mpr ⟨g,by simp,?_⟩
  intro a ha b hb
  rw [List.mem_singleton.mp hb]
  exact (g.kept ha).trans pre

theorem Linked.tick {x : Config} (g : Linked x.2) (t : ℕ) (i : Instruction) :
    Linked (Machine.tick t x i).2 := by
  let v := view x.1.1 t
  let e := issue v t (entry x i)
  change Linked (scan v t e x.2)
  rcases scan_cases v t e x.2 with ⟨_,eq⟩ | ⟨p,a,post,old,_,_,eq⟩
  · rw [eq]
    exact g.snoc (List.prefix_append _ _)
  · rw [eq]
    rw [old] at g
    obtain ⟨before,_,cross⟩ := List.pairwise_append.mp g
    refine List.pairwise_append.mpr ⟨before,by simp,?_⟩
    intro b hb w hw
    rw [List.mem_singleton.mp hw]
    exact cross b hb a List.mem_cons_self

variable {next : Policy}

theorem linked (next : Policy) (t : ℕ) : Linked (history next t) := by
  induction t with
  | zero => exact List.Pairwise.nil
  | succ t ih => exact Linked.tick (x := run next t) ih t (next t (run next t))

def out (next : Policy) (t : ℕ) := stem (top (history next t))

theorem out_comp (c : Computable₂ next) : Computable (out next) :=
  (stem_pr.comp top_pr).to_comp.comp (Computable.snd.comp (run_comp c))

def Kept (c : Computable₂ next) (e : Event) :=
  ∃ l, (watch (publication c)).Permanent (history next) l ∧ e ∈ l

def Progress (c : Computable₂ next) := ∀ n, ∃ e, Kept c e ∧ n < (stem e).length

def Follows (c : Computable₂ next) (G : RealSeq) :=
  ∀ e, Kept c e → initial G (stem e).length = stem e

variable {c : Computable₂ next}

theorem Kept.eventually {e : Event} (h : Kept c e) :
    ∃ t, ∀ s ≥ t, stem e <+: out next s := by
  obtain ⟨l,⟨good,t,pre⟩,mem⟩ := h
  exact ⟨t,fun s le => (linked next s).kept (((monitored c).retained good pre s le).mem mem)⟩

theorem Progress.bound (g : Progress c) (i : ℕ) :
    ∃ n, ∀ p : List Event, p.length = n →
      (watch (publication c)).Permanent (history next) p →
        ∃ e ∈ p, i < (stem e).length := by
  obtain ⟨e,⟨l,⟨good,t,pre⟩,mem⟩,big⟩ := g i
  refine ⟨l.length,?_⟩
  rintro p len ⟨safe,s,h⟩
  have a := (monitored c).retained good pre (max t s) (le_max_left _ _)
  have b := (monitored c).retained safe h (max t s) (le_max_right _ _)
  have eq : p = l := by
    rcases List.prefix_or_prefix_of_prefix b a with f|f
    · exact f.eq_of_length len
    · exact (f.eq_of_length len.symm).symm
  exact ⟨e,eq.symm ▸ mem,big⟩

/-- Only unbounded growth on the permanent history remains as a
hypothesis on the policy. Real-stage outputs can shorten on revision. -/
theorem Progress.limit (g : Progress c) :
    ∃ G : RealSeq, Follows c G ∧ (∀ j, ∃ t, ∀ s ≥ t, (out next s).getD j 0 = G j) ∧
      oracle G ≤ᵀ oracle (Post.jump (fun _ => 0)) := by
  obtain ⟨G,h,le⟩ := (monitored c).limit stem (out_comp c)
    (fun t e he => (linked next t).kept he) g.bound
  refine ⟨G,?_,h,le⟩
  intro e kept
  obtain ⟨t,pre⟩ := kept.eventually
  apply List.ext_getElem (by simp)
  intro j _ b
  obtain ⟨u,eq⟩ := h j
  have w := (prefix_get (pre (max t u) (le_max_left _ _)) b).trans
    (eq (max t u) (le_max_right _ _))
  simp only [initial,List.getElem_map,List.getElem_range,← w,List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem b,Option.getD_some]

end LIS.Full.Machine
