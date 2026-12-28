module
public import LatticeInitialSegments.ExtensionCall

/-! A regression test for the feedback loop. The parent has no root when
the child asks its question. The provisional exit lets the parent publish
that root. After revision the child returns, and both publications remain. -/
@[expose] public section
namespace LIS.Full.Machine.Feedback
open Encodable
set_option synthInstance.maxSize 2048

def plain (n : ℕ) (b : List Rows := []) : Instruction := ((n,b),none,0,[],[])
def root (w : Word) : List Rows := [[([],w)]]
def test (q : Question) : Instruction := ((0,[]),some q,0,[],[])

/-- Install twice, enter the child and ask. The next call is to the
parent. Repeated returns stutter when there is no active writer. -/
def plan (q : Question) (b : List Rows) : Policy := fun t _ =>
  if t < 2 then plain 1 else if t = 3 then test q else
  if t < 5 then plain 3 else if t = 5 then plain 4 b else plain 4 (root [])

theorem effective (q : Question) (b : List Rows) : Computable₂ (plan q b) := by
  have pr : Primrec (fun t => plan q b t start) :=
    Primrec.ite (Primrec.nat_lt.comp .id (.const 2)) (.const _)
      (Primrec.ite (Primrec.eq.comp .id (.const 3)) (.const _)
        (Primrec.ite (Primrec.nat_lt.comp .id (.const 5)) (.const _)
          (Primrec.ite (Primrec.eq.comp .id (.const 5)) (.const _) (.const _))))
  exact pr.to_comp.comp Computable.fst

variable {q : Question} {b : List Rows}

private def Quiet (l : List Event) := ∀ e ∈ l, e.1.1.1 = none

private theorem before (q : Question) (b : List Rows) :
    (run (plan q b) 3).1 = ([[],[]],[(1,[])],[0]) ∧ Quiet (history (plan q b) 3) := by
  refine ⟨rfl,?_⟩
  intro e he
  change e ∈ ([(((none,([],[])),0,[],[]),none),
    (((none,([],[0])),0,[],[]),none),(((none,([],[1,0])),0,[],[]),none)] : List Event) at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl <;> rfl

private theorem advance {p : Policy} (t : ℕ) (i : Instruction)
    (ins : p t (run p t) = i)
    (clear : ∀ e ∈ history p t, bad (view (run p t).1.1 t) t e = false) :
    let a := issue (view (run p t).1.1 t) t (entry (run p t) i)
    (run p (t+1)).1 = execute (run p t).1 i.1 a ∧
    history p (t+1) = history p t ++ [a] := by
  intro a
  have h : scan (view (run p t).1.1 t) t a (history p t) = history p t ++ [a] := by
    rcases scan_cases (view (run p t).1.1 t) t a (history p t) with
      ⟨_,eq⟩ | ⟨l,e,r,eq,_,hit,_⟩
    · exact eq
    · rw [clear e (by rw [eq]; simp)] at hit
      contradiction
  have step : run p (t+1) = finish (run p t) i.1 (history p t ++ [a]) := by
    change tick t (run p t) (p t (run p t)) = _
    rw [ins,← h]
    rfl
  have lt : (run p t).2.length < (history p t ++ [a]).length := by simp [history]
  unfold history
  rw [step]
  simp only [finish,lt,↓reduceIte,top_snoc]
  exact ⟨trivial,rfl⟩

private theorem harmless {e : Event} (empty : e.1.1.1 = none) (v : Reader) (t : ℕ) :
    bad v t e = false := by simp [bad,issue,empty,supply]


def checkpoint (q : Question) (b : List Rows) := entry (run (plan q b) 3) (test q)

/-- The first six stages use only that the question cannot be answered
before the parent's first publication. -/
private theorem provisional
    (miss : ∀ t, supply (view [[],[]] t) t (some q) = none) (b : List Rows) :
    let p := plan q b
    history p 4 = history p 3 ++ [(checkpoint q b,none)] ∧
    (run p 4).1 = ([[],[]],[],[0]) ∧ (run p 6).1 = ([b,[]],[],[0]) ∧
    history p 4 <+: history p 6 := by
  intro p
  obtain ⟨r3,h3⟩ := before q b
  change (run p 3).1 = _ at r3
  obtain ⟨first,h4⟩ := advance (p := p) 3 (test q) rfl
    (fun e m => harmless (h3 e m) _ _)
  let a := checkpoint q b
  have neg : issue (view (run p 3).1.1 3) 3 (entry (run p 3) (test q)) = (a,none) := by
    change (a,supply (view (run p 3).1.1 3) 3 (some q)) = _
    rw [r3,miss]
  rw [neg] at first h4
  have r4 : (run p 4).1 = ([[],[]],[],[0]) := by rw [first,r3]; rfl
  have clear (t : ℕ) (e : Event) (m : e ∈ history p 4) : bad (view [[],[]] t) t e = false := by
    rw [h4] at m
    rcases List.mem_append.mp m with l|r
    · exact harmless (h3 e l) _ _
    · obtain rfl := List.mem_singleton.mp r
      change (!Option.isSome (none : Option ℕ) && (supply (view [[],[]] t) t (some q)).isSome) = false
      rw [miss]; rfl
  obtain ⟨call,h5⟩ := advance (p := p) 4 (plain 3) rfl (by rw [r4]; exact clear 4)
  have r5 : (run p 5).1 = ([[],[]],[(0,[])],[]) := by rw [call,r4]; rfl
  obtain ⟨write,h6⟩ := advance (p := p) 5 (plain 4 b) rfl (by
    rw [r5,h5]
    intro e m
    rcases List.mem_append.mp m with l|r
    · exact clear 5 e l
    · obtain rfl := List.mem_singleton.mp r
      exact harmless rfl _ _)
  refine ⟨h4,r4,?_,?_⟩
  · rw [write,r5]; rfl
  · rw [h6,h5]
    exact (List.prefix_append _ _).trans (List.prefix_append _ _)


/-- All stages here belong to one run starting with empty memory.
The corrected event replaces the old negative answer. The parent row
survives even though the two instructions producing it disappear. -/
def Returns (q : Question) (b : List Rows) :=
  let p := plan q b
  let a := checkpoint q b
  let pub := publication (effective q b)
  history p 4 = history p 3 ++ [(a,none)] ∧
    (run p 4).1 = ([[],[]],[],[0]) ∧ (run p 6).1 = ([b,[]],[],[0]) ∧
    ∃ u > 6, ∃ i, history p u = history p 3 ++ [(a,some i)] ∧
      (Machine.watch pub).Sound (history p u) ∧ (run p u).1.2 = ([(1,[])],[0]) ∧
      b <+: pub.rows 0 (u+1) ∧ pub.rows 1 (u+1) = root []

theorem feedback (miss : ∀ t, supply (view [[],[]] t) t (some q) = none)
    (hit : ∀ p : Publication, p.rows 0 6 = b →
      ∃ t, (supply (reader p t) t (some q)).isSome = true) : Returns q b := by
  let p := plan q b
  let c := effective q b
  let pub := publication c
  let a := checkpoint q b
  obtain ⟨h4,r4,r6,pre⟩ := provisional miss b
  have wrote : pub.rows 0 6 = b := by
    change logs (run p 6).1.1 0 = _
    rw [r6]; rfl
  obtain ⟨t,yes⟩ := hit pub wrote
  have clean : (Machine.watch pub).Sound (history p 3) :=
    fun e m _ => harmless ((before q b).2 e m) _ _
  have seen : history p 3 ++ [(a,none)] <+: history p 4 := by rw [h4]
  refine ⟨h4,r4,r6,?_⟩
  rcases (monitored c).settle_next clean seen with ⟨valid,_⟩ | ⟨s,_,refute,kept⟩
  · have no : (supply (reader pub t) t (some q)).isSome = false := valid t
    rw [yes] at no
    contradiction
  have found : (supply (reader pub s) s (some q)).isSome = true := refute
  obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp found
  change (Machine.watch pub).Permanent (history p)
    (history p 3 ++ [(a,supply (reader pub s) s (some q))]) at kept
  rw [hi] at kept
  obtain ⟨u,_,hu,sound,ctrl,_⟩ := resume (t := 3) (a := a) (c := c) rfl kept
  have large : 6 < u := by
    by_contra! small
    have pos := (monitored c).retained sound (List.prefix_refl (history p u)) 6 small
    rw [hu] at pos
    have neg := seen.trans pre
    rcases List.prefix_or_prefix_of_prefix pos neg with f|f <;>
      have eq := f.eq_of_length (by simp [p]) <;> simp [p] at eq
  have back : (run p u).1.2 = ([(1,[])],[0]) := ctrl
  have parent : b <+: pub.rows 0 6 := by rw [wrote]
  refine ⟨u,large,i,hu,sound,back,parent.trans (pub.rows_prefix 0 (by omega)),?_⟩
  have ins : p u (run p u) = plain 4 (root []) := by
    simp [p,plan,show ¬ u < 2 by omega,show u ≠ 3 by omega,
      show ¬ u < 5 by omega,show u ≠ 5 by omega]
  have safe (e : Event) (mem : e ∈ history p u) : bad (view (run p u).1.1 u) u e = false := by
    rw [show view (run p u).1.1 u = reader pub u from funext fun r => (parent_rows c u r).symm]
    exact sound e mem u
  have size : 1 < (run p u).1.1.length := by
    refine (reachable p u).safe.current.issued 1 ?_
    change 1 ∈ (control (run p u).1.2).keys
    rw [back]
    exact List.mem_cons_self
  have write := (advance u _ ins safe).1
  change logs (run p (u+1)).1.1 1 = _
  rw [write]
  change logs (publish ((run p u).1.1,(run p u).1.2) (root [])).1 1 = _
  rw [back]
  exact (congrFun (logs_publish size [] (root [])) 1).trans rfl

end LIS.Full.Machine.Feedback
