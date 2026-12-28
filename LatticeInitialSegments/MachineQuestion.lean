module
public import LatticeInitialSegments.MachineRun

/-! Interpret a local question at its actual position in the global
history. Both an immediate reply and a later correction feed the same
continuation. The intervening work may concern unrelated parent routes. -/
@[expose] public section
namespace LIS.Full.Machine
open Encodable Dialogue
set_option synthInstance.maxSize 2048

abbrev Input := Route × Dialogue.Codes × Query.Source

theorem ask_pr {L A : Type} [Primcodable L] [Primcodable A] :
    Primrec (fun z : Input × Command L A => ask z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  let K := Option A × Word × Option L × ℕ × ℕ
  let T := Input × K
  have r : Primrec (fun z : T => z.1.1) := .comp .fst .fst
  have codes : Primrec (fun z : T => z.1.2.1) := .comp .fst (.comp .snd .fst)
  have src : Primrec (fun z : T => z.1.2.2) := .comp .snd (.comp .snd .fst)
  have s : Primrec (fun z : T => z.2.2.1) := .comp .fst (.comp .snd .snd)
  have rest : Primrec (fun z : T => z.2.2.2.2) := .comp .snd (.comp .snd (.comp .snd .snd))
  have label : Primrec (fun z : T => z.2.2.2.1) := .comp .fst (.comp .snd (.comp .snd .snd))
  have q := Primrec.encode.comp (src.pair ((s.pair (.comp .fst rest)).pair (.comp .snd rest)))
  have cv := Primrec.option_some.comp (r.pair ((Primrec.const false).pair
    ((Primrec.snd.comp codes).pair q)))
  let sp := fun z : T => fun k : L =>
    some (z.1.1,true,z.1.2.1.1,encode (z.1.2.2,z.2.2.1,k))
  have sc : Primrec₂ sp := Primrec.option_some.comp ((r.comp .fst).pair
    ((Primrec.const true).pair ((Primrec.fst.comp (codes.comp .fst)).pair
      (Primrec.encode.comp ((src.comp .fst).pair ((s.comp .fst).pair .snd))))))
  have choose := Primrec.option_casesOn label cv sc
  let f := fun (x : Input) (k : K) => Option.casesOn (motive := fun _ => Option Question) k.1
    (Option.casesOn (motive := fun _ => Option Question) k.2.2.1
      (some (x.1,false,x.2.1.2,encode (x.2.2,(k.2.1,k.2.2.2.1),k.2.2.2.2)))
      (sp (x,k))) (fun _ => none)
  have step : Primrec₂ f :=
    Primrec.option_casesOn (g := fun _ (_ : A) => none) (.comp .fst .snd) choose (.const none)
  refine (Primrec.option_casesOn (g := fun t : Input × Command L A => f t.1)
    Primrec.snd (.const none) (step.comp (.comp .fst .fst) .snd)).of_eq ?_
  rintro ⟨x,_|⟨_|a,w,_|k,h,z⟩⟩ <;> rfl

variable {next : Policy}

def reader (p : Publication) (t : ℕ) : Reader := fun r => (p.parent r).rows t

/-- Start at the end of a permanent history. The real machine records
the instruction and the result of its bounded test immediately. -/
theorem recorded (c : Computable₂ next) {t : ℕ}
    (clean : (Machine.watch (publication c)).Sound (history next t)) :
    history next (t+1) = history next t ++
      [issue (reader (publication c) t) t (entry (run next t) (next t (run next t)))] := by
  let p := publication c
  have eq : view (run next t).1.1 t = reader p t :=
    funext fun r => (parent_rows c t r).symm
  change scan (view (run next t).1.1 t) t
    (issue (view (run next t).1.1 t) t _) (history next t) = _
  rw [eq,scan_eq (m := Machine.watch p) (s := t) (v := reader p t) (fun _ => rfl) (fun _ => rfl)]
  have h := clean.advance_append t (issue (reader p t) t (entry (run next t) (next t (run next t)))) []
  rw [List.append_nil] at h
  exact h

variable {L A : Type} [Lattice L] [BoundedOrder L] [Finite L] [Nontrivial L]
    [Primcodable L] {d : ℕ} {P : Code.Presentation L d}
    {o : Word} {k : L} {R : Evidence → A → Prop} {f : Play L A}
    {cap : ℕ} {hist : List ℕ} {r : Route} {codes : Codes} {src : Query.Source}

/-- At a sound prefix a local instruction either has its specified final
status or acquires a positive reply in the permanent global history. The
reply advances the exact saved transcript within its original bound. -/
theorem resolve (c : Computable₂ next) (ok : CorrectCodes P codes)
    (g : Cursor P o k R (evidence src ((publication c).parent r).rows) f cap hist)
    {t : ℕ} (clean : (Machine.watch (publication c)).Sound (history next t))
    (question : (next t (run next t)).2.1 = ask r codes src (f hist))
    (tape : (next t (run next t)).2.2.2.1 = hist) :
    let p := publication c
    let l := history next t
    let a := entry (run next t) (next t (run next t))
    let E := evidence src (p.parent r).rows
    a.2.2.1 = hist ∧
      (((Machine.watch p).Permanent (history next) (l ++ [(a,none)]) ∧ Status P o k R E True (f hist)) ∨
        ∃ i, (Machine.watch p).Permanent (history next) (l ++ [(a,some i)]) ∧
          Cursor P o k R E f cap (hist ++ [i]) ∧ hist.length < cap) := by
  intro p l a E
  refine ⟨tape,?_⟩
  let e := issue (reader p t) t a
  have eq (s : ℕ) : supply (reader p s) s a.1.1 =
      Dialogue.answer codes (src,(p.parent r).rows s,s) (f hist) := by
    rw [show a.1.1 = _ from question]
    exact supply_ask _ _ _ _ _ _
  have hit {s i : ℕ} (yes : supply (reader p s) s a.1.1 = some i) :
      Cursor P o k R E f cap (hist ++ [i]) ∧ hist.length < cap := by
    have step := g.advance ok ((eq s).symm.trans yes)
    exact ⟨step,by have := step.bound; simp at this; omega⟩
  have h : l ++ [e] <+: history next (t+1) := by rw [recorded c clean]
  rcases (monitored c).settle_next clean h with ⟨valid,kept⟩ | ⟨u,_,bad,kept⟩
  · change (Machine.watch p).Permanent (history next) (l ++ [(a,supply (reader p t) t a.1.1)]) at kept
    cases reply : supply (reader p t) t a.1.1 with
    | some i => rw [reply] at kept; exact .inr ⟨i,kept,hit reply⟩
    | none =>
      rw [reply] at kept
      refine .inl ⟨kept,g.survive ok (p.parent r).inc ?_⟩
      intro s
      have no : (!e.2.isSome && (supply (reader p s) s a.1.1).isSome) = false := valid s
      have rfl' : e.2 = none := reply
      rw [rfl',eq s] at no
      exact no
  · have pos : (supply (reader p u) u a.1.1).isSome = true :=
      (Bool.and_eq_true_iff.mp bad).2
    obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp pos
    change (Machine.watch p).Permanent (history next) (l ++ [(a,supply (reader p u) u a.1.1)]) at kept
    rw [hi] at kept
    exact .inr ⟨i,kept,hit hi⟩

end LIS.Full.Machine
