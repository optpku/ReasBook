/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.BoxControl.Invoke

namespace CuttingStockProblem.Cells820.BoxControl
variable {m : ℕ} (p : CuttingStockProblem m) {α : Type}

def Meter.tick (b : Meter α) (k : ℕ) : Meter α := { b with steps := b.steps+k }

def combine (u : Ports p α) (b c : Meter α) (n : ℕ) : Meter α :=
  ⟨b.wire.plus c.wire,b.steps+c.steps+n,u.join b.packet c.packet,u.join b.reply c.reply⟩

/-- Inspect a list cell, resume after the invocation and inspect the
answer tag on return from the tail. One additional cons only on a hit.
Reusing the tail preserves the original order without an append scan. -/
def gather (u : Ports p α) (e : Kernel) :
    List (Windows.Window p) → Option (p.Plan × Meter α)
  | [] => some ([],⟨⟨0,0,0,0⟩,1,u.empty,u.empty⟩)
  | a::as => do
    let (s,b) ← invoke p u e a
    let (t,c) ← gather u e as
    match s with
    | none => return (t,combine p u b c 3)
    | some x => return (x::t,combine p u b c 4)

/-- One transfer to the lookup and another to the shared traversal. -/
def run (u : Ports p α) (d : Control.Deck) (as : List (Windows.Window p)) :
    Option (p.Plan × Meter α) := do
  let k := Control.fetch (m+1) d
  let (t,c) ← gather p u k.1 as
  return (t,c.tick (k.2+2))

/-- Proof-side formula. It is not evaluated by the controller. -/
def walkSteps (e : Kernel) (as : List (Windows.Window p)) (L : p.Plan) (b : Windows.Bill) :=
  1 + 10*as.length + b.sent + L.length + (as.map (clock p e)).sum

def steps (e : Kernel) (as : List (Windows.Window p)) (L : p.Plan) (b : Windows.Bill) :=
  walkSteps p e as L b + (m+2+2)

theorem gather_eq (u : Ports p α) (e : Kernel) (as : List (Windows.Window p))
    (h : ∀ a ∈ as, Agrees p u e a) :
    (gather p u e as).map visible =
    (Windows.collect p e as).map (fun r => (r.1,r.2,walkSteps p e as r.1 r.2)) := by
  induction as with
  | nil => simp [gather,Windows.collect,walkSteps,visible]
  | cons a as ih =>
    have hi := invoke_eq p u e a (h a List.mem_cons_self)
    specialize ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    cases hj : invoke p u e a with
    | none =>
      cases hq : Windows.query p a e <;> simp [hj,hq,gather,Windows.collect] at hi ⊢
    | some r =>
      obtain ⟨s,b⟩ := r
      rw [hj] at hi
      cases hq : Windows.query p a e with
      | none => simp [hq] at hi
      | some z =>
        obtain ⟨s',b'⟩ := z
        simp only [hq,Option.map_some,Option.some.injEq,Prod.mk.injEq,visible] at hi
        obtain ⟨rfl,rfl,hb⟩ := hi
        cases ht : gather p u e as with
        | none =>
          cases hc : Windows.collect p e as <;>
            simp [hj,hq,ht,hc,gather,Windows.collect] at ih ⊢
        | some w =>
          obtain ⟨t,c⟩ := w
          rw [ht] at ih
          cases hc : Windows.collect p e as with
          | none => simp [hc] at ih
          | some v =>
            obtain ⟨t',c'⟩ := v
            simp only [hc,Option.map_some,Option.some.injEq,Prod.mk.injEq,visible] at ih
            obtain ⟨rfl,rfl,hw⟩ := ih
            cases s <;> simp [gather,Windows.collect,hj,hq,ht,hc,visible,combine,hb,hw,
              walkSteps,Windows.Bill.plus] <;> omega

theorem run_eq (u : Ports p α) (bank : Bank m) (as : List (Windows.Window p))
    (h : ∀ a ∈ as, Agrees p u (bank (Windows.slot m)) a) :
    (run p u (Control.deck bank) as).map visible =
      (Windows.collect p (bank (Windows.slot m)) as).map
        (fun r => (r.1,r.2,steps p (bank (Windows.slot m)) as r.1 r.2)) := by
  let f := fun r : p.Plan × Windows.Bill × ℕ => (r.1,r.2.1,r.2.2+(m+2+2))
  have he := congrArg (Option.map f) (gather_eq p u _ as h)
  rw [run,select_eq]
  cases ht : gather p u (bank (Windows.slot m)) as <;>
    simpa [ht,visible,Meter.tick,Option.map_map,Function.comp_def,f,steps] using he

theorem same_output (u : Ports p α) (bank : Bank m) (as : List (Windows.Window p))
    (h : ∀ a ∈ as, Agrees p u (bank (Windows.slot m)) a) :
    (run p u (Control.deck bank) as).map (fun r => (r.1,r.2.wire)) =
      Windows.collect p (bank (Windows.slot m)) as := by
  have he := congrArg (Option.map (fun r : p.Plan × Windows.Bill × ℕ => (r.1,r.2.1)))
    (run_eq p u bank as h)
  simpa [visible,Option.map_map,Function.comp_def] using he

theorem generate_eq (bank : Bank m) :
    (run p (original p) (Control.deck bank) (Windows.windows p)).map
      (fun r => (r.1,r.2.wire)) = Windows.generate p (bank (Windows.slot m)) :=
  same_output p (original p) bank _ (fun _ _ => original_agrees p _ _)

end CuttingStockProblem.Cells820.BoxControl
