/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Control.Dispatch
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Windows.Wire

/-! Only control of the representative queries. The list of windows and
the statically linked deck are inputs. External stages may supply their
own counters. With the original functions their counter type is Unit,
so no execution time for either stage is asserted. -/
namespace CuttingStockProblem.Cells820.BoxControl
open Polynomial FlatnessBits
variable {m : ℕ} (p : CuttingStockProblem m) {α : Type}

structure Ports (α : Type) where
  send : Windows.Window p → Bits × α
  read : Windows.Window p → Bits → Option (Option p.Roll) × α
  empty : α
  join : α → α → α

def original : Ports p Unit where
  send a := (Windows.payload p a,())
  read a out := (Windows.parse p a out,())
  empty := ()
  join _ _ := ()

structure Meter (α : Type) where
  wire : Windows.Bill
  steps : ℕ
  packet : α
  reply : α
  deriving Repr

/-- All requests have dimension m+1. One linked lookup suffices for the
entire traversal, including the case of no windows. -/
theorem select_eq (bank : Bank m) :
    Control.fetch (m+1) (Control.deck bank) = (bank (Windows.slot m),m+2) := by
  apply Control.fetch_eq
  have h : (Control.deck bank).1 :: (Control.deck bank).2 = List.ofFn bank := by
    rw [List.ofFn_succ]; rfl
  have hi : m+1 < maxDim m+1 := (Windows.slot m).isLt
  rw [h,List.getElem?_eq_getElem (by simpa using hi)]
  simp only [List.getElem_ofFn]
  rfl

/-- Six local transfers to the sender, length reader, clock, solver,
reply reader and caller. Inspect the run and parse tags on return.
The output length in wire is ghost instrumentation. No second length
scan feeds the clock. Its count and the solver share the request. -/
def invoke (u : Ports p α) (e : Kernel) (a : Windows.Window p) :
    Option (Option p.Roll × Meter α) := do
  let req := u.send a
  let n := Control.count req.1
  let f := Control.deadline n.1 e.terms
  let (out,k) ← FlatnessBits.run e.code req.1 f.1
  let ans := u.read a out
  let s ← ans.1
  return (s,⟨⟨1,n.1,out.length,k⟩,n.2+f.2+6,req.2,ans.2⟩)

/-- The read port need only agree on the actual solver response. -/
def Agrees (u : Ports p α) (e : Kernel) (a : Windows.Window p) :=
  (u.send a).1 = Windows.payload p a ∧
  ∀ out k, FlatnessBits.run e.code (Windows.payload p a)
      (e.fuel (Windows.payload p a).length) = some (out,k) →
    (u.read a out).1 = Windows.parse p a out

theorem original_agrees (e : Kernel) (a : Windows.Window p) :
    Agrees p (original p) e a := ⟨rfl,fun _ _ _ => rfl⟩

def clock (e : Kernel) (a : Windows.Window p) :=
  (Control.deadline (Windows.payload p a).length e.terms).2

noncomputable def clockPoly (m : ℕ) (e : Kernel) :=
  Control.clockCost (Windows.requestPoly m) e.terms

theorem clock_spec (e : Kernel) (a : Windows.Window p) :
    (Control.deadline (Windows.payload p a).length e.terms).1 =
      e.fuel (Windows.payload p a).length ∧
    clock p e a ≤ (clockPoly m e).eval p.fieldBits :=
  Control.deadline_spec (Windows.requestPoly m) _ _
    (by rw [Windows.eval_request]; exact Windows.payload_length p a) _

def visible {β : Type} (r : β × Meter α) := (r.1,r.2.wire,r.2.steps)

/-- Equality also covers failure. It does not rely on certification. -/
theorem invoke_eq (u : Ports p α) (e : Kernel) (a : Windows.Window p)
    (h : Agrees p u e a) :
    (invoke p u e a).map visible =
    (Windows.query p a e).map (fun r => (r.1,r.2,r.2.sent+1+clock p e a+6)) := by
  unfold invoke Windows.query
  simp only [h.1,Control.count_eq,(clock_spec p e a).1]
  cases hr : FlatnessBits.run e.code (Windows.payload p a)
      (e.fuel (Windows.payload p a).length) with
  | none => rfl
  | some x =>
    obtain ⟨out,k⟩ := x
    cases ht : Windows.parse p a out <;> simp [h.2 out k hr,ht,visible,clock]

end CuttingStockProblem.Cells820.BoxControl
