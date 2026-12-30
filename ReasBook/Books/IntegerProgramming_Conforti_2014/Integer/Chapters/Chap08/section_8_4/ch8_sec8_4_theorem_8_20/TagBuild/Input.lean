/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.TagBuild.Rows

/-! Read the dimensions from the existing framed input. The stock word is
padded, so its length gives the exponent range even when demand is larger.
The final pass extracts the endpoint lists for the packet builder. -/
namespace CuttingStockProblem.Cells820.TagBuild
open BitRun Binary

def scan : Word → Work (ℕ × Word)
  | [] => pure (0,[])
  | b::bs => do
    let t ← scan bs
    return (t.1+1,Control.write b.toNat t.2)

theorem scan_spec (bs : Word) :
    (scan bs).out = (bs.length,enc (value bs)) ∧ (scan bs).steps = 2*bs.length+1 := by
  induction bs with
  | nil => simp [scan,enc,(Control.word_nil 0).mpr rfl,value]
  | cons b bs ih =>
    have hb : b.toNat ≤ 1 := by cases b <;> decide
    simp only [scan,bind_steps,pure_steps,bind_out,pure_out,ih.1,ih.2,value,List.length_cons,
      enc,Control.write_word _ _ hb,Nat.add_comm b.toNat]
    exact ⟨trivial,by omega⟩

def tally : Vec → Work ℕ
  | [] => pure 0
  | _::xs => do return (← tally xs)+1

lemma tally_spec (xs : Vec) :
    (tally xs).out = xs.length ∧ (tally xs).steps = 2*xs.length+1 := by
  induction xs <;> simp_all [tally]; omega

abbrev Batch := Σ m L, List (Box m L)

def readWindows (input : Word) : Work Batch := do
  let a ← parseWord input
  let b ← parseVec a.2
  let m ← tally b.1
  let u ← scan a.1
  let rs ← windows m u.1 u.2
  return ⟨m,u.1,rs⟩

def run (input : Word) : Work (List (List Ends)) := do
  let r ← readWindows input
  visit (fun e => pure e.2) r.2.2

variable {m : ℕ} (p : CuttingStockProblem m)

lemma stock_spec :
    (scan (stock p)).out = (p.fieldBits,enc p.stockWidth) ∧
    (scan (stock p)).steps = 2*p.fieldBits+1 := by
  simp only [stock,(scan_spec _).1,(scan_spec _).2,word_length,value_word _ _ (fieldW p),
    and_self]

lemma widths_spec :
    (tally (ws p)).out = m ∧ (tally (ws p)).steps = 2*m+1 ∧
    ((ws p).map List.length).sum = m*p.fieldBits := by
  simp [ws,vector,tally_spec,List.map_ofFn,Function.comp_def,word_length,
    List.ofFn_const,List.sum_replicate]

theorem readWindows_out :
    (readWindows (input p)).out =
      ⟨m,p.fieldBits,(Windows.windows p).map fun a => (a,table p a)⟩ := by
  rw [readWindows,input,bind_out,parseWord_spec,bind_out,parseVec_spec,bind_out,
    (widths_spec p).1,bind_out,(stock_spec p).1,bind_out,windows_out,pure_out]

theorem run_out :
    (run (input p)).out = (Windows.windows p).map (table p) := by
  rw [run,bind_out,readWindows_out,visit_spec,List.map_map]
  rfl

def readCost (m L : ℕ) := 4*L+2*(m*L)+6*m+10
def cost (m L : ℕ) := readCost m L + windowCost m L + 4*Windows.limit m L+2

theorem readWindows_steps :
    (readWindows (input p)).steps =
      readCost m p.fieldBits + (windows m p.fieldBits (enc p.stockWidth)).steps := by
  have hw : (ws p).length = m := List.length_ofFn
  rw [readWindows,input,bind_steps,parseWord_spec,bind_steps,parseVec_spec,bind_steps,
    (widths_spec p).1,bind_steps,(stock_spec p).1,bind_steps,pure_steps]
  simp only [(widths_spec p).2.1,(widths_spec p).2.2,(stock_spec p).2,
    hw,show (stock p).length = p.fieldBits from word_length _ _,readCost]
  ring

theorem run_steps :
    (run (input p)).steps = (readWindows (input p)).steps + 4*(Windows.windows p).length+2 := by
  rw [run,bind_steps,readWindows_out]
  simp only [visit_steps,List.length_map,pure_steps,
    List.map_const',List.sum_replicate,smul_eq_mul,mul_one]
  ring

theorem run_le : (run (input p)).steps ≤ cost m p.fieldBits := by
  rw [run_steps,readWindows_steps,cost]
  have := windows_steps p
  have := Windows.windows_bound p
  omega

end CuttingStockProblem.Cells820.TagBuild
