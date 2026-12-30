/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_OperandPad

/-! No width argument. The two indexed interpreters receive fuel linear in
the respective input lengths. Their returned counts are added exactly. -/
namespace FlatnessBits.OperandRead
open Binary OperandPad Stream
open WordShear (width)
open FractionOps (loadCost)

def load (b : Block) (xs : Bits) : Option (Bits × ℕ) := do
  let (ys,t) ← IndexedCode.evalCode (program b) xs (6*xs.length+6)
  let (zs,u) ← IndexedCode.evalCode WordReader.code ys (3*ys.length+4)
  return (zs,t+u)

theorem read {b : Block} {xs : Bits} {t w : ℕ} {z : ℤ}
    (h : run (program b) xs t = some (WordReader.input w z,t))
    (ht : t ≤ 6*xs.length+6) (hw : z.natAbs.size ≤ w) :
    load b xs = some (word w z,t+loadCost w z) := by
  have eq : ∀ {p : Program} {a b : Bits} {f t k : ℕ},
      run p a f = some (b,t) → t ≤ k → IndexedCode.evalCode p a k = some (b,t) := by
    intro p a b f t k e le
    rw [IndexedCode.exact_run,run,SwapRows.threshold (p := p) (s := {left := a})
      (f := f) (t := t) (y := b) e k,if_pos le]
  have hu : 2*w+z.natAbs.size+4 ≤ 3*(WordReader.input w z).length+4 := by
    rw [WordReader.input,List.length_append,List.length_replicate,integer,
      List.length_cons,natural_length]
    omega
  simp only [load,eq h ht,Option.bind_eq_bind,Option.bind_some,
    eq (WordReader.exact_execution _ _ hw) hu,Option.pure_def,loadCost]

variable (x y a : ℤ)

theorem first :
    load TriplePad.block (input x y a) =
      some (word (width x y a) x,TriplePad.cost x y a + loadCost (width x y a) x) := by
  have h := TriplePad.prepared x y a []
  rw [List.append_nil] at h
  apply read (xs := input x y a) h
  · rw [size]
    simp only [TriplePad.cost,integer,List.length_cons,natural_length,width,EncodingSize.integer_eq]
    omega
  · simp only [width,EncodingSize.integer_eq]; omega

theorem second_read :
    load second (input x y a) =
      some (word (width x y a) y,middle x y a + loadCost (width x y a) y) := by
  have h := second_spec x y a []
  rw [List.append_nil] at h
  apply read (xs := input x y a) h
  · rw [size]
    simp only [middle,integer,List.length_cons,natural_length,width,EncodingSize.integer_eq]
    omega
  · simp only [width,EncodingSize.integer_eq]; omega

theorem third_read :
    load third (input x y a) =
      some (word (width x y a) a,last x y a + loadCost (width x y a) a) := by
  have h := third_spec x y a []
  rw [List.append_nil] at h
  apply read (xs := input x y a) h
  · rw [size]
    simp only [last,List.length_append,integer,List.length_cons,natural_length,width,EncodingSize.integer_eq]
    omega
  · simp only [width,EncodingSize.integer_eq]; omega

theorem constant_read :
    load minus (input x y a) =
      some (word (width x y a) (-1),3*width x y a+4 + loadCost (width x y a) (-1)) := by
  have h := minus_spec x y a []
  rw [List.append_nil] at h
  apply read (xs := input x y a) h
  · rw [size]; omega
  · rw [show (-1 : ℤ).natAbs.size = 1 from rfl]
    simp only [width,EncodingSize.integer_eq]; omega

def prep := TriplePad.cost x y a + middle x y a + last x y a + (3*width x y a+4)

theorem prep_eq : prep x y a = 29*EncodingSize.integer x +
    21*EncodingSize.integer y + 13*EncodingSize.integer a + 12 := by
  simp only [prep,TriplePad.cost,middle,last,integer,List.length_append,List.length_cons,
    natural_length,width,EncodingSize.integer_eq]
  omega

def compute (xs : Bits) : Option (Bits × ℕ) := do
  let (m,t) ← load minus xs
  let (v,u) ← load third xs
  let (p,r) ← StackProduct.run m v
  let (b,s) ← load second xs
  let (z,c) ← StackProduct.run p b
  let (f,d) ← load TriplePad.block xs
  let (g,e) ← StackProduct.plus f z
  return (g,t+u+r+s+c+d+e)

theorem computed :
    compute (input x y a) = some (word (width x y a) (x + -a*y),
      LoadedShear.ticks x y a + prep x y a) := by
  simp only [compute,first,second_read,third_read,constant_read,
    Option.bind_eq_bind,Option.bind_some,StackProduct.execution,
    StackProduct.plus_word,neg_one_mul,Option.pure_def,LoadedShear.ticks,prep]
  simp only [Option.some.injEq,Prod.mk.injEq,true_and]
  ac_rfl

end FlatnessBits.OperandRead
