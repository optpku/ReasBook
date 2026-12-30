/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerNegation

/-! Read, pad, multiply, emit and decode each coordinate of (9.9).
The expression below depends only on digit lengths and the product sign.
It does not invoke the evaluator. -/
namespace FlatnessBits.LayerCharge
open Binary PairPadding LayerProduct

def overhead (x y : ℤ) :=
  let w := width x y
  18*w+20*x.natAbs.size+22*y.natAbs.size+7*(x*y).natAbs.size+77+
    (if x*y < 0 then 8*w+5 else 0)

def ticks (x y : ℤ) := mulCost (width x y) + overhead x y

theorem prepared (x y : ℤ) : (prepare x y).2 = 11*width x y+11 := by
  simp only [prepare, PlainTape.finish, PlainTape.signed, PlainTape.unsigned, Function.comp_apply,
    LowBuffer.put, LowBuffer.enclose, StackAppend.push_eq, LowBuffer.framed, WireJoin.move_eq,
    List.length_reverse, List.length_append, SystemFrames.frame_length, List.length_cons,
    List.length_nil, width, Nat.size_eq_bits_len]
  omega

theorem loaded (x y : ℤ) :
    LayerGuard.ticks x y = 20*x.natAbs.size+22*y.natAbs.size+54 := by
  simp only [LayerGuard.ticks, time, WordReader.input, integer, List.length_append,
    List.length_cons, List.length_replicate, natural_length, width]
  omega

theorem encoded (x y : ℤ) :
    let w := width x y
    compute (input x y) = some (integer (x*y),
      LayerGuard.ticks x y+mulCost w+LayerNegation.charge w (x*y)) := by
  have hw : EncodingSize.integer (x*y) ≤ width x y := by
    have h := RestoreSize.integer_mul x y
    simp only [EncodingSize.integer_eq,width] at h ⊢
    omega
  simp only [compute, LayerGuard.operands, Option.bind_eq_bind, Option.bind_some,
    multiply_word, word_length, IndexedCode.exact_run, LayerNegation.output _ _ hw,
    Option.pure_def]

theorem product_exact (x y : ℤ) : LayerProduct.product x y = some (x*y,ticks x y) := by
  have he : (prepare x y).1 = input x y :=
    (PlainTape.flushed (PlainTape.join (PlainTape.int_ok x) (PlainTape.int_ok y))).output
  have hu := ReadDigits.int_spec (x*y) []
  rw [List.append_nil,← CompactSigned.int_eq] at hu
  simp only [LayerProduct.product,he,encoded,hu,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
    Option.some.injEq, Prod.mk.injEq, true_and, prepared, loaded, ticks, overhead,
    LayerNegation.charge, EmitNatural.cost, width]
  omega

theorem linear_overhead (x y : ℤ) :
    38*width x y+37 ≤ overhead x y ∧ overhead x y ≤ 55*width x y+31 := by
  have h := RestoreSize.integer_mul x y
  simp only [EncodingSize.integer_eq] at h
  simp only [overhead,width]
  split <;> omega

end FlatnessBits.LayerCharge
