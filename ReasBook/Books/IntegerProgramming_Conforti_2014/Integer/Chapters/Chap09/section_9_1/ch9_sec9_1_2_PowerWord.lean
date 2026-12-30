/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UnaryRows
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Signed

/-! Each unary token produces a low zero. The terminator produces the
single set bit and a zero sign bit. The instruction count for both stages
is linear in the exponent, hence in the output length. Host conversion of
the input and decoding of the final word are outside the count. -/
namespace FlatnessBits.PowerWord
open ProgramChain (Steps step stop)

def code : Program :=
  [.pop false 4 2 1, .emit false 0, .emit true 3, .emit false 4, .halt]

def bits (k : ℕ) := List.replicate k false ++ [true,false]

theorem execution (k : ℕ) (acc : Bits) :
    execute code (2*k+4) ⟨0,List.replicate k true ++ [false],[],acc⟩ =
      some (acc.reverse ++ bits k,2*k+4) := by
  induction k generalizing acc with
  | zero =>
    change some ((false::true::acc).reverse,4) = _
    rw [List.reverse_cons,List.reverse_cons,List.append_assoc]
    rfl
  | succ k ih =>
    have h : Steps code ⟨0,List.replicate (k+1) true ++ [false],[],acc⟩
        ⟨0,List.replicate k true ++ [false],[],false::acc⟩ 2 :=
      step (i := .pop false 4 2 1) rfl rfl (step (i := .emit false 0) rfl rfl stop)
    rw [show 2*(k+1)+4 = 2*k+4+2 by omega]
    simpa only [bits,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.replicate_succ,List.cons_append] using h (ih _)

theorem value (k : ℕ) : Binary.decode (bits k) = Int.ofNat (2 ^ k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hx : (bits k).isEmpty = false := by simp [bits]
    rw [show bits (k+1) = false :: bits k from rfl,Binary.decode,hx,ih,pow_succ']
    simp

def run (k : ℕ) : Option (ℤ × ℕ) := do
  let (xs,t) ← FlatnessBits.run UnaryRows.code k.bits (15*k+5)
  let (ys,u) ← FlatnessBits.run code xs (2*k+4)
  return (Binary.decode ys,t+u)

theorem linear (k : ℕ) :
    ∃ t, run k = some (Int.ofNat (2 ^ k), t) ∧ t ≤ 20*k+12 := by
  obtain ⟨u,hu,hl⟩ := UnaryRows.linear k
  have he : FlatnessBits.run code (List.replicate k true ++ [false]) (2*k+4) =
      some (bits k,2*k+4) := execution k []
  refine ⟨u+(2*k+4),?_,by omega⟩
  simp only [run,run_mono hu hl,Option.bind_eq_bind,Option.bind_some,he,value]
  rfl

end FlatnessBits.PowerWord
