/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SystemReader
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Adder

/-! Row-major layout and a linear length bound for separately framed
variable-width records. -/
namespace FlatnessBits.SystemFrames

def entries (s : SystemReader.Input) : List ℚ :=
  (List.ofFn (fun i ↦ s.A i)).flatMap List.ofFn ++ List.ofFn s.b

theorem encode (s : SystemReader.Input) :
    s.encode = natural s.m ++ natural s.n ++ (entries s).flatMap rational := by
  simp only [SystemReader.Input.encode, system, entries, List.flatMap_append,
    List.flatMap_assoc, List.append_assoc, rationals]
  rfl

theorem count (s : SystemReader.Input) : (entries s).length = s.m * s.n + s.m := by
  have hl (xs : List (Fin s.n → ℚ)) : (xs.flatMap List.ofFn).length = xs.length * s.n := by
    induction xs with
    | nil => simp
    | cons x xs ih => rw [List.flatMap_cons, List.length_append, List.length_ofFn, ih,
        List.length_cons, Nat.succ_mul, Nat.add_comm]
  rw [entries, List.length_append, hl, List.length_ofFn, List.length_ofFn]

theorem frame_length (xs : Bits) : (Binary.frame xs).length = 2 * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp only [Binary.frame, List.length_cons, ih]
    omega

theorem flat_length (xs : List ℚ) (get : ℚ → Bits) :
    (xs.flatMap (Binary.frame ∘ get)).length = 2 * (xs.flatMap get).length + xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, Function.comp_apply, frame_length, ih,
      List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem list_bound (xs : List ℚ) (get : ℚ → Bits) (c : ℕ)
    (h : ∀ q, (get q).length ≤ c * (rational q).length) :
    (xs.flatMap (Binary.frame ∘ get)).length ≤ (2*c + 1) * (xs.flatMap rational).length := by
  induction xs with
  | nil => simp
  | cons q xs ih =>
    rw [List.flatMap_cons, List.length_append, Function.comp_apply, frame_length,
      List.flatMap_cons, List.length_append, Nat.mul_add]
    refine Nat.add_le_add ?_ ih
    have hp : 1 ≤ (rational q).length := by rw [rational_length]; omega
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h q)) hp

theorem bound (s : SystemReader.Input) (get : ℚ → Bits) (c : ℕ)
    (h : ∀ q, (get q).length ≤ c * (rational q).length) :
    ((entries s).flatMap (Binary.frame ∘ get)).length ≤ (2*c + 1) * s.encode.length := by
  rw [encode, List.length_append]
  exact (list_bound _ get c h).trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

end FlatnessBits.SystemFrames
