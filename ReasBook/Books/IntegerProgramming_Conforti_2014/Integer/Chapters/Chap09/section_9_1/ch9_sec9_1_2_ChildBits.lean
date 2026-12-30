/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_EmitSystem
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_LayerSize

/-! Serialize the reduced system of (9.9). The instruction subtotal covers
the output programs in EmitSystem. Computing the transformation, forming
the child coefficients and preparing the words remain external. -/
namespace FlatnessBits.ChildBits
open BranchSearch
variable {m n : ℕ} (c : Cut n) (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ) (j : ℤ)

def encode : Option (Bits × ℕ) :=
  EmitSystem.run ⟨m, n, c.childA A, c.childb A b j⟩

def limit (n r : ℕ) := 5 * (4 * r ^ 2 + 8 * r) + 2 * n.size + 2

theorem linear : ∃ t, encode c A b j = some (system (c.childA A) (c.childb A b j), t) ∧
    t ≤ 30 * (system (c.childA A) (c.childb A b j)).length :=
  EmitSystem.linear ⟨m, n, c.childA A, c.childb A b j⟩

theorem decoded {xs : Bits} {t : ℕ} (h : encode c A b j = some (xs, t)) :
    SystemReader.decode xs = some ⟨m, n, c.childA A, c.childb A b j⟩ := by
  obtain ⟨u, hu, _⟩ := linear c A b j
  rw [hu] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact SystemReader.decode_encode ⟨m, n, c.childA A, c.childb A b j⟩

theorem length_bound :
    (system (c.childA A) (c.childb A b j)).length ≤
      limit n (ReducedSize.inputSize A b c.D (c.origin j)) := by
  have hs : rational_linear_system_encoding_size (c.childA A) (c.childb A b j) ≤
      4 * (ReducedSize.inputSize A b c.D (c.origin j)) ^ 2 +
      8 * ReducedSize.inputSize A b c.D (c.origin j) :=
    ReducedSize.reduced_size A b c.D (c.origin j)
  exact (size_bounds _ _).2.trans
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 5 hs) _) _)

theorem certified : ∃ t, encode c A b j = some (system (c.childA A) (c.childb A b j), t) ∧
    t + (system (c.childA A) (c.childb A b j)).length ≤
      31 * limit n (ReducedSize.inputSize A b c.D (c.origin j)) := by
  obtain ⟨t, ht, hb⟩ := linear c A b j
  have := length_bound c A b j
  exact ⟨t, ht, by omega⟩

theorem layer_bound {s : ℕ} (ht : ∀ i k, EncodingSize.integer (c.T i k) ≤ s)
    (hd : coefficientGcd c.d ∣ j) :
    ∃ t, encode c A b j = some (system (c.childA A) (c.childb A b j), t) ∧
      t + (system (c.childA A) (c.childb A b j)).length ≤
        31 * limit n (rational_linear_system_encoding_size A b +
          (n + 1) * (n * s + (EncodingSize.integer j + s))) := by
  obtain ⟨t, he, hb⟩ := linear c A b j
  have hc := c.child_size j ht hd A b
  have hs := (size_bounds (c.childA A) (c.childb A b j)).2
  refine ⟨t, he, ?_⟩
  unfold limit
  dsimp only at hc
  omega

end FlatnessBits.ChildBits
