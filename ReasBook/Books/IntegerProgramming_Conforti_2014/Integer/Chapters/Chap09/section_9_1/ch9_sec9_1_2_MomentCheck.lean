/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MomentError

/-! A single finite program checks both inclusions with a candidate
inverse and one weight per inequality. -/
namespace FlatnessBits.MomentCode
open Binary BitRoutine FieldOps Columns AxisFold AxisCost Polynomial
open VertexQuotient (literal constantQ)
open TrialTransport (plus added)
open RowBounded (both and_bits)
open scoped Matrix
attribute [local irreducible] massCode defect radiusCode count weight TrialBits.le
  GaugeProduct.difference GaugeProduct.product TrialTransport.plus AxisInner.routine
  AxisFold.every
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
  (M D : Shape n) (a : Fin n → ℚ) (w : Fin m → ℚ)

def sign := every count (TrialBits.le (literal 0) weight)
def strict := (GaugeProduct.difference defect (literal 1)).seq VertexConstraint.sign
def limit := TrialBits.le (plus massCode (GaugeProduct.product radiusCode defect)) radiusCode
def routine := both (drop.seq AxisInner.routine) (both sign (both strict limit))

local notation "T" => tape A b M D a w

theorem emitted : routine.Emits T [Moment.accepts w A b M D a] := by
  have hr := radius_ok A b M D a w
  have he := defect_ok A b M D a w
  have hs := chain (GaugeProduct.minus he (constantQ 1 _)) (VertexConstraint.negative _)
  simp only [sub_neg] at hs
  exact and_bits (chain (dropped _ _) (AxisInner.emitted A b M D a))
    (and_bits (verified (count_ok A b M D a w) (fun i => 0 ≤ w i)
      (fun i => TrialBits.compare (constantQ 0 _) (weight_ok A b M D a w i)))
      (and_bits hs (TrialBits.compare (added (mass_ok A b M D a w)
        (GaugeProduct.times hr he)) hr)))

def size := AxisInner.size A b M a + EncodingSize.rationalVector w

theorem length : (T).length ≤ 40 * size A b M a w + 7 * rational_matrix_encoding_size D + 20 := by
  have ha := (size_bounds (0 : Matrix (Fin m) (Fin 0) ℚ) w).2
  have hz : rational_matrix_encoding_size (0 : Matrix (Fin m) (Fin 0) ℚ) = 0 := by
    simp [rational_matrix_encoding_size,EncodingSize.rationalVector]
  have hs0 : Nat.size 0 = 0 := rfl
  have hn := vector_size_ge a
  have hs : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have hi := AxisInner.input_length A b M D a
  simp only [tape,List.length_append,SystemFrames.frame_length,size,AxisInner.size,
    rational_linear_system_encoding_size] at *
  omega

theorem measured : ∃ p : Polynomial ℕ, ∀ {r d : ℕ}
    (A : Matrix (Fin r) (Fin d) ℚ) (b : Fin r → ℚ) (M D : Shape d) (a : Fin d → ℚ)
    (w : Fin r → ℚ), ∃ t,
    Trace routine (tape A b M D a w) [Moment.accepts w A b M D a] t ∧
    (tape A b M D a w).length + t ≤ p.eval (size A b M a w + rational_matrix_encoding_size D) ∧
    (M * D = 1 → (tape A b M D a w).length + t ≤ p.eval (size A b M a w)) := by
  obtain ⟨q,hq⟩ := rational_matrix_inverse_encoding_size_is_polynomially_bounded
  obtain ⟨p,hp⟩ := routine.polynomial
  refine ⟨(X + p).comp (40 * X + 7 * q + 20),?_⟩
  intro r d A b M D a w
  obtain ⟨t,ht,hb⟩ := exact_steps (emitted A b M D a w)
  rw [← hp] at hb
  have h := length A b M D a w
  have g : (tape A b M D a w).length + t ≤
      (X + p).eval (tape A b M D a w).length := by simpa using hb
  refine ⟨t,ht,g.trans ?_,fun hi => g.trans ?_⟩
  · rw [eval_comp]
    apply evalMono
    simp only [eval_add,eval_mul,eval_X,eval_ofNat]
    omega
  · have he := hq d M (AxisInner.unit_of_right M D hi)
    rw [Matrix.inv_eq_right_inv hi] at he
    have hm : rational_matrix_encoding_size M ≤ size A b M a w :=
      ((Nat.le_add_right _ (EncodingSize.rationalVector a)).trans (Nat.le_add_left _ _)).trans
        (Nat.le_add_right _ _)
    have := he.trans (evalMono q hm)
    rw [eval_comp]
    apply evalMono
    simp only [eval_add,eval_mul,eval_X,eval_ofNat]
    omega

end FlatnessBits.MomentCode
