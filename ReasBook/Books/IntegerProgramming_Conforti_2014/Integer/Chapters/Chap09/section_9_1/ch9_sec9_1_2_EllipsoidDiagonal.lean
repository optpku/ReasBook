/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_EllipsoidLine

/-! Functional correctness for axis-aligned ellipsoids of Remark 9.9.
The rational computation tests the rounded point first. The fallback
coordinate is used only on inputs outside the stated hypotheses. -/
open scoped Matrix
open FlatnessSupport FlatnessGeometry

namespace FlatnessBits.EllipsoidDiagonal

variable {n : ℕ}
abbrev Shape (n : ℕ) := Matrix (Fin n) (Fin n) ℚ
abbrev Center (n : ℕ) := Fin n → ℚ
abbrev Cert (P : Set (Fin n → ℝ)) :=
  Sum (IntegralPointCertificate P) (EllipsoidFlatDirectionCertificate P)

/-- Squared gauge of the coordinatewise nearest integer point. -/
def energy (C : Shape n) (a : Center n) : ℚ :=
  ∑ i, (C i i * ((round (a i) : ℚ) - a i)) ^ 2

def findAxis (C : Shape n) : Option (Fin n) :=
  (List.finRange n).find? fun i ↦ decide (2 ≤ (n : ℚ) * |C i i|)

def solve (C : Shape n) (a : Center n) : Sum (Fin n → ℤ) (Fin n → ℤ) :=
  if energy C a ≤ 1 then .inl (fun i ↦ round (a i))
  else
    match findAxis C with
    | some i => .inr (Pi.single i 1)
    | none => .inl (fun i ↦ round (a i))

theorem displacement (C : Shape n) (a : Center n) (hdiag : C.IsDiag)
    (x : Fin n → ℝ) (i : Fin n) :
    (C.map (Rat.castHom ℝ) *ᵥ (x - fun j ↦ (a j : ℝ))) i =
      (C i i : ℝ) * (x i - (a i : ℝ)) := by
  have e : C.map (Rat.castHom ℝ) = Matrix.diagonal (fun j ↦ (C j j : ℝ)) := by
    ext j k
    by_cases h : j = k
    · subst k
      simp
    · simp [Matrix.diagonal_apply, h, hdiag h]
  rw [e, Matrix.mulVec_diagonal]
  rfl

theorem rounded_mem (C : Shape n) (a : Center n) (hdiag : C.IsDiag) :
    Int.cast ∘ (fun i ↦ round (a i)) ∈ E C a ↔ energy C a ≤ 1 := by
  rw [mem_E, euclideanNorm, EuclideanSpace.norm_eq, Real.sqrt_le_one]
  have h : (energy C a : ℝ) =
      ∑ i, ((C i i : ℝ) * ((round (a i) : ℝ) - (a i : ℝ))) ^ 2 := by
    unfold energy
    push_cast
    rfl
  simp only [WithLp.ofLp_toLp, displacement C a hdiag, Function.comp_apply,
    Real.norm_eq_abs, sq_abs]
  rw [← h]
  exact_mod_cast Iff.rfl

theorem energy_of_none (hn : 0 < n) (C : Shape n) (a : Center n)
    (h : findAxis C = none) : energy C a ≤ 1 := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hn₁ : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have hb (i : Fin n) : |C i i * ((round (a i) : ℚ) - a i)| ≤ 1 / (n : ℚ) := by
    have hs : (n : ℚ) * |C i i| < 2 := by
      have hi := List.find?_eq_none.mp h i (List.mem_finRange i)
      simpa using hi
    rw [abs_mul, abs_sub_comm, le_div_iff₀ hn']
    calc
      _ = ((n : ℚ) * |C i i|) * |a i - round (a i)| := by ring
      _ ≤ 2 * (1 / 2 : ℚ) := mul_le_mul hs.le (abs_sub_round _) (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hle : (1 : ℚ) / n ≤ 1 := (div_le_one hn').mpr hn₁
  unfold energy
  calc
    _ ≤ ∑ _i : Fin n, (1 : ℚ) / n := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sq_abs, sq]
      simpa using mul_le_mul (hb i) ((hb i).trans hle) (abs_nonneg _) (by positivity)
    _ = 1 := by simp [ne_of_gt hn']

theorem narrow_width (C : Shape n) (a : Center n) (hdiag : C.IsDiag)
    (i : Fin n) (hi : 2 ≤ (n : ℚ) * |C i i|) :
    directional_width (E C a) (Pi.single i 1) ≤ (n : ℝ) := by
  let f := integral_direction_linear_form (Pi.single i 1)
  have hn : (f '' E C a).Nonempty := ⟨_, _, center_mem_euclideanEllipsoid _ _, rfl⟩
  have he (x : Fin n → ℝ) : f x = x i := by
    have hp : (Int.cast ∘ Pi.single i 1 : Fin n → ℝ) = Pi.single i 1 := by
      ext j
      simp [Pi.single_apply]
    simp [f, integral_direction_linear_form, hp, single_dotProduct]
  have hb (x : Fin n → ℝ) (hx : x ∈ E C a) : |f x - (a i : ℝ)| ≤ n / 2 := by
    let v := C.map (Rat.castHom ℝ) *ᵥ (x - fun j ↦ (a j : ℝ))
    have hv : euclideanNorm v ≤ 1 := hx
    have hh := ((pi_norm_le_iff_of_nonneg (euclideanNorm_nonneg v)).mp
      (norm_le_euclideanNorm v) i).trans hv
    unfold v at hh
    rw [Real.norm_eq_abs, displacement C a hdiag, abs_mul] at hh
    have hd : 2 ≤ (n : ℝ) * |(C i i : ℝ)| := by exact_mod_cast hi
    rw [he]
    have h₁ := mul_le_mul_of_nonneg_right hd (abs_nonneg (x i - (a i : ℝ)))
    rw [mul_assoc] at h₁
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n))
    linarith
  have hu : sSup (f '' E C a) ≤ (a i : ℝ) + n / 2 := by
    apply csSup_le hn
    rintro _ ⟨x,hx,rfl⟩
    linarith [(abs_le.mp (hb x hx)).2]
  have hl : (a i : ℝ) - n / 2 ≤ sInf (f '' E C a) := by
    apply le_csInf hn
    rintro _ ⟨x,hx,rfl⟩
    linarith [(abs_le.mp (hb x hx)).1]
  change sSup (f '' E C a) - sInf (f '' E C a) ≤ (n : ℝ)
  linarith

theorem solve_correct (hn : 0 < n) (C : Shape n) (a : Center n)
    (hdiag : C.IsDiag) (_hC : IsUnit C.det) :
    ∃ c : Cert (E C a), encodeAnswer (solve C a) = encodeSharp c := by
  unfold solve
  split
  · rename_i ht
    exact ⟨.inl ⟨_, (rounded_mem C a hdiag).mpr ht⟩, rfl⟩
  · rename_i ht
    cases hh : findAxis C with
    | none => exact (ht (energy_of_none hn C a hh)).elim
    | some i =>
      have hd : (Pi.single i 1 : Fin n → ℤ) ≠ 0 := by
        intro h
        simpa using congrFun h i
      have hi : 2 ≤ (n : ℚ) * |C i i| := by
        unfold findAxis at hh
        simpa using List.find?_some hh
      have hw : directional_width (E C a) (Pi.single i 1) ≤ ellipsoid_flatness_bound n := by
        apply (narrow_width C a hdiag i hi).trans
        have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
        unfold ellipsoid_flatness_bound
        exact le_mul_of_one_le_right (by positivity)
          (Real.one_le_rpow (by norm_num) (div_nonneg
            (mul_nonneg (by positivity) (sub_nonneg.mpr hn')) (by norm_num)))
      exact ⟨.inr ⟨⟨_,hd,hw.trans (ellipsoidFlatnessBound_le_flatDirectionBound n)⟩,hw⟩,rfl⟩

end FlatnessBits.EllipsoidDiagonal
