/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CentralClear

namespace FlatnessBits.Central
open scoped Matrix
open BallSpace BallGain BallBox Columns FlatnessSupport
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def detBits (n s : ℕ) := (n + (s * dim n + s)) * n + 1

theorem integer_det (Z : Matrix (Fin n) (Fin n) ℤ) (s : ℕ)
    (hz : ∀ i j, (Z i j).natAbs ≤ 2 ^ (s * dim n + s)) :
    Z.det.natAbs.size ≤ detBits n s := by
  let t := s * dim n + s
  have ha : ∀ i j, |Z i j| ≤ (2 : ℤ) ^ t := by
    intro i j
    simpa using (Int.ofNat_le.mpr (hz i j))
  have he := Matrix.det_le (abv := AbsoluteValue.abs) ha
  have hb : Z.det.natAbs ≤ n.factorial * (2 ^ t) ^ n := by
    have h' : (Z.det.natAbs : ℤ) ≤ ((n.factorial * (2 ^ t) ^ n : ℕ) : ℤ) := by
      simpa [Fintype.card_fin,nsmul_eq_mul,Int.natCast_natAbs] using he
    exact_mod_cast h'
  have hc : n.factorial ≤ (2 ^ n) ^ n := (Nat.factorial_le_pow n).trans
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)
  apply Nat.size_le.mpr
  apply lt_of_le_of_lt (hb.trans (Nat.mul_le_mul_right _ hc))
  rw [← mul_pow,← pow_add,← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)

theorem scaled (T : Space n ℚ) (s : ℕ) (ht : ∀ i, EncodingSize.rational (T i) ≤ s)
    (D : Shape n) (hD : ∀ i j, ∃ k, D i j = T k) :
    ∃ a : ℤ, (a : ℚ) = (clear T : ℚ) ^ n * D.det ∧ a.natAbs.size ≤ detBits n s := by
  have he (i j) : ∃ a : ℤ, (a : ℚ) = (clear T : ℚ) * D i j ∧
      a.natAbs ≤ 2 ^ (s * dim n + s) := by
    obtain ⟨k,h⟩ := hD i j
    rw [h]
    exact clear_entry T s ht k
  choose a ha hb using he
  let Z := Matrix.of a
  refine ⟨Z.det,?_,integer_det Z s hb⟩
  have hf : (Int.castRingHom ℚ).mapMatrix Z = (clear T : ℚ) • D := by
    ext i j
    exact ha i j
  change (Int.castRingHom ℚ) Z.det = _
  rw [RingHom.map_det,hf,Matrix.det_smul,Fintype.card_fin]

end FlatnessBits.Central
