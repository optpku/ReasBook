/-
Authors: Yankun Wang
-/

import ErdosStrausCongruences_Lopez_2024.Work.TypeIIEgyptian
import Mathlib.Tactic.Linarith

namespace ESExperiment

/-- The converse polynomial parameterization is recovered from the actual
Type II equation by dividing the two reduced denominators by their gcd.
No external parameterization theorem is assumed. -/
theorem hasTypeII_implies_inR {p : ℕ} (hmod : p % 4 = 1)
    (hII : HasTypeII p) : InR p := by
  have hp : 0 < p := by omega
  obtain ⟨x, r, s, hx, hr, hs, hcop, he⟩ :=
    (TypeIIEgyptianBridge.hasTypeII_iff_equation hp).mp hII
  have hpos : 0 < x * (r + s) := Nat.mul_pos hx (by omega)
  have hgt : p * (r * s) < (4 * x) * (r * s) := by omega
  have hpx : p < 4 * x := Nat.lt_of_mul_lt_mul_right hgt
  let W := 4 * x - p
  have hW : 0 < W := by dsimp [W]; omega
  have hWplus : W + p = 4 * x := by dsimp [W]; omega
  have hWrs : W * (r * s) = x * (r + s) := by
    rw [← hWplus, Nat.add_mul] at he
    omega
  obtain ⟨g, A, B, hg, hAB, hrA, hsB⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left s hr)
  have hA : 0 < A := Nat.pos_of_dvd_of_pos ⟨g, hrA⟩ hr
  have hB : 0 < B := Nat.pos_of_dvd_of_pos ⟨g, hsB⟩ hs
  have hfactor : g * (W * g * A * B) = g * (x * (A + B)) := by
    calc
      g * (W * g * A * B) = W * (r * s) := by rw [hrA, hsB]; ring
      _ = x * (r + s) := hWrs
      _ = g * (x * (A + B)) := by rw [hrA, hsB]; ring
  have hred : W * g * A * B = x * (A + B) := Nat.eq_of_mul_eq_mul_left hg hfactor
  have hAsum : Nat.Coprime A (A + B) := Nat.coprime_self_add_right.mpr hAB
  have hBsum : Nat.Coprime B (A + B) := Nat.coprime_add_self_right.mpr hAB.symm
  have hABsum : Nat.Coprime (A * B) (A + B) := hAsum.mul_left hBsum
  have hdivAB : A * B ∣ x * (A + B) := by
    rw [← hred]
    exact ⟨W * g, by ring⟩
  obtain ⟨D, hxD⟩ := hABsum.dvd_of_dvd_mul_right hdivAB
  have hD : 0 < D := Nat.pos_of_dvd_of_pos ⟨A * B, by rw [hxD]; ring⟩ hx
  have hfactorAB : (A * B) * (W * g) = (A * B) * (D * (A + B)) := by
    calc
      (A * B) * (W * g) = W * g * A * B := by ring
      _ = x * (A + B) := hred
      _ = (A * B) * (D * (A + B)) := by rw [hxD]; ring
  have hWg : W * g = D * (A + B) :=
    Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hA hB) hfactorAB
  have hWx : Nat.Coprime W x := by
    change Nat.gcd (4 * x - p) x = 1
    rw [Nat.gcd_sub_left_left_of_dvd x (Nat.le_of_lt hpx) (Nat.dvd_mul_left x 4)]
    exact hcop
  have hDx : D ∣ x := ⟨A * B, by rw [hxD]; ring⟩
  have hWD : Nat.Coprime W D := hWx.coprime_dvd_right hDx
  have hsum : W ∣ A + B := hWD.dvd_of_dvd_mul_left ⟨g, hWg.symm⟩
  obtain ⟨C, hsumC⟩ := hsum
  have hW4 : W % 4 = 3 := by omega
  let t := W / 4
  have hWt : W = 3 + 4 * t := by dsimp [t]; omega
  have hWplusI : (W : ℤ) + (p : ℤ) = 4 * (x : ℤ) := by exact_mod_cast hWplus
  have hxDI : (x : ℤ) = (A : ℤ) * B * D := by
    exact_mod_cast hxD
  have hsumCI : (A : ℤ) + B = (W : ℤ) * C := by exact_mod_cast hsumC
  have hWtI : (W : ℤ) = 3 + 4 * (t : ℤ) := by exact_mod_cast hWt
  refine ⟨A, D, t, C, ?_⟩
  dsimp [R]
  rw [← hWtI]
  calc
    (p : ℤ) = 4 * (x : ℤ) - W := by omega
    _ = 4 * ((A : ℤ) * B * D) - W := by rw [hxDI]
    _ = 4 * (A : ℤ) * D * ((W : ℤ) * C - A) - W := by rw [← hsumCI]; ring
    _ = (4 * (A : ℤ) * D * C - 1) * W - 4 * (A : ℤ) ^ 2 * D := by ring

end ESExperiment
