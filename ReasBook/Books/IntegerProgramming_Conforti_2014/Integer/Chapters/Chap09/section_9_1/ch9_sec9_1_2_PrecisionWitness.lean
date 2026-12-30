/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrecisionAccept

/-! No prior bounds on the determinant, center, support or weights are
required. The common precision is determined entirely by the input. -/
namespace FlatnessBits.Precision
open Moment FlatnessSupport
open scoped Matrix
variable {m n : ℕ} {H : ℝ}
open Columns
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem witness (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)) :
    ∃ (D : Shape n) (a : Fin n → ℚ) (v : Fin m → ℚ),
      IsUnit D.det ∧ accepts v A b D⁻¹ D a = true ∧
      (∀ i j, EncodingSize.rational (D i j) ≤ limit A b) ∧
      (∀ i, EncodingSize.rational (a i) ≤ limit A b) ∧
      (∀ i, EncodingSize.rational (v i) ≤ limit A b) := by
  let K := cap A b
  let R := A.map (Rat.castHom ℝ)
  let d := fun i => (b i : ℝ)
  have hK : 1 ≤ K := by unfold K; linarith [two A b]
  have hK6 : K ≤ K ^ 6 := by simpa using rise A b 1 6 (by decide)
  have hn : (n : ℝ) + 2 ≤ K := (dims A b).2
  obtain ⟨B,c,w,hd,hu,hw,hm,he⟩ := real_data A b hi hc
  let s := d - R *ᵥ c
  have hl := slack A b hi hc B c w hd hw hu hm he
  obtain ⟨z,hz,hb,hcost⟩ := trim R B s w hK (by linarith) hw hm he hl
  obtain ⟨hc',hB,hs⟩ := body A b hc B c hu
  let D : Shape n := Matrix.of fun i j => down (places A b) ((1 - shrink n) * B i j)
  let a := fun i => down (places A b) (c i)
  let v := fun i => down (places A b) (z i)
  have qD (i j) := dyadic A b _ ((hB i j).trans (rise A b 2 6 (by decide)))
  have qa (i) := dyadic A b _ ((hc' i).trans hK6)
  have hb' (i) := (hb i).trans (rise A b 5 6 (by decide))
  have qv (i) := dyadic A b _ (hb' i)
  have hv (i) : 0 ≤ v i := down_pos _ _ (hz i)
  have hh := fit (hK.trans hK6) ((dims A b).1.trans hK6) (by linarith : (n : ℝ) + 1 ≤ K ^ 6)
    R d B (D.map (Rat.castHom ℝ)) c (fun i => (a i : ℝ)) z (fun i => (v i : ℝ))
    (fun i j => ((inputs A b).1 i j).trans hK6) hb' (fun i j => (qD i j).1)
    (fun i => (qa i).1) (fun i => (qv i).1) (fun i => Rat.cast_nonneg.mpr (hv i))
    (fun i => (hs i).trans (rise A b 3 6 (by decide)))
    (fun i h => (hl i h).trans (mul_le_mul_of_nonneg_right (rise A b 2 6 (by decide))
      ((euclideanNorm_nonneg _).trans (hu i)))) hu hcost
  obtain ⟨h1,h2⟩ := accept A b D a v hv hh
  exact ⟨D,a,v,h1,h2,fun i j => (qD i j).2,fun i => (qa i).2,fun i => (qv i).2⟩

end FlatnessBits.Precision
