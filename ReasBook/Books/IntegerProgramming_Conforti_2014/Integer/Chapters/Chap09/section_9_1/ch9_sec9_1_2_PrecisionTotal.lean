/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrecisionVolume

/-! Input-length bound for the existing scan history. This still
allows exponentially many records. No cost is assigned to unmeasured
operations such as the host generation of those records. -/
namespace FlatnessBits.Precision
open Moment FlatnessSupport
open scoped Matrix
variable {m n : ℕ} {H : ℝ}
open Polynomial AxisCost MomentBatch Binary
attribute [local irreducible] scan

theorem visited : ∃ p : Polynomial ℕ, ∀ {r d : ℕ}
    (A : Matrix (Fin r) (Fin d) ℚ) (b : Fin r → ℚ)
    (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)),
    volume A b (level A b hi hc) ≤ 2 ^ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p,hp⟩ := stop
  obtain ⟨q,hq⟩ := records
  let u := (p + 2 + p) * (X*X + (X*X + (X+X)))
  let v := 80 * q + 41
  refine ⟨p + (u + 1 + v + 1),?_⟩
  intro r d A b hi hc
  let L := rational_linear_system_encoding_size A b
  let j := level A b hi hc
  have hd : d ≤ L := DirectionCharge.dimension A b hc
  have hr : r ≤ L := (vector_size_ge b).trans (Nat.le_add_left _ _)
  have hk : j.size ≤ p.eval L := hp A b hi hc
  have hpkt (k) (hle : k ≤ j) (c) (hm : c ∈ trials r d k) :
      (input A b [c]).length ≤ v.eval L := by
    simp only [v,eval_add,eval_ofNat,eval_mul]
    exact (packet_bound A b c.1 c.2.1 c.2.2.1 c.2.2.2).trans
      (Nat.add_le_add (Nat.mul_le_mul_left 80 (hq A b hi hc k hle c hm)) le_rfl)
  have hh : (frame (system A b)).length ≤ v.eval L := by
    obtain ⟨c,hm,_⟩ := winner A b (correct A b hi hc).1
    apply le_trans _ (hpkt j le_rfl c hm)
    rw [input,List.length_append]
    exact Nat.le_add_right _ _
  simp only [eval_add,eval_one]
  apply accumulated A b _ _ _ hk
  intro i hi'
  apply words_bound A b i (u.eval L) (v.eval L) _ hh (hpkt i hi')
  simp only [u,eval_mul,eval_add,eval_X,eval_ofNat]
  exact count_at i _ L (hi'.trans (Nat.size_le.mp hk).le) hr hd

theorem scan_total : ∃ p q : Polynomial ℕ, ∀ {r d : ℕ}
    (A : Matrix (Fin r) (Fin d) ℚ) (b : Fin r → ℚ)
    (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b)),
    let ans := solve A b hi hc
    let L := rational_linear_system_encoding_size A b
    FrameRounding.Valid A b ans.1 ∧ History A b 0 (level A b hi hc) ans.1 ans.2 ∧
    volume A b (level A b hi hc) ≤ 2 ^ p.eval L ∧
    ans.2 ≤ q.eval (2 ^ p.eval L) := by
  obtain ⟨p,hp⟩ := visited
  obtain ⟨q,hq⟩ := total
  refine ⟨p,q,?_⟩
  intro r d A b hi hc ans L
  obtain ⟨hv,hh,hb⟩ := hq A b hi hc
  have h := hp A b hi hc
  exact ⟨hv,hh,h,hb.trans (evalMono q h)⟩

end FlatnessBits.Precision
