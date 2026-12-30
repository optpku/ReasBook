/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrecisionRecords

/-! Bounds on records actually visited, including rejected trials, and
on the actual output. The replay of the winning record is distinct from
the cumulative time spent by the search. -/
namespace FlatnessBits.Precision
open Moment FlatnessSupport
open scoped Matrix
variable {m n : ℕ} {H : ℝ}
open Polynomial AxisCost MomentBatch Binary
attribute [local irreducible] scan MomentCode.routine
variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem winner {j k t : ℕ} {y : Bits} (h : History A b j k y t) :
    ∃ c ∈ trials m n k, good A b c = true ∧ y = value c := by
  induction h with
  | next _ _ ih => exact ih
  | @last k y t ht hy =>
    obtain ⟨u,hu,_⟩ := exact_steps (scanned A b (trials m n k))
    have e : y = output A b (trials m n k) :=
      (Prod.mk.inj (Option.some.inj (ht.1.symm.trans hu.1))).1
    unfold output at e
    cases he : (trials m n k).filter (good A b) with
    | nil =>
      rw [he] at e
      exact (hy e).elim
    | cons c cs =>
      have hm : c ∈ (trials m n k).filter (good A b) := by rw [he]; simp
      rw [he] at e
      exact ⟨c,(List.mem_filter.mp hm).1,(List.mem_filter.mp hm).2,e⟩

theorem each_check : ∃ p : Polynomial ℕ, ∀ {r d : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ)
    (hi : (interior (rational_matrix_polyhedron U v)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron U v)),
    ∀ k ≤ level U v hi hc, ∀ c ∈ trials r d k,
    let x := MomentCode.tape U v c.1 c.2.1 c.2.2.1 c.2.2.2
    ∃ t, Trace MomentCode.routine x [good U v c] t ∧
      x.length + t ≤ p.eval (rational_linear_system_encoding_size U v) := by
  obtain ⟨p,hp⟩ := records
  obtain ⟨q,hq⟩ := MomentCode.measured
  refine ⟨q.comp p,?_⟩
  intro r d U v hi hc k hk c hm x
  obtain ⟨t,ht,hb,_⟩ := hq U v c.1 c.2.1 c.2.2.1 c.2.2.2
  rw [eval_comp]
  exact ⟨t,ht,hb.trans (evalMono q (hp U v hi hc k hk c hm))⟩

theorem delivered : ∃ p : Polynomial ℕ, ∀ {r d : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ)
    (hi : (interior (rational_matrix_polyhedron U v)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron U v)),
    let y := (solve U v hi hc).1
    let budget := p.eval (rational_linear_system_encoding_size U v)
    FrameRounding.Valid U v y ∧ y.length ≤ budget ∧
    ∃ c ∈ trials r d (level U v hi hc), good U v c = true ∧
      ∃ t, Trace scan (input U v [c]) y t ∧ (input U v [c]).length + t ≤ budget := by
  obtain ⟨p,hp⟩ := records
  obtain ⟨q,hq⟩ := scan.polynomial
  refine ⟨(X + q).comp (80 * p + 41),?_⟩
  intro r d U v hi hc y budget
  obtain ⟨hh,hv⟩ := correct U v hi hc
  obtain ⟨c,hm,hg,he⟩ := winner U v hh
  have hl : (input U v [c]).length ≤ (80 * p + 41).eval
      (rational_linear_system_encoding_size U v) := by
    simp only [eval_mul,eval_add,eval_ofNat]
    exact (packet_bound U v c.1 c.2.1 c.2.2.1 c.2.2.2).trans
      (Nat.add_le_add (Nat.mul_le_mul_left 80 (hp U v hi hc _ le_rfl c hm)) le_rfl)
  have ho : output U v [c] = y := by simp [output,hg,y,he]
  obtain ⟨t,ht,hf⟩ := exact_steps (scanned U v [c])
  rw [ho] at ht
  have hb : (input U v [c]).length + t ≤ budget := by
    unfold budget
    rw [eval_comp]
    apply le_trans _ (evalMono (X + q) hl)
    rw [eval_add,eval_X,hq]
    exact Nat.add_le_add le_rfl hf
  exact ⟨hv,ht.2.1.le.trans ((Nat.le_add_left _ _).trans hb),c,hm,hg,t,ht,hb⟩

end FlatnessBits.Precision
