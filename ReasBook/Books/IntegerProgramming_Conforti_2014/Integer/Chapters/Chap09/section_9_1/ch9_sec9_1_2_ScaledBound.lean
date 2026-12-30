/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ScaledLoop
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_GridVolume

/-! Amortize all generated scalar lists against the actual prefix count.
The bound below deliberately retains the number of candidates tested. -/
namespace FlatnessBits.ScaledBound
open RationalGrid RoundingSearch ScaledLoop Polynomial
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
variable (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hk : IsCompact (rational_matrix_polyhedron A b))

def attempts := (RoundingLoop.loop A b hi hk 0 (Nat.zero_le _)).2
def total := ∑ j ∈ Finset.range (level A b hi hk + 1), ticks A b j

theorem examined :
    (∑ j ∈ Finset.range (level A b hi hk + 1), count A b j) = attempts A b hi hk := by
  rw [Finset.range_eq_Ico]
  exact count_spec _ _ _ _ _ _

theorem previous :
    (∑ j ∈ Finset.range (level A b hi hk), ((2*j+1)*j)^(n*n+n)) < attempts A b hi hk := by
  have hs := RoundingLoop.scan_spec A b (grid n (level A b hi hk))
  have hh := hs.2.2.2 (by rw [hs.1.trans (first A b hi hk).1]; simp)
  rw [attempts,(RoundingLoop.loop_spec A b hi hk 0 (Nat.zero_le _)).2,Finset.range_eq_Ico]
  exact Nat.lt_add_of_pos_right hh

theorem scalar_sum :
    (∑ j ∈ Finset.range (level A b hi hk + 1), WordGrid.cost j) ≤
      (1 + 6^(n*n+n)) * attempts A b hi hk *
        FractionCost.limit (2*(attempts A b hi hk).size+10) := by
  let c := attempts A b hi hk
  have h := previous A b hi hk
  have hv := (GridVolume.generated A b hi hk c (by simpa only [grid_length] using h)).2
  simp only [scalars_length] at hv
  have hl := DetSearchCost.level_le_count _ _ _ h
  refine le_trans ?_ (Nat.mul_le_mul_right _ hv)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ (WordGrid.tight_bound j).trans ?_
  have hjc := Nat.size_le_size ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hl)
  exact Nat.mul_le_mul_left _ (FractionCost.mono (by omega))

noncomputable def arg (d : ℕ) : Polynomial ℕ :=
  C d + X + (C d * (C d * (2*X+1)) + C d * (2*X+1))

theorem charge_size {j : ℕ} {x : Data n} (hj : j ≤ level A b hi hk) (hx : x ∈ grid n j) :
    WordSandwich.size A b x.1 x.2 ≤
      (arg n).eval ((system A b).length + (attempts A b hi hk).size) := by
  have hs := Nat.size_le_size (DetSearchCost.level_le_count _ _ _ (previous A b hi hk))
  have hc := DetSearchCost.capacity_bound hx hj
  have h := (size_bounds A b).1
  simp only [arg,eval_add,eval_C,eval_X,eval_mul,eval_one,eval_ofNat]
  unfold WordSandwich.size
  refine Nat.add_le_add (Nat.add_le_add_left (by omega) _) (hc.trans ?_)
  unfold DetSearchCost.capacity
  gcongr <;> omega

theorem polynomial (d : ℕ) : ∃ p : Polynomial ℕ, ∀ {r : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ)
    (h : (interior (rational_matrix_polyhedron U v)).Nonempty)
    (g : IsCompact (rational_matrix_polyhedron U v)),
    total U v h g ≤ attempts U v h g * p.eval ((system U v).length + (attempts U v h g).size) := by
  obtain ⟨q,hq⟩ := ScaledScan.polynomial d
  refine ⟨C (1 + 6^(d*d+d)) * WordPolynomial.limit (2*X+10) + q.comp (arg d),?_⟩
  intro r U v h g
  let c := attempts U v h g
  let s := (system U v).length + c.size
  simp only [total,ticks,Finset.sum_add_distrib,eval_add,eval_mul,eval_C,eval_comp,
    WordPolynomial.limit_eval,eval_ofNat,eval_X]
  rw [Nat.mul_add]
  refine Nat.add_le_add ?_ ?_
  · apply (scalar_sum U v h g).trans
    rw [Nat.mul_comm (1 + _),Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (FractionCost.mono (by omega)))
  · have he := examined U v h g
    calc
      _ ≤ ∑ j ∈ Finset.range (level U v h g + 1), count U v j * q.eval ((arg d).eval s) := by
        refine Finset.sum_le_sum fun j hj ↦ ScaledScan.prefix_bound _ _ _ _ ?_
        intro x hx
        exact (hq U v x).trans (evalMono _ (charge_size U v h g
          (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hx))
      _ = _ := by rw [← Finset.sum_mul,he]

end FlatnessBits.ScaledBound
