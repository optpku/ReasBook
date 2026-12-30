/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoundingBits
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_ProjectionSize

/-! Length of the word actually delivered to the second stage. The
parameter k is the first successful level, with no claim that it is
polynomially bounded in the original input. -/
namespace FlatnessBits.GridSize
open RationalGrid ReducedSize FlatnessGeometry RoundingSearch RoundingLoop

theorem scalar_height {q : ℚ} {k : ℕ} (h : q ∈ scalars k) : height q ≤ k.size := by
  obtain ⟨⟨u,d⟩,hm,he⟩ := List.mem_map.mp h
  obtain ⟨hu,hd⟩ := List.mem_product.mp hm
  have hn := (BranchSearch.mem_interval k u).mp hu
  have hd' : d+1 ≤ k := List.mem_range.mp hd
  let v : ℤ := ↑(d+1)
  have hv : v ≠ 0 := by unfold v; positivity
  have eq : Rat.divInt u v = q := by
    rw [Rat.divInt_eq_div]
    simpa only [v,Int.cast_natCast] using he
  rw [← eq]
  apply max_le
  · apply Nat.size_le_size
    by_cases hz : u = 0
    · rw [(Rat.divInt_eq_zero hv).mpr hz]
      simp
    exact (Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd u hv) hz).trans hn
  · apply Nat.size_le_size
    have hv' : v.natAbs ≤ k := by simpa [v] using hd'
    exact le_trans (by simpa using Int.natAbs_le_of_dvd_ne_zero (Rat.den_dvd u v) hv) hv'

theorem word_bound {q : ℚ} {r : ℕ} (hq : height q ≤ r) :
    (rational q).length ≤ 4*r+3 := by
  rw [rational_length, EncodingSize.rational_eq]
  unfold height at hq
  omega

theorem row_bound {n r : ℕ} {v : Fin n → ℚ} (h : ∀ i, height (v i) ≤ r) :
    (rationals v).length ≤ n * (4*r+3) := by
  rw [rationals, flat_length]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ word_bound (h i))

def limit (n k : ℕ) : ℕ :=
  (2*n.size+1) + (2*n.size+1) +
    n * (n * (4*(height ((n : ℚ)+1) + k.size)+3)) + n * (4*k.size+3)

theorem output_bound {n k : ℕ} {p : Data n} (hp : p ∈ grid n k) :
    (system (innerMatrix p.1) p.2).length ≤ limit n k := by
  obtain ⟨⟨C,a⟩,hm,rfl⟩ := List.mem_map.mp hp
  obtain ⟨hc,ha⟩ := List.mem_product.mp hm
  have hc' (i j : Fin n) := scalar_height ((vectors_mem _ _).mp ((vectors_mem _ _).mp hc i) j)
  have ha' (j : Fin n) := scalar_height ((vectors_mem _ _).mp ha j)
  have hm' (i j : Fin n) :
      height (innerMatrix (Matrix.of C) i j) ≤ height ((n : ℚ)+1) + k.size := by
    rw [innerMatrix, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    exact (Projection.height_mul _ _).trans (Nat.add_le_add_left (hc' i j) _)
  simp only [system,List.length_append,natural_length,flat_length,limit]
  refine Nat.add_le_add (Nat.add_le_add_left ?_ _) (row_bound ha')
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ row_bound (hm' i))

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

theorem result {y : Bits} {t : ℕ} (h : RoundingBits.first (system A b) = some (y, t)) :
    ∃ k : ℕ, y.length ≤ limit n k ∧
      (∑ j ∈ Finset.range k, ((2*j+1)*j)^(n*n+n)) < t ∧
      t ≤ (∑ j ∈ Finset.range (k+1), ((2*j+1)*j)^(n*n+n)) ∧
      ∀ j < k, trial A b j = none := by
  obtain ⟨C,a,hr,_,_,_,rfl,_⟩ := RoundingBits.first_spec A b h
  unfold RoundingLoop.run at hr
  split at hr
  · rename_i hd
    obtain ⟨hi,hk⟩ := (DomainTest.check_iff A b).mp hd
    let k := level A b hi hk
    have he : loop A b hi hk 0 (Nat.zero_le _) = ((C,a),t) := Option.some.inj hr
    obtain ⟨ep,et⟩ := loop_spec A b hi hk 0 (Nat.zero_le _)
    rw [he] at ep et
    change t = _ at et
    change (C,a) = generate A b hi hk at ep
    have e : trial A b k = some (C,a) := (first A b hi hk).1.trans (congrArg some ep.symm)
    have mem : (C,a) ∈ grid n k := List.mem_of_find?_eq_some e
    refine ⟨k,output_bound mem,?_,?_,(first A b hi hk).2⟩
    · obtain ⟨es,_,_,pos⟩ := scan_spec A b (grid n k)
      have ht := pos (by rw [es.trans e]; simp)
      simp only [Finset.range_eq_Ico]
      rw [et]
      exact Nat.lt_add_of_pos_right ht
    · have hb := (scan_spec A b (grid n k)).2.1.trans_eq (grid_length n k)
      rw [Finset.sum_range_succ, Finset.range_eq_Ico]
      rw [et]
      exact Nat.add_le_add_left hb _
  · contradiction

end FlatnessBits.GridSize
