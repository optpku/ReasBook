/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ExactRounding
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Search

/-! A finite grid for witness extraction. The level controls the absolute
numerator and positive denominator of every coordinate. Grid size counts
entries, including repetitions. It is not a bit complexity bound. -/
namespace FlatnessBits.RationalGrid
open Filter Columns
variable {n : ℕ} {α : Type}

def vectors (xs : List α) (n : ℕ) : List (Fin n → α) :=
  (VertexTest.tuples xs.length n).map fun r i ↦ xs.get (r i)

theorem vectors_length (xs : List α) (n : ℕ) :
    (vectors xs n).length = xs.length ^ n := by
  rw [vectors, List.length_map, VertexTest.tuples_length]

theorem vectors_mem (xs : List α) (v : Fin n → α) :
    v ∈ vectors xs n ↔ ∀ i, v i ∈ xs := by
  rw [vectors, List.mem_map]
  constructor
  · rintro ⟨r,_,rfl⟩ i
    exact List.get_mem _ _
  · intro h
    have hm : ∀ i, ∃ j : Fin xs.length, xs.get j = v i :=
      fun i ↦ List.mem_iff_get.mp (h i)
    choose r hr using hm
    exact ⟨r, VertexTest.tuples_mem r, funext hr⟩

def scalars (k : ℕ) : List ℚ :=
  (BranchSearch.interval k ×ˢ List.range k).map fun p ↦ (p.1 : ℚ) / ↑(p.2 + 1)

theorem scalars_length (k : ℕ) : (scalars k).length = (2*k+1)*k := by
  simp [scalars, List.length_product, BranchSearch.interval]

theorem scalar_mem (q : ℚ) : ∀ᶠ k : ℕ in atTop, q ∈ scalars k := by
  filter_upwards [eventually_ge_atTop q.num.natAbs, eventually_ge_atTop q.den] with k hn hd
  have hp := q.den_pos
  refine List.mem_map.mpr ⟨(q.num,q.den-1), List.mem_product.mpr
    ⟨(BranchSearch.mem_interval k _).mpr hn, List.mem_range.mpr (by omega)⟩,?_⟩
  change (q.num : ℚ) / ↑(q.den-1+1) = q
  rw [Nat.sub_add_cancel hp, Rat.num_div_den]

abbrev Data (n : ℕ) := Shape n × (Fin n → ℚ)

def grid (n k : ℕ) : List (Data n) :=
  let vs := vectors (scalars k) n
  (vectors vs n ×ˢ vs).map fun p ↦ (Matrix.of p.1, p.2)

theorem grid_length (n k : ℕ) :
    (grid n k).length = ((2*k+1)*k) ^ (n*n+n) := by
  simp only [grid, List.length_map, List.length_product, vectors_length, scalars_length,
    pow_add, pow_mul]

theorem grid_mem (C : Shape n) (a : Fin n → ℚ) :
    ∀ᶠ k : ℕ in atTop, (C,a) ∈ grid n k := by
  have hC : ∀ᶠ k : ℕ in atTop, ∀ i j, C i j ∈ scalars k :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ scalar_mem (C i j)
  have ha : ∀ᶠ k : ℕ in atTop, ∀ i, a i ∈ scalars k :=
    eventually_all.mpr fun i ↦ scalar_mem (a i)
  filter_upwards [hC,ha] with k hc hq
  refine List.mem_map.mpr ⟨(Matrix.of.symm C,a), List.mem_product.mpr ⟨?_,?_⟩,?_⟩
  · exact (vectors_mem _ _).mpr fun i ↦ (vectors_mem _ _).mpr (hc i)
  · exact (vectors_mem _ _).mpr hq
  · simp

end FlatnessBits.RationalGrid
