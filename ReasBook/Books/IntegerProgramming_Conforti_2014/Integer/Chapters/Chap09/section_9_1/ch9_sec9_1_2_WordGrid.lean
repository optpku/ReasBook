/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RationalGrid
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_WordQuotient

/-! Execute one word quotient per scalar in the original grid order.
The scalar table is shared across all coordinates. The count excludes
decoding, rational normalization, and list and matrix construction. -/
namespace FlatnessBits.WordGrid

def pairs (k : ℕ) : List (ℤ × ℕ) := BranchSearch.interval k ×ˢ List.range k

def eval : List (ℤ × ℕ) → Option (List ℚ × ℕ)
  | [] => some ([], 0)
  | (x, d) :: ps => do
    let (q, t) ← WordQuotient.run x ↑(d + 1)
    let (qs, u) ← eval ps
    return (q :: qs, t + u)

def charge (p : ℤ × ℕ) := WordQuotient.cost p.1 ↑(p.2 + 1)

def cost (k : ℕ) : ℕ := ((pairs k).map charge).sum

def run (n k : ℕ) : Option (List (RationalGrid.Data n) × ℕ) := do
  let (qs,t) ← eval (pairs k)
  let vs := RationalGrid.vectors qs n
  return ((RationalGrid.vectors vs n ×ˢ vs).map (fun p ↦ (Matrix.of p.1, p.2)), t)

theorem eval_spec (ps : List (ℤ × ℕ)) :
    eval ps = some (ps.map (fun p ↦ (p.1 : ℚ) / ↑(p.2 + 1)), (ps.map charge).sum) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨x,d⟩ := p
    rw [eval, WordQuotient.execution, ih]
    rfl

theorem execution (n k : ℕ) : run n k = some (RationalGrid.grid n k, cost k) := by
  rw [run, eval_spec]
  rfl

theorem pair_bound (k : ℕ) (p : ℤ × ℕ) (hp : p ∈ pairs k) :
    charge p ≤ FractionCost.limit (2 * k.size + 10) := by
  obtain ⟨x,d⟩ := p
  obtain ⟨hx,hd⟩ := List.mem_product.mp hp
  have hs := Nat.size_le_size ((BranchSearch.mem_interval k x).mp hx)
  have ht := Nat.size_le_size (show d + 1 ≤ k from List.mem_range.mp hd)
  rw [show 2 * k.size + 10 = 2 * (k.size + 2) + 6 by omega]
  apply WordQuotient.cost_le
  · change EncodingSize.rational (x : ℚ) ≤ _
    simp only [EncodingSize.rational_eq, Rat.num_intCast, Rat.den_intCast, Nat.size_one]
    omega
  · change EncodingSize.rational ((d + 1 : ℕ) : ℚ) ≤ _
    simp only [EncodingSize.rational_eq, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast,
      Nat.size_one]
    omega

theorem tight_bound (k : ℕ) :
    cost k ≤ ((2 * k + 1) * k) * FractionCost.limit (2 * k.size + 10) := by
  have aux (ps : List (ℤ × ℕ)) (hp : ∀ p ∈ ps, p ∈ pairs k) :
      (ps.map charge).sum ≤ ps.length * FractionCost.limit (2 * k.size + 10) := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm (_ * _)]
      exact Nat.add_le_add (pair_bound k p (hp p List.mem_cons_self))
        (ih (fun q hq ↦ hp q (List.mem_cons_of_mem _ hq)))
  have hl : (pairs k).length = (2 * k + 1) * k := by
    simp [pairs, List.length_product, BranchSearch.interval]
  rw [cost, ← hl]
  exact aux _ (fun _ h ↦ h)

theorem bound (k : ℕ) :
    cost k ≤ ((2 * k + 1) * k) * (2 * FractionCost.limit (2 * k.size + 14)) := by
  have hm := FractionCost.mono (show 2 * k.size + 10 ≤ 2 * k.size + 14 by omega)
  exact (tight_bound k).trans (Nat.mul_le_mul_left _ (by omega))

end FlatnessBits.WordGrid
