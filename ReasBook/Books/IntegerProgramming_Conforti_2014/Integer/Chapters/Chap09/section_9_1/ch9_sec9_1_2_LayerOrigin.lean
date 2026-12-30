/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerCharge

/-! The extra cost of making the translation (9.9) use actual signed
input and output is linear in the sum of the operand widths. -/
namespace FlatnessBits.LayerOrigin
open Binary BranchSearch LayerCharge
variable {n : ℕ} (c : Cut n) (j : ℤ)

def quotient := j / coefficientGcd c.d

def digits := ∑ i, PairPadding.width (quotient c j) (c.T i 0)
def extra := ∑ i, overhead (quotient c j) (c.T i 0)
def charge (gcdSteps : ℕ) :=
  gcdSteps + ReducedQuotient.cost j (coefficientGcd c.d) +
    ∑ i, ticks (quotient c j) (c.T i 0)

theorem bounds :
    38*digits c j+37*(n+1) ≤ extra c j ∧ extra c j ≤ 55*digits c j+31*(n+1) := by
  have ha := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    (linear_overhead (quotient c j) (c.T i 0)).1
  have hb := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    (linear_overhead (quotient c j) (c.T i 0)).2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at ha hb
  rw [Nat.mul_comm 37,Nat.mul_comm 31]
  exact ⟨ha,hb⟩

theorem execution (hd : coefficientGcd c.d ∣ j) {g : ℕ}
    (hg : RowGcd.run c.d = some ((coefficientGcd c.d).natAbs, g)) :
    LayerProduct.origin c j = some (c.origin j,charge c j g) := by
  have he : ((coefficientGcd c.d).natAbs : ℚ) = (coefficientGcd c.d : ℚ) := by
    rw [← Int.cast_natCast, OriginWords.sign]
  have hq := ReducedQuotient.execution j (coefficientGcd c.d)
  rw [← Rat.intCast_div _ _ hd] at hq
  have hv := FractionValue.tabulate_spec (n+1)
    (fun i ↦ LayerProduct.product (quotient c j) (c.T i 0)) (c.origin j)
    (fun i ↦ ticks (quotient c j) (c.T i 0))
    (fun i ↦ product_exact _ _)
  unfold quotient at hv
  simp only [LayerProduct.origin,hg,Option.bind_eq_bind,Option.bind_some,he,hq,
    Rat.num_intCast,hv,Option.pure_def,charge,quotient]

theorem steps (hd : coefficientGcd c.d ∣ j) {g : ℕ}
    (hg : RowGcd.run c.d = some ((coefficientGcd c.d).natAbs, g)) :
    LayerProduct.origin c j = LayerFeed.pay (extra c j) (OriginWords.run c j) := by
  rw [execution c j hd hg,OriginWords.execution c j hd hg]
  have hw (x y : ℤ) : OriginWords.width x y = PairPadding.width x y := by
    simp only [OriginWords.width, EncodingSize.integer_eq, PairPadding.width]; omega
  simp only [charge,ticks,Finset.sum_add_distrib,LayerFeed.pay,Option.map_some,hw,
    quotient,extra]
  congr 2
  omega

end FlatnessBits.LayerOrigin
