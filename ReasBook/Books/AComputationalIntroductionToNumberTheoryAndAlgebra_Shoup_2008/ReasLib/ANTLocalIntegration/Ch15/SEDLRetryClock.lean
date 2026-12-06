/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLWordDensity
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFRejectionTime
import Mathlib.Tactic

/-! A physical retry costs its actual bit-clock time. Substituting the two
acceptance gates gives the textbook inverse smoothness density in that time
bound before the next row or the final elimination. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEDLSampler
open ANTLocal.SmoothRelations ANTLocal.RandomIntRAM SEFCheckpoints
open scoped ENNReal
attribute [local instance] Classical.propDecidable

theorem surviving_mass {X : Type*} (p : PMF X) (A : Set X) :
    1-rejectMass p A=p.toOuterMeasure A := by
  have comp := complementary_mass p A
  have fin : rejectMass p A ≠ ⊤ := by intro h; rw [h,add_top] at comp; exact ENNReal.top_ne_one comp
  rw [←comp,ENNReal.add_sub_cancel_right fin,PMF.toOuterMeasure_apply]
  unfold acceptMass acceptedMean mean
  apply tsum_congr
  intro x; by_cases h : x∈A <;> simp [h]

/-- A certified retry from the physical sampler's entry to the next row
costs at most sixteen trial budgets per unit of smoothness density. -/
theorem word_retry_time {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (γ α : (ZMod p)ˣ) (y : ℕ) (hq : q∣p-1) (hqs : ¬q^2∣p-1)
    (hγ : orderOf γ=q) (hα : α∈Subgroup.zpowers γ)
    (P : Program) (no : NoOracle P) (Ready : State→Prop) (L H : ℝ≥0∞)
    (certify : ∀ s, Ready s → Attempt P (PMF.uniformOfFintype (Words q.size p.size)) s)
    (retry : ∀ s (hs : Ready s) x, ¬GoodWord (q:=q) γ α y x → Ready ((certify s hs).finish x))
    (ticks : ∀ s (hs : Ready s) x, clockValue ((certify s hs).finish x) ≤ clockValue s+L)
    (boundary : ∀ s (hs : Ready s) x, GoodWord (q:=q) γ α y x →
      potential P clockValue ((certify s hs).finish x) ≤ clockValue ((certify s hs).finish x)+H) :
    ∀ s, Ready s → potential P clockValue s ≤ clockValue s+16*L/smoothDensity (p-1) y+H := by
  let words := PMF.uniformOfFintype (Words q.size p.size)
  let A : Set (Words q.size p.size) := {x | GoodWord (q:=q) γ α y x}
  let a := words.toOuterMeasure A
  let d := smoothDensity (p-1) y
  have lower : d ≤ 16*a := word_density_lower γ α y hq hqs hγ hα
  have inv : a⁻¹ ≤ 16*d⁻¹ := by
    have h := ENNReal.inv_le_inv.mpr lower
    rw [ENNReal.mul_inv (Or.inl (by norm_num : (16:ℝ≥0∞)≠0)) (Or.inl (by norm_num : (16:ℝ≥0∞)≠⊤))] at h
    calc
      _ = 16*((16:ℝ≥0∞)⁻¹*a⁻¹) := by rw [←mul_assoc,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_mul]
      _ ≤ _ := by gcongr
  have cost : L/a ≤ 16*L/d := by
    simp only [div_eq_mul_inv]
    calc _ ≤ L*(16*d⁻¹) := by gcongr
         _ = _ := by ac_rfl
  intro s hs
  have run := rejection_time P no words A Ready L H certify retry ticks boundary s hs
  rw [surviving_mass] at run
  exact run.trans (add_le_add (add_le_add le_rfl cost) le_rfl)

end ANTLocal.Ch15.SEDLSampler
end
