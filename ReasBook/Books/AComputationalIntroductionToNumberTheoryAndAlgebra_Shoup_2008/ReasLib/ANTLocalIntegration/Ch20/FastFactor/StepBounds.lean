/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.TableSweep
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.TableStep
import Mathlib.Tactic

/-! Charge and storage bounds for the physical steps of a DDF sweep. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor

/-- The real per-step operation bound, aggregated over at most `d` tested
positive degrees with row width `d+1`, fits the cubic budget. -/
theorem table_steps_cost {d tests : ℕ} (pos : 0<d) (count : tests≤d) :
    let n := d+1
    tests*((2*n+4)*(2*n)+3*n+1+2*n*n) ≤ 72*d^3 := by
  dsimp
  have w : (d+1)*(d+1)≤(2*d)*(2*d) := Nat.mul_le_mul (by omega) (by omega)
  have square : d+1≤(d+1)*(d+1) := by nlinarith
  have single : (2*(d+1)+4)*(2*(d+1))+3*(d+1)+1+2*(d+1)*(d+1) ≤ 72*d^2 := by
    nlinarith
  calc
    _ ≤ d*(72*d^2) := Nat.mul_le_mul count single
    _ = _ := by ring

/-- A contiguous layout places the backup after the two GCD banks and both
Frobenius tables above the quotient scratch cell. Every selected row fits
within `20 d (sqrt d + 1)` cells. The initial high-water mark is retained. -/
theorem table_step_workspace {d k : ℕ} (pos : 0<d) (hk : 0<k) (within : k≤d) (initial : ℕ) :
    let n := d+1
    let m := Nat.sqrt d+2
    let U := 2*n+2
    let A := U+n+1
    let B := A+(m-1)*n
    max (max (max initial
      (max (A+(giantIndex m k-1)*n+n) (B+babyIndex m k*n+n))) (2*n+2)) (U+n+1) ≤
      max initial (20*d*(Nat.sqrt d+1)) := by
  let n := d+1
  let m := Nat.sqrt d+2
  let U := 2*n+2
  let A := U+n+1
  let B := A+(m-1)*n
  let cap := B+m*n
  obtain ⟨mp,md,len⟩ := sqrt_table_length d
  have ⟨jpos,jlt,ilt,_⟩ := sweep_indices mp hk (within.trans md)
  change 0 < giantIndex m k at jpos
  change giantIndex m k < m at jlt
  change babyIndex m k < m at ilt
  have gbound : (giantIndex m k-1)*n+n ≤ (m-1)*n := by
    rw [←Nat.succ_mul]; exact Nat.mul_le_mul_right n (by omega)
  have bbound : babyIndex m k*n+n ≤ m*n := by
    rw [←Nat.succ_mul]; exact Nat.mul_le_mul_right n (by omega)
  have maxG : A+(giantIndex m k-1)*n+n≤cap := by dsimp only [cap,B];omega
  have maxB : B+babyIndex m k*n+n≤cap := by dsimp only [cap];omega
  have upper : cap ≤ 20*d*(Nat.sqrt d+1) := by
    have scan : m*n ≤ (2*(Nat.sqrt d+1))*(2*d) := Nat.mul_le_mul len (by dsimp [n]; omega)
    have prev : (m-1)*n ≤ m*n := Nat.mul_le_mul_right n (Nat.sub_le ..)
    have unit : d ≤ d*(Nat.sqrt d+1) := by nlinarith
    dsimp only [cap,B,A,U,n] at *
    nlinarith
  have us : U+n+1≤cap := by dsimp [cap,B,A]; omega
  change max (max (max initial (max _ _)) (2*n+2)) (U+n+1) ≤ _
  have us' : 2*n+2≤cap := (show 2*n+2≤U+n+1 by dsimp [U];omega).trans us
  exact max_le (max_le (max_le (le_max_left _ _) ((max_le maxG maxB).trans (upper.trans (le_max_right _ _))))
    (us'.trans (upper.trans (le_max_right _ _)))) (us.trans (upper.trans (le_max_right _ _)))

end ANTLocal.Ch20.FastFactor
