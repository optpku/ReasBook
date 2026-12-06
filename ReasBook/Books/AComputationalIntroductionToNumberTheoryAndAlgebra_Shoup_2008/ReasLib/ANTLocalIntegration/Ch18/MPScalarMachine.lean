/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.MPScalarReconstruction
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch17.Theorem_17_3_1
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch17.Theorem_17_3_1
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_3_3_AlgorithmMP

@[expose] public section
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch17.DenseBezout ANTLocal.Ch17.InverseMachine
namespace ANTLocal.Ch18.MPScalar
variable {F : Type*} [Field F]

private def oriented (w : Rows F) : Prop :=
  let D := w.first.leftCoeff*w.second.rightCoeff - w.first.rightCoeff*w.second.leftCoeff
  D = 1 ∨ D = -1

private theorem first_orientation (f h : F[X]) : oriented (startRows f h) := by
  unfold startRows orderRows
  split <;> simp [oriented]

private theorem preserved_orientation {w : Rows F} (hw : oriented w) : oriented (advance w) := by
  unfold oriented at hw ⊢
  dsimp only at hw ⊢
  unfold advance orderRows
  split
  · rcases hw with pos | neg
    · left; dsimp [updateRow]; linear_combination pos
    · right; dsimp [updateRow]; linear_combination neg
  · rcases hw with pos | neg
    · right; dsimp [updateRow]; linear_combination -pos
    · left; dsimp [updateRow]; linear_combination -neg

private theorem second_primitive {w : Rows F} (hw : oriented w) :
    IsCoprime w.second.leftCoeff w.second.rightCoeff := by
  rcases hw with pos | neg
  · refine ⟨-w.first.rightCoeff,w.first.leftCoeff,?_⟩
    linear_combination pos
  · refine ⟨w.first.rightCoeff,-w.first.leftCoeff,?_⟩
    linear_combination -neg

private theorem first_stays_large {w : Rows F} {M : ℕ} (before : M < width w.second.remainder) :
    M < width (advance w).first.remainder := by
  unfold advance orderRows
  split <;> dsimp only <;> omega

private theorem degree_small_of_width {a : F[X]} {M : ℕ} (h : width a ≤ M) :
    a.degree < (M : WithBot ℕ) := by
  by_cases hz : a=0
  · rw [hz,degree_zero]; exact WithBot.bot_lt_coe _
  rw [width_eq hz] at h
  exact (natDegree_lt_iff_degree_lt hz).1 (by omega)

private theorem width_Xpow (M : ℕ) : width ((X : F[X])^(2*M))=2*M+1 := by
  rw [width_eq (pow_ne_zero _ X_ne_zero),natDegree_X_pow]

attribute [local irreducible] run in
/-- The physical dense EEA reaches a checkpoint whose register 1 records a
remainder shorter than M+1. At that clock its second Bézout bank contains
the scalar minimal polynomial up to a nonzero leading coefficient. All costs
are taken from that same run, including input setup and every cancellation. -/
theorem scalar_checkpoint (z : ℕ → F) {M : ℕ}
    (hn : sequenceMinpoly (F := F) z ≠ 0) (hb : (sequenceMinpoly (F := F) z).natDegree ≤ M) :
    let f : F[X] := X^(2*M)
    let h := reversedSamples M z
    let N := 2*M+1
    ∃ (clock : ℕ) (t : F[X]), let v := run modularInverseProgram (polynomialInput [] [f,h]) clock
      (v.pc=6 ∨ v.pc=78) ∧ v.status=.running ∧ v.naturals 1≤M ∧ t.natDegree≤M ∧
      t*C t.leadingCoeff⁻¹ = sequenceMinpoly (F := F) z ∧
      (∀ i<N+1, v.fields (2*N+2+(N+1)+i)=t.coeff i) ∧
      v.fieldOps ≤ 1 + (2*N)*(10*N) ∧ v.fieldSpace ≤ 2*N+2+2*(N+1) := by
  classical
  let f : F[X] := X^(2*M)
  let H := reversedSamples M z
  let I := polynomialInput [] [f,H]
  let N := 2*M+1
  have hf : f ≠ 0 := pow_ne_zero _ X_ne_zero
  have hwd : width f=N := width_Xpow M
  have hd : H.degree<f.degree := by
    rw [show f=(X : F[X])^(2*M) by rfl,degree_X_pow]
    exact ofFn_degree_lt _
  have start := inverse_ready_initial f H hf hd
  obtain ⟨initial,ready,initCharge,initRank⟩ := start
  have large : M < width (startRows f H).first.remainder := by
    have lt := width_lt_iff.mpr hd
    unfold startRows orderRows
    rw [if_pos lt.le]
    change M < width f
    rw [hwd]
    dsimp [N]; omega
  let result (time : ℕ) (bound : ℕ) := ∃ (clock : ℕ) (t : F[X]),
    let v := run modularInverseProgram I clock
    (v.pc=6 ∨ v.pc=78) ∧ v.status=.running ∧ v.naturals 1≤M ∧ t.natDegree≤M ∧
      t*C t.leadingCoeff⁻¹ = sequenceMinpoly (F := F) z ∧
      (∀ i<N+1, v.fields (2*N+2+(N+1)+i)=t.coeff i) ∧
      v.fieldOps ≤ (run modularInverseProgram I time).fieldOps+bound*(10*N) ∧
      v.fieldSpace ≤ 2*N+2+2*(N+1)
  have follow (rank time : ℕ) (w : Rows F) (hr : inverseRank w=rank)
      (hw : InverseReady f H (run modularInverseProgram I time) w)
      (orientation : oriented w) (hi : M<width w.first.remainder) : result time rank := by
    induction rank using Nat.strong_induction_on generalizing time w with
    | h rank ih =>
      let v := run modularInverseProgram I time
      by_cases done : width w.second.remainder ≤ M
      · let t := w.second.rightCoeff
        have cross : width t + width w.first.remainder ≤ N+1 := by
          rw [←hwd]; exact hw.banks.rightCross
        have td : t.natDegree ≤ M := by
          by_cases tz : t=0
          · simp [tz]
          rw [width_eq tz] at cross
          dsimp [N] at cross; omega
        have normal : t * C t.leadingCoeff⁻¹ = sequenceMinpoly (F := F) z :=
          primitive_row_recovers_minpoly z hn hb hw.law.second.symm
            (degree_small_of_width done) td (second_primitive orientation)
        refine ⟨time,t,?_,hw.banks.running,?_,td,normal,?_,by omega,?_⟩
        · rcases eq_or_ne (width w.second.remainder) 0 with h0|h0
          · right; simpa [h0] using hw.pc
          · left; simpa [h0] using hw.pc
        · exact hw.banks.divisorWidth.le.trans done
        · rw [←hwd]
          exact hw.banks.qBank
        · rw [←hwd]
          exact hw.banks.maxSpace
      · have nonzero : w.second.remainder ≠ 0 := width_pos.mp (by omega)
        obtain ⟨fuel,next,drop,charge⟩ := inverse_ready_next I f H hf time w hw nonzero
        obtain ⟨clock,t,pc,status,width',deg,normal,memory,total,space⟩ :=
          ih (inverseRank (advance w)) (by omega) (time+fuel) (advance w) rfl next
            (preserved_orientation orientation) (first_stays_large (by omega))
        refine ⟨clock,t,pc,status,width',deg,normal,memory,?_,space⟩
        have mult := Nat.mul_le_mul_right (10*N) (show inverseRank (advance w)+1 ≤ rank by omega)
        rw [Nat.add_mul,Nat.one_mul] at mult
        rw [hwd] at charge
        omega
  obtain ⟨last,t,pc,status,width',deg,normal,memory,charge,space⟩ :=
    follow _ initial _ rfl ready (first_orientation f H) large
  refine ⟨last,t,pc,status,width',deg,normal,memory,?_,space⟩
  change (run modularInverseProgram I initial).fieldOps ≤ 1 at initCharge
  rw [hwd] at initRank
  have mult := Nat.mul_le_mul_right (10*N) initRank
  change (run modularInverseProgram I last).fieldOps ≤ 1 + (2*N)*(10*N)
  omega

end ANTLocal.Ch18.MPScalar
