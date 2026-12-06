/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SweepComparison
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_5_1
import Mathlib.Tactic.Linarith

/-! The packed gcd and in-place normalization in the block DDF sweep.
The two input arrays carry a table difference and the current residual.
Cells above the caller's scratch region, including the tables, are preserved. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation.FieldRAM
open ANTLocal.Ch17.DenseBezout ANTLocal.Ch17.LongRemainder
open DistinctDegree FrobeniusTestMachine

attribute [local irreducible] run

set_option maxHeartbeats 600000 in
theorem table_gcd_run {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (code : Program) (input : Input F) (time entry n : ℕ)
    (f g giant baby : F[X]) {i j k : ℕ} (gm : g.Monic)
    (residual : g ∣ f) (sqfree : Squarefree g) (address : j=k+i)
    (giantRep : f ∣ giant-X^(Fintype.card F^j)) (babyRep : f ∣ baby-X^(Fintype.card F^i))
    (wa : width (giant-baby) ≤ n) (wg : width g ≤ n)
    (gcdSite : ∀ a < 48, code[entry+a]? =
      (denseGcdUnitProgram[a]?).map (comparisonRelocate entry (entry+48)))
    (normSite : ∀ a < 9, code[(entry+48)+a]? = (normalizePackedCode (entry+48))[a]?)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (leftWidth : (run code input time).naturals 0=n)
    (rightWidth : (run code input time).naturals 1=width g)
    (left : ∀ a<n, (run code input time).fields a=(giant-baby).coeff a)
    (right : ∀ a<width g, (run code input time).fields (n+a)=g.coeff a) :
    ∃ ticks, let s := run code input time
             let z := run code input (time+ticks)
             let h := gcd g (X^(Fintype.card F^k)-X)
             z.pc = entry+57 ∧ z.status = .running ∧ z.naturals 0 = h.natDegree+1 ∧
             (∀ a<n, z.fields a=h.coeff a) ∧ z.fieldOps ≤ s.fieldOps + (2*n+4)*(2*n)+2*n+1 ∧
             z.fieldSpace ≤ max s.fieldSpace (2*n+2) ∧
             (∀ a, 2*n+2≤a → z.fields a=s.fields a) ∧
             ∀ a, 55≤a → z.naturals a=s.naturals a := by
  let p := packedGcd (giant-baby) g
  obtain ⟨t,_,atPC,go,_,_,cost,space,regs,frame,pw,coeff,fit⟩ :=
    linkedGcdUnit_packed_rectangular code input time entry n (giant-baby) g gm.ne_zero wa wg
      gcdSite pc live leftWidth rightWidth left right
  let mid := run code input (time+t)
  let h := gcd g (X^(Fintype.card F^k)-X)
  have normalize : p≠0 ∧ p*C p.leadingCoeff⁻¹ = h := by
    have hn := packedFactor_normalizes (giant-baby+X) g gm.ne_zero
    simp only [add_sub_cancel_right] at hn
    exact ⟨hn.1, hn.2.trans (sweep_gcd_eq residual sqfree address giantRep babyRep)⟩
  have size : width p=p.natDegree+1 := by simp [width,normalize.1]
  have deg : h.natDegree=p.natDegree :=
    (congrArg natDegree normalize.2).symm.trans (natDegree_mul_leadingCoeff_self_inv p)
  change width p ≤ n at fit
  have inRange : p.natDegree < n := by omega
  have pivot : mid.fields (width p-1) = p.leadingCoeff := by
    rw [size,Nat.add_sub_cancel]
    exact (coeff _ inRange).trans coeff_natDegree
  have pivotNZ : mid.fields (width p-1) ≠ 0 := by
    rw [pivot]; exact leadingCoeff_ne_zero.mpr normalize.1
  have norm : NormalizePackedResult mid (run code input ((time+t)+normalizePackedFuel (width p))) (entry+48) (width p) := normalizePacked_executes code input (time+t) (entry+48) (width p) normSite
    atPC go pw (by omega) pivotNZ
  let v := run code input ((time+t)+normalizePackedFuel (width p))
  refine ⟨t+normalizePackedFuel (width p),?_⟩
  dsimp only
  rw [← Nat.add_assoc time]
  change v.pc=_ ∧ v.status=_ ∧ v.naturals 0=_ ∧ (∀ a<n,v.fields a=h.coeff a) ∧ _
  refine ⟨by simpa only [v,show (entry+48)+9=entry+57 by omega] using norm.pc,norm.running,?_,?_,?_,?_,?_,?_⟩
  · exact norm.width.trans (size.trans (congrArg (·+1) deg.symm))
  · intro a hi
    rw [← normalize.2, coeff_mul_C]
    by_cases lo : a<width p
    · exact (norm.scaled a lo).trans (by rw [coeff a hi,pivot])
    · have above : p.natDegree < a := by omega
      rw [norm.fields a (by omega), coeff a hi, coeff_eq_zero_of_natDegree_lt above, zero_mul]
  · have quad := Nat.mul_le_mul (show 2*width g+4≤2*n+4 by omega)
      (show width (giant-baby)+width g≤2*n by omega)
    have extra := norm.ops
    change v.fieldOps = mid.fieldOps+width p at extra
    change mid.fieldOps ≤ (run code input time).fieldOps + _ at cost
    change v.fieldOps ≤ (run code input time).fieldOps + _ + _ + _
    omega
  · exact norm.space.le.trans (max_le space (le_max_of_le_right (by omega)))
  · intro a ha
    exact (norm.fields a (by omega)).trans (frame a ha)
  · intro a ha
    exact (norm.naturals a (by omega) (by omega) (by omega)).trans (regs a (by omega))

end ANTLocal.Ch20.FastFactor
