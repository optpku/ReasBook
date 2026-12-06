/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.TablePointers
import Mathlib.Tactic

/-! Compute the residual quotient after a table gcd, leaving the selected
factor in the low bank. The quotient is placed in the saved residual bank. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open ANTLocal.Computation.FieldRAM EDFMachine Polynomial DistinctDegree

/-- Register 66 holds the residual backup, 67 the free scratch cell, 72 the
row width, and 75 the constant one established by table navigation. -/
def tableQuotientSetup : List NatCommand :=
  [.sub 8 0 75, .constant 9 0, .add 10 66 9, .add 11 72 9, .add 12 67 9]

def tableQuotientCode (e ret : ℕ) : ANTLocal.Computation.FieldRAM.Program :=
  tableQuotientSetup.map NatCommand.emit ++ Quotient.quotientCode (e+5) ret

attribute [local irreducible] run

/-- Refine a residual by the monic degree factor just selected by the GCD.
The returned bank encodes the exact quotient and zero remainder, the divisor
is preserved, and the operation count is exactly `2 deg(h) (n-deg(h))`. -/
theorem table_quotient_run {F : Type*} [Field F] (P : ANTLocal.Computation.FieldRAM.Program)
    (x : Input F) (t e ret n U : ℕ) (g h : F[X]) (hm : h.Monic) (divides : h ∣ g)
    (fit : g.degree < (n : ℕ)) (le : h.natDegree < n) (backup : n≤U)
    (site : ∀ u < 23, P[e+u]? = (tableQuotientCode e ret)[u]?)
    (pc : (run P x t).pc=e) (live : (run P x t).status=.running)
    (width : (run P x t).naturals 0=h.natDegree+1) (row : (run P x t).naturals 72=n)
    (one : (run P x t).naturals 75=1) (source : (run P x t).naturals 66=U)
    (scratch : (run P x t).naturals 67=U+n)
    (gMem : ∀ j < n, (run P x t).fields (U+j)=g.coeff j)
    (hMem : ∀ j < n, (run P x t).fields j=h.coeff j) :
    let s := run P x t
    let z := run P x (t+5+Quotient.quotientFuel h.natDegree n)
    z.pc=ret ∧ z.status=.running ∧ z.fieldOps=s.fieldOps+2*h.natDegree*(n-h.natDegree) ∧
    z.fieldSpace≤max s.fieldSpace (U+n+1) ∧
    (∀ j < n, z.fields j=h.coeff j) ∧
    (∀ j < n-h.natDegree, z.fields (U+(h.natDegree+j))=(g /ₘ h).coeff j) ∧
    (∀ j < h.natDegree, z.fields (U+j)=0) ∧
    (∀ j, U+n < j → z.fields j=s.fields j) ∧
    z.naturals 8=h.natDegree ∧ (∀ j, 13≤j → z.naturals j=s.naturals j) := by
  have size : tableQuotientSetup.length=5 := rfl
  have left i (hi : i < tableQuotientSetup.length) : P[e+i]?=(tableQuotientSetup.map NatCommand.emit)[i]? := by
    rw [site i (by omega),tableQuotientCode,List.getElem?_append_left (by simpa using hi)]
  have right i (hi : i < 18) : P[(e+5)+i]?=(Quotient.quotientCode (e+5) ret)[i]? := by
    rw [Nat.add_assoc,site _ (by omega),tableQuotientCode,List.getElem?_append_right (by simp [size])]
    simp [size]
  let z := run P x (t+5)
  have ran := table_controls_run P x tableQuotientSetup t e left pc live
  rw [size] at ran
  obtain ⟨cp,cl,cf,co,cs⟩ := controlledState_frame tableQuotientSetup (run P x t)
  rw [←ran] at cp cl cf co cs
  have regs : Quotient.Registers z h.natDegree 0 U n (U+n) := by
    dsimp only [z]; rw [ran]
    constructor <;> simp [controlState,tableQuotientSetup,NatCommand.apply,NatCommand.effect,
      width,row,one,source,scratch]
  let cap := max (run P x t).fieldSpace (U+n+1)
  have caps : Quotient.Limits h.natDegree 0 U n (U+n) cap := by
    have room : U+n+1≤cap := le_max_right _ _
    exact ⟨by omega,by omega,by omega,Or.inr (by omega),Or.inr le_rfl⟩
  have result := Quotient.division_correct (time:=t+5) g h hm rfl fit le.le right regs caps
    (cp.trans (by rw [pc,size])) (cl.trans live) (cs.le.trans (le_max_left _ _))
    (fun i hi => (congrFun cf _).trans (gMem i hi))
    (fun i hi => by simpa only [Nat.zero_add] using (congrFun cf i).trans (hMem i (by omega)))
  dsimp only
  refine ⟨result.pc,result.live,?_,result.fieldSpace,?_,result.quotient,
    result.exact_remainder hm divides,?_,(result.naturals 8 le_rfl).trans regs.degree,?_⟩
  · rw [result.fieldOps,co]
  · intro i hi
    exact (result.fields i (by omega) (Or.inl (by omega))).trans ((congrFun cf i).trans (hMem i hi))
  · intro i hi
    exact (result.fields i (by omega) (Or.inr (by omega))).trans (congrFun cf i)
  · intro i hi
    rw [result.naturals i (by omega),ran]
    simp [controlState,tableQuotientSetup,NatCommand.apply,NatCommand.effect,
      Function.update_of_ne (show i≠8 by omega), Function.update_of_ne (show i≠9 by omega),
      Function.update_of_ne (show i≠10 by omega), Function.update_of_ne (show i≠11 by omega),
      Function.update_of_ne (show i≠12 by omega)]

end ANTLocal.Ch20.FastFactor
