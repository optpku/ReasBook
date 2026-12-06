/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.TableGcd
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.TableDifference
import Mathlib.Tactic

/-! Executable selector for a DDF sweep step with the Frobenius tables
stored above the two gcd banks. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation.FieldRAM
open ANTLocal.Ch17.DenseBezout ANTLocal.Ch17.LongRemainder
open DistinctDegree FrobeniusTestMachine

/-- Difference, packed Euclid, then in-place normalization. All control
addresses are relocated to the caller's entry address. -/
def tableSelectorCode (e : ℕ) : Program := tableDifferenceCode e ++
  (denseGcdUnitProgram.take 48).map (comparisonRelocate (e+6) ((e+6)+48)) ++
  normalizePackedCode ((e+6)+48)

theorem tableSelectorCode_length (e : ℕ) : (tableSelectorCode e).length=63 := rfl

attribute [local irreducible] run

/-- Read the selected giant and baby rows, physically run the difference and
normalized GCD, and retain every table record in the high field bank. -/
theorem table_selector_run {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : Program) (x : Input F) (t e n a b : ℕ) (f g giant baby : F[X]) {i j k : ℕ}
    (gm : g.Monic) (residual : g ∣ f) (sqfree : Squarefree g) (addr : j=k+i)
    (gr : f ∣ giant-X^(Fintype.card F^j)) (br : f ∣ baby-X^(Fintype.card F^i))
    (wa : width (giant-baby) ≤ n) (wg : width g ≤ n)
    (site : ∀ u < 63, P[e+u]? = (tableSelectorCode e)[u]?)
    (pc : (run P x t).pc=e) (live : (run P x t).status=.running)
    (zero : (run P x t).naturals 71=0) (count : (run P x t).naturals 72=n)
    (left : (run P x t).naturals 73=a) (right : (run P x t).naturals 74=b)
    (one : (run P x t).naturals 75=1)
    (width0 : (run P x t).naturals 0=n) (width1 : (run P x t).naturals 1=width g)
    (giantCells : ∀ l < n, (run P x t).fields (a+l)=giant.coeff l)
    (babyCells : ∀ l < n, (run P x t).fields (b+l)=baby.coeff l)
    (gCells : ∀ l < width g, (run P x t).fields (n+l)=g.coeff l) :
    ∃ ticks, let s := run P x t
             let z := run P x (t+ticks)
             let h := gcd g (X^(Fintype.card F^k)-X)
             z.pc = e+63 ∧ z.status = .running ∧ z.naturals 0=h.natDegree+1 ∧
             (∀ l < n, z.fields l=h.coeff l) ∧
             z.fieldOps ≤ s.fieldOps+(2*n+4)*(2*n)+3*n+1 ∧
             z.fieldSpace ≤ max (max s.fieldSpace (max (a+n) (b+n))) (2*n+2) ∧
             (∀ l, 2*n+2≤l → z.fields l=s.fields l) ∧
             ∀ l, 55≤l → l≠71 → l≠76 → l≠77 → z.naturals l=s.naturals l := by
  have lenD : (tableDifferenceCode e).length=6 := rfl
  have lenG : (denseGcdUnitProgram.take 48).length=48 := rfl
  have diffs u (hu : u<6) : P[e+u]?=(tableDifferenceCode e)[u]? := by
    rw [site u (by omega), tableSelectorCode, List.getElem?_append_left (by simp only [List.length_append,List.length_map,lenD,lenG];omega),
      List.getElem?_append_left (by omega)]
  have gcds u (hu : u<48) : P[(e+6)+u]?=
       (denseGcdUnitProgram[u]?).map (comparisonRelocate (e+6) ((e+6)+48)) := by
    rw [Nat.add_assoc,site (6+u) (by omega), tableSelectorCode,
      List.getElem?_append_left (by simp only [List.length_append,List.length_map,lenD,lenG];omega),
      List.getElem?_append_right (by omega), lenD, Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_take_of_lt hu]
  have norms u (hu : u<9) : P[((e+6)+48)+u]?=(normalizePackedCode ((e+6)+48))[u]? := by
    rw [show (e+6+48)+u=e+(54+u) by omega,site _ (by omega),tableSelectorCode,
      List.getElem?_append_right (by simp only [List.length_append,List.length_map,lenD,lenG];omega)]
    simp only [List.length_append, List.length_map, lenD, lenG,
      show 54+u-(6+48)=u by omega]
  obtain ⟨mp,ml,mo,ms,dc,ff,rr⟩ := table_difference_run P x t e n a b diffs pc live zero count left right one
  let mid := run P x (t+6*n+1)
  have w0 : mid.naturals 0=n := (rr 0 (by decide) (by decide) (by decide)).trans width0
  have w1 : mid.naturals 1=width g := (rr 1 (by decide) (by decide) (by decide)).trans width1
  obtain ⟨v,hp,hl,hw,hc,ho,hs,hf,hr⟩ :=
    table_gcd_run P x _ (e+6) n f g giant baby gm residual sqfree addr gr br wa wg gcds norms mp ml w0 w1
      (fun l h => by rw [dc l h, giantCells l h, babyCells l h, coeff_sub])
      (fun l h => (ff _ (by omega)).trans (gCells l h))
  refine ⟨6*n+1+v,?_⟩
  dsimp only
  rw [show t+(6*n+1+v)=t+6*n+1+v by omega]
  refine ⟨hp,hl,hw,hc,?_,hs.trans (max_le_max_right _ ms),?_,?_⟩
  · omega
  · intro l h
    exact (hf l h).trans (ff l (by omega))
  · intro l h h71 h76 h77
    exact (hr l h).trans (rr l h71 h76 h77)

end ANTLocal.Ch20.FastFactor
