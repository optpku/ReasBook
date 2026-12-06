/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.OddContraction
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.OddTape
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CantorZassenhaus
open Polynomial ANTLocal.Computation ANTLocal.Ch19 EDFMachine EqualDegreeOutput
open ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.TrialAccounting ANTLocal.Ch20.Proposal.RejectionLoop EDFAccounting
open scoped ENNReal BigOperators
variable {F : Type*} [Field F] [Fintype F]

private theorem sum_mul_const {A : Type*} [Fintype A] (μ : PMF A) (u : ℝ≥0∞) :
    (∑ a, μ a * u) = u := by
  have mass : (∑ a, μ a) = 1 := by simpa only [tsum_fintype] using μ.tsum_coe
  rw [←Finset.sum_mul,mass,one_mul]

/-- Sample-by-sample charge is funded by the mean decrease of the squared
degree potential, even if the physical costs vary with the trace output. -/
theorem odd_drift
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (g : F[X]) (tail : List F[X]) (k : ℕ) (hchar : 2<ringChar F)
    (gm : g.Monic) (sf : Squarefree g) (nonterminal : k < g.natDegree)
    (kpos : 0 < k) (each : ∀ f : F[X], Irreducible f → f ∣ g → f.natDegree = k)
    (v : (Fin g.natDegree → F) → F[X])
    (reduced : ∀ a, g ∣
      (ANTLocal.Ch18.boundedPolynomial a)^oddExponent (Fintype.card F) k-1 - v a)
    (before scale : ℝ≥0∞)
    (after : (Fin g.natDegree → F) → ℝ≥0∞)
    (costBound : ∀ a, after a ≤ before+scale*(g.natDegree : ℝ≥0∞)^2) :
    (∑ a : Fin g.natDegree → F, PMF.uniformOfFintype (Fin g.natDegree → F) a *
      (after a + 6*scale*(potential (splitTodo g (v a) tail) : ℝ≥0∞))) ≤
    before + 6*scale*(potential (g::tail) : ℝ≥0∞) := by
  classical
  let D : ℝ≥0∞ := (g.natDegree : ℝ≥0∞)^2
  let T : ℝ≥0∞ := potential tail
  let μ := PMF.uniformOfFintype (Fin g.natDegree → F)
  let W (a : Fin g.natDegree → F) :=
    ((monicGCD (v a) g).natDegree : ℝ≥0∞)^2 +
      ((g/monicGCD (v a) g).natDegree : ℝ≥0∞)^2
  have contract : (∑ a, μ a * W a) ≤ (5/6 : ℝ≥0∞)*D :=
    odd_contraction g k hchar gm sf nonterminal kpos each v reduced
  have splitPhi (a) : (potential (splitTodo g (v a) tail) : ℝ≥0∞) = T+W a := by
    rw [potential_splitTodo gm]
    push_cast
    exact add_assoc _ _ _
  have initPhi : (potential (g::tail) : ℝ≥0∞) = D+T := by
    change ((g.natDegree^2+potential tail : ℕ) : ℝ≥0∞) = _
    simp only [D,T,Nat.cast_add,Nat.cast_pow]
  have three : (6 : ℝ≥0∞)*(5/6)=5 := by
    rw [div_eq_mul_inv]
    rw [mul_left_comm, ENNReal.mul_inv_cancel (by norm_num) (by simp), mul_one]
  calc
    _ ≤ ∑ a, μ a * ((before+scale*D+6*scale*T)+6*scale*W a) := by
      apply Finset.sum_le_sum
      intro a _
      rw [splitPhi, mul_add (6*scale) T (W a), ← add_assoc (after a)]
      gcongr <;> exact costBound a
    _ = before+scale*D+6*scale*T+6*scale*(∑ a, μ a * W a) := by
      simp only [mul_add,Finset.sum_add_distrib,sum_mul_const]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun a _ => by ac_rfl)
    _ ≤ before+scale*D+6*scale*T+6*scale*((5/6)*D) := by gcongr
    _ = _ := by
      rw [initPhi]
      have rearrange : 6*scale*((5/6 : ℝ≥0∞)*D) = (6*(5/6))*scale*D := by ac_rfl
      rw [rearrange,three]
      ring


def oddRate (k : ℕ) (F : Type*) [Fintype F] : ℝ≥0∞ := ((141*k*Nat.size (fieldCard F) : ℕ):ℝ≥0∞)
noncomputable def oddEnergy (f : F[X]) (k : ℕ) (z : State F × ℕ) : ℝ≥0∞ :=
  6*oddRate k F*(statePotential f k z.1 : ℝ≥0∞)
theorem odd_detRound {P : Program} {f : F[X]} {k : ℕ} {s z : State F × ℕ} {ticks : ℕ}
    (positive : 0<ticks)
    (path : continueCountedKernel P ticks s=PMF.pure z)
    (next : EDFReady f k z)
    (increase : z.1.status≠.done → watch s+1≤watch z)
    (drift : countedCost z+oddEnergy f k z≤countedCost s+oddEnergy f k s) :
    Nonempty (EDFRound P (EDFReady f k) (oddEnergy f k) watch s) := by
  refine ⟨⟨PUnit,PMF.pure PUnit.unit,Set.toFinite _,ticks,fun _ => z,fun _ => 0,fun _ => z,
    positive,by simpa only [PMF.pure_map] using path,fun _ _ => rfl,fun _ _ => next,
    fun _ _ => increase,?_⟩⟩
  rw [mean_pure]
  exact drift


end ANTLocal.Ch20.CantorZassenhaus
