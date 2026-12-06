/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Agenda
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Contraction

@[expose] public section
namespace ANTLocal.Ch20.EDFMachine

open Polynomial ANTLocal.Ch20 ANTLocal.Ch20.EqualDegreeOutput
open scoped Classical BigOperators ENNReal

/-- Keep the current slot on a trivial test. On a proper test use its GCD
as the new current slot and append the quotient to the active suffix. -/
noncomputable def splitTodo {F : Type*} [Field F] [DecidableEq F]
    (g v : F[X]) (tail : List F[X]) : List F[X] :=
  let a := monicGCD v g
  let b := g/a
  if 0 < a.natDegree ∧ 0 < b.natDegree then a::(tail++[b]) else g::tail

theorem split_outputs {F : Type*} [Field F] [DecidableEq F] {g : F[X]}
    (gm : g.Monic) (v : F[X]) :
    let a := monicGCD v g
    let b := g/a
    a.Monic ∧ b.Monic ∧ a*b=g ∧ a.natDegree+b.natDegree=g.natDegree := by
  let a := monicGCD v g
  let b := g/a
  obtain ⟨mA, dvdA⟩ := monicGCD_spec v g gm
  obtain ⟨B,e⟩ := ((dvdA a).mp dvd_rfl).2
  have nB : B ≠ 0 := by
    intro hz
    exact gm.ne_zero (by rw [e,hz,mul_zero])
  have q : b=B := by change g/a=B; rw [e,mul_div_cancel_left₀ _ mA.ne_zero]
  change a.Monic ∧ b.Monic ∧ a*b=g ∧ a.natDegree+b.natDegree=g.natDegree
  rw [q]
  refine ⟨mA,?_,e.symm,?_⟩
  · have lc := gm.leadingCoeff
    rw [e,leadingCoeff_mul,mA.leadingCoeff,one_mul] at lc
    exact lc
  · rw [e,natDegree_mul mA.ne_zero nB]

theorem splitTodo_agenda {F : Type*} [Field F] [DecidableEq F] {f g : F[X]}
    {k : ℕ} {done tail : List F[X]}
    (h : FactorAgenda f k done (g::tail)) (v : F[X]) :
    FactorAgenda f k done (splitTodo g v tail) := by
  have gm := (h.positive g (by simp)).1
  obtain ⟨ma,mb,eq,_⟩ := split_outputs gm v
  unfold splitTodo
  dsimp only
  split
  next proper => exact h.step_split eq ⟨ma,proper.1⟩ ⟨mb,proper.2⟩
  next => exact h

theorem potential_append {F : Type*} [Field F] (u v : List F[X]) :
    potential (u++v) = potential u+potential v := by simp [potential]

theorem potential_splitTodo {F : Type*} [Field F] [DecidableEq F] {g : F[X]}
    (gm : g.Monic) (v : F[X]) (tail : List F[X]) :
    potential (splitTodo g v tail) = potential tail+
      (monicGCD v g).natDegree^2+(g/monicGCD v g).natDegree^2 := by
  obtain ⟨_,_,_,eq⟩ := split_outputs gm v
  unfold splitTodo
  dsimp only
  split
  next =>
    simp only [potential,List.map_cons,List.sum_cons,List.map_append,List.sum_append,
      List.map_nil,List.sum_nil,add_zero]
    ac_rfl
  next notBoth =>
    change g.natDegree^2+potential tail = _
    rw [← eq]
    by_cases h : 0 < (monicGCD v g).natDegree
    · have hz : (g/monicGCD v g).natDegree=0 := by omega
      rw [hz]
      simp [add_comm]
    · have hz : (monicGCD v g).natDegree=0 := by omega
      rw [hz]
      simp [add_comm]

private theorem sum_mul_const {A : Type*} [Fintype A] (μ : PMF A) (u : ℝ≥0∞) :
    (∑ a, μ a * u) = u := by
  have mass : (∑ a, μ a) = 1 := by simpa only [tsum_fintype] using μ.tsum_coe
  rw [←Finset.sum_mul,mass,one_mul]

/-- Sample-by-sample charge is funded by the mean decrease of the squared
degree potential, even if the physical costs vary with the trace output. -/
theorem split_cost_potential_drift
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (g : F[X]) (tail : List F[X]) (k : ℕ) (hchar : ringChar F = 2)
    (gm : g.Monic) (sf : Squarefree g) (nonterminal : k < g.natDegree)
    (kpos : 0 < k) (each : ∀ f : F[X], Irreducible f → f ∣ g → f.natDegree = k)
    (v : (Fin g.natDegree → F) → F[X])
    (reduced : ∀ a, g ∣
      (binaryTracePolynomial (F := F) (Nat.size (Fintype.card F)-1) k).comp
        (ANTLocal.Ch18.boundedPolynomial a) - v a)
    (before scale : ℝ≥0∞)
    (after : (Fin g.natDegree → F) → ℝ≥0∞)
    (costBound : ∀ a, after a ≤ before+scale*(g.natDegree : ℝ≥0∞)^2) :
    (∑ a : Fin g.natDegree → F, PMF.uniformOfFintype (Fin g.natDegree → F) a *
      (after a + 4*scale*(potential (splitTodo g (v a) tail) : ℝ≥0∞))) ≤
    before + 4*scale*(potential (g::tail) : ℝ≥0∞) := by
  classical
  let D : ℝ≥0∞ := (g.natDegree : ℝ≥0∞)^2
  let T : ℝ≥0∞ := potential tail
  let μ := PMF.uniformOfFintype (Fin g.natDegree → F)
  let W (a : Fin g.natDegree → F) :=
    ((monicGCD (v a) g).natDegree : ℝ≥0∞)^2 +
      ((g/monicGCD (v a) g).natDegree : ℝ≥0∞)^2
  have contract : (∑ a, μ a * W a) ≤ (3/4 : ℝ≥0∞)*D :=
    sampledSplit_contraction g k hchar gm sf nonterminal kpos each v reduced
  have splitPhi (a) : (potential (splitTodo g (v a) tail) : ℝ≥0∞) = T+W a := by
    rw [potential_splitTodo gm]
    push_cast
    exact add_assoc _ _ _
  have initPhi : (potential (g::tail) : ℝ≥0∞) = D+T := by
    change ((g.natDegree^2+potential tail : ℕ) : ℝ≥0∞) = _
    simp only [D,T,Nat.cast_add,Nat.cast_pow]
  have three : (4 : ℝ≥0∞)*(3/4)=3 := by
    rw [div_eq_mul_inv]
    rw [mul_left_comm, ENNReal.mul_inv_cancel (by norm_num) (by simp), mul_one]
  calc
    _ ≤ ∑ a, μ a * ((before+scale*D+4*scale*T)+4*scale*W a) := by
      apply Finset.sum_le_sum
      intro a _
      rw [splitPhi, mul_add (4*scale) T (W a), ← add_assoc (after a)]
      gcongr <;> exact costBound a
    _ = before+scale*D+4*scale*T+4*scale*(∑ a, μ a * W a) := by
      simp only [mul_add,Finset.sum_add_distrib,sum_mul_const]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun a _ => by ac_rfl)
    _ ≤ before+scale*D+4*scale*T+4*scale*((3/4)*D) := by gcongr
    _ = _ := by
      rw [initPhi]
      have rearrange : 4*scale*((3/4 : ℝ≥0∞)*D) = (4*(3/4))*scale*D := by ac_rfl
      rw [rearrange,three]
      ring

end ANTLocal.Ch20.EDFMachine
end
