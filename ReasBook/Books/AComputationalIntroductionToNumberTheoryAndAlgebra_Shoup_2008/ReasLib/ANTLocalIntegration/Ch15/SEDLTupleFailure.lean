/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLSourceRows
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFTupleLaw
import Mathlib.Tactic

/-! The actual accepted rows have the solver's claimed failure probability,
including conditioning on the complete vector of observed smooth candidates. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEDLUnits
open ANTLocal.SmoothRelations SEFCheckpoints SEFCollection AntStatements.Ch15
open scoped ENNReal BigOperators Classical

private theorem tuple_map_mean {X Y : Type*} (p : PMF X) (f : X → Y) (n : ℕ)
    (g : (Fin n → Y) → ℝ≥0∞) :
    mean (sourceSEFProductLaw n (fun _ => p.map f)) g =
      mean (sourceSEFProductLaw n (fun _ => p)) (fun x => g (fun i => f (x i))) := by
  induction n with
  | zero =>
    letI : Unique (Fin 0 → X) := ⟨⟨Fin.elim0⟩,fun x => funext fun i => Fin.elim0 i⟩
    letI : Unique (Fin 0 → Y) := ⟨⟨Fin.elim0⟩,fun x => funext fun i => Fin.elim0 i⟩
    simp [mean,sourceSEFProductLaw]
    congr 1
    exact congrArg g (Subsingleton.elim _ _)
  | succ n ih =>
    rw [tuple_head,tuple_head,mean_map]
    congr 1
    funext x
    rw [ih]
    congr 1
    funext tail
    apply congrArg g
    funext i
    exact Fin.cases (by simp) (fun i => by simp) i

private def zipRows (I X Y : Type*) : (I → X) × (I → Y) ≃ (I → X × Y) where
  toFun z := fun i => (z.1 i,z.2 i)
  invFun z := (fun i => (z i).1,fun i => (z i).2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem average_fibres {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (p : PMF (X × Y)) (same : ∀ x y z, p (x,y) = p (x,z))
    (n : ℕ) (g : (Fin n → X) → (Fin n → Y) → ℝ≥0∞) (c : ℝ≥0∞)
    (avg : ∀ x, mean (PMF.uniformOfFintype (Fin n → Y)) (g x) = c) :
    mean (sourceSEFProductLaw n (fun _ => p)) (fun t => g (fun i => (t i).1) (fun i => (t i).2)) = c := by
  let w := (Fintype.card (Fin n → Y) : ℝ≥0∞)⁻¹
  have w0 : w ≠ 0 := by simp [w]
  have wt : w ≠ ⊤ := by simp [w,Fintype.card_ne_zero]
  have sums (x : Fin n → X) : (∑' v, g x v) = ∑' _ : Fin n → Y, c := by
    apply (ENNReal.mul_right_inj w0 wt).mp
    rw [←ENNReal.tsum_mul_left,←ENNReal.tsum_mul_left]
    have start := avg x
    have stop := mean_const (PMF.uniformOfFintype (Fin n → Y)) c
    simpa only [mean,PMF.uniformOfFintype_apply,w] using start.trans stop.symm
  let fn (x : Fin n → X) := ∏ i, p (x i,Classical.choice (inferInstance : Nonempty Y))
  have constMass (x : Fin n → X) (v : Fin n → Y) : (∏ i, p (x i,v i)) = fn x :=
    Finset.prod_congr rfl fun i _ => same _ _ _
  rw [←mean_const (sourceSEFProductLaw n (fun _ => p)) c]
  unfold mean
  change (∑' t : Fin n → X×Y, (∏ i,p (t i)) * g (fun i => (t i).1) (fun i => (t i).2)) =
    ∑' t : Fin n → X×Y, (∏ i,p (t i))*c
  rw [←(zipRows (Fin n) X Y).tsum_eq,←(zipRows (Fin n) X Y).tsum_eq,ENNReal.tsum_prod',ENNReal.tsum_prod']
  apply tsum_congr
  intro x
  change (∑' v : Fin n → Y, (∏ i,p (x i,v i))*g x v) = ∑' v : Fin n → Y, (∏ i,p (x i,v i))*c
  simp only [constMass,ENNReal.tsum_mul_left,sums]

theorem accepted_tuple_failure {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (γ α : (ZMod p)ˣ) (y : ℕ) (hq : q ∣ p-1) (hqs : ¬q^2 ∣ p-1)
    (hγ : orderOf γ = q) (hα : α ∈ Subgroup.zpowers γ) :
    mean (sourceSEFProductLaw ((primeBase y).card+1) (fun _ => acceptedTrial γ α y))
      (fun t => if (∑ i, rowCoeffs q y (fun j => candidate γ α (t j)) i * (t i).2.1) = 0
                then 1 else 0) = (q : ℝ≥0∞)⁻¹ := by
  classical
  let single := acceptedTrial (q:=q) γ α y
  let project (t : Trial p q) := (candidate γ α t,t.2.1)
  let eval (x : Rows y → (ZMod p)ˣ) (v : Rows y → ZMod q) := ∑ i, rowCoeffs q y x i * v i
  let test (t : Rows y → (ZMod p)ˣ × ZMod q) : ℝ≥0∞ :=
    if eval (fun i => (t i).1) (fun i => (t i).2)=0 then 1 else 0
  change mean (sourceSEFProductLaw _ (fun _ => single)) (fun t => test (fun i => project (t i))) = _
  rw [←tuple_map_mean single project _ test]
  have uniform (x : (ZMod p)ˣ) (u v : ZMod q) : (single.map project) (x,u) = (single.map project) (x,v) := by
    dsimp only [single,project]
    rw [accepted_joint p q y hq hqs γ α hγ hα]
    simp only [PMF.filter_apply,Set.indicator_apply,Set.mem_setOf_eq,PMF.uniformOfFintype_apply]
  apply average_fibres (single.map project) uniform _ (fun x v => if eval x v=0 then 1 else 0)
  intro x
  have law := selected_failure q y (PMF.pure x)
  simp only [PMF.pure_bind] at law
  change ((PMF.uniformOfFintype (Rows y → ZMod q)).map (eval x)) 0 = _ at law
  rw [PMF.map_apply] at law
  unfold mean
  rw [←law]
  apply tsum_congr
  intro v
  by_cases h : eval x v=0
  · simp [h]
  · simp [h,Ne.symm h]

end ANTLocal.Ch15.SEDLUnits
end
