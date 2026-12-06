/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.SEDL
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLProgram
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLOutcomeLaw
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Probability.Distributions.Uniform
/-! SEDL with y=exp(sqrt(log p log log p)/sqrt 2), including the exact
1/q failure probability, correctness on success, and prime precomputation.
The o(1) upper bound means every fixed positive epsilon eventually. -/
@[expose] public section
noncomputable section
open scoped ENNReal
namespace ANTLocal.Ch15.SEDLTheorem
open ANTLocal.SEDL ANTLocal.SmoothRelations ANTLocal.RandomIntRAM
theorem subexponential_discrete_log :
    ∃ code : RandomIntRAM.Program, Implements code ∧
      ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ p q : ℕ, N≤p →
        ∀ hp : p.Prime, ∀ hq : q.Prime,
          letI : Fact p.Prime := ⟨hp⟩
          letI : Fact q.Prime := ⟨hq⟩
          q∣p-1 → ¬ q^2∣p-1 → ∀ γ α : (ZMod p)ˣ,
            orderOf γ=q → α∈Subgroup.zpowers γ →
            outcomeProbability code noOracles (input q (smoothnessChoice p) γ α)
              (DLSuccess γ α q)=1-(q:ℝ≥0∞)⁻¹ ∧
            outcomeProbability code noOracles (input q (smoothnessChoice p) γ α)
              (fun out => out=[0])=(q:ℝ≥0∞)⁻¹ ∧
            expectedTime code noOracles (input q (smoothnessChoice p) γ α) ≤
              ENNReal.ofReal (Real.exp ((2*Real.sqrt 2+ε)*subexpScale p)) := by
  exact ⟨SEDLPacket.program, program_implements, SEDLOutcomeLaw.optimal_of_implements _ program_implements⟩

private theorem uniform_map_equiv {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (e : A ≃ B) :
    (PMF.uniformOfFintype A).map e = PMF.uniformOfFintype B := by
  classical
  ext b
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a _ ha
    rw [if_neg]
    exact fun h ↦ ha (by simpa only [e.symm_apply_apply] using congrArg e.symm h.symm)
  · simp

private theorem uniform_map_fst {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] :
    (PMF.uniformOfFintype (A × B)).map Prod.fst = PMF.uniformOfFintype A := by
  classical
  ext a
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp only [PMF.uniformOfFintype_apply, if_true, Fintype.card_prod, Nat.cast_mul,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp)), mul_left_comm,
      ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp), mul_one]
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

/-- Without the independent H shift, the candidate is uniform on G. -/
theorem unshifted_candidate_uniform_on_G (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (γ α : (ZMod p)ˣ) (hγ : orderOf γ=q) (hα : α∈Subgroup.zpowers γ)
    [Fintype (Subgroup.zpowers γ)] :
    (trialLaw p q).map (fun t => γ^t.1.val * α^t.2.1.val) =
      (PMF.uniformOfFintype (Subgroup.zpowers γ)).map (fun g : Subgroup.zpowers γ => (g : (ZMod p)ˣ)) := by
  classical
  let G := Subgroup.zpowers γ
  let a : G := ⟨α, hα⟩
  let B := ZMod q × (ZMod p)ˣ
  let residues : ZMod q ≃ Fin q := {
    toFun := fun x ↦ ⟨x.val, ZMod.val_lt x⟩
    invFun := fun x ↦ (x.val : ZMod q)
    left_inv := ZMod.natCast_zmod_val
    right_inv := fun x ↦ Fin.ext (ZMod.val_natCast_of_lt x.isLt) }
  let powers : ZMod q ≃ G := residues.trans ((finCongr hγ.symm).trans
    (finEquivZPowers (isOfFinOrder_of_finite γ)))
  have hpow (x : ZMod q) : ((powers x : G) : (ZMod p)ˣ) = γ ^ x.val := by
    change ((finEquivZPowers (isOfFinOrder_of_finite γ) ((finCongr hγ.symm) (residues x)) :
      Subgroup.zpowers γ) : (ZMod p)ˣ) = γ ^ x.val
    rw [finEquivZPowers_apply]
    rfl
  let shift : G × B ≃ G × B := {
    toFun := fun v ↦ (v.1 * a ^ v.2.1.val, v.2)
    invFun := fun v ↦ (v.1 * (a ^ v.2.1.val)⁻¹, v.2)
    left_inv := fun v ↦ by simp [mul_assoc]
    right_inv := fun v ↦ by simp [mul_assoc] }
  let e : Trial p q ≃ G × B := (Equiv.prodCongr powers (Equiv.refl B)).trans shift
  let val : G → (ZMod p)ˣ := fun x ↦ x.val
  have hfun : (fun t : Trial p q ↦ γ ^ t.1.val * α ^ t.2.1.val) = (val ∘ Prod.fst) ∘ e := by
    funext t
    change _ = ((powers t.1 : G) : (ZMod p)ˣ) * α ^ t.2.1.val
    rw [hpow]
  change (trialLaw p q).map _ = (PMF.uniformOfFintype G).map val
  calc
    _ = (((trialLaw p q).map e).map Prod.fst).map val := by
      rw [hfun, PMF.map_comp, PMF.map_comp]
    _ = _ := by rw [trialLaw, uniform_map_equiv, uniform_map_fst]

end ANTLocal.Ch15.SEDLTheorem
