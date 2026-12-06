/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Lemma_21_3_2
/-! The explicit coordinate permutation and its inverse. -/
@[expose] public section
namespace ANTLocal.Ch21
noncomputable def coordinateVector (p r : ℕ) (a : Fin r → ZMod p) : E p r :=
  ∑ i : Fin r, algebraMap (ZMod p) (E p r) (a i)*(ξ p r)^i.val
def indexMap (r k : ℕ) (hr : 0<r) (i : Fin r) : Fin r :=
  ⟨k*i.val%r, Nat.mod_lt _ hr⟩
theorem permutation_inverse (r k k' : ℕ) (hr : 0<r) (hk : k*k' ≡ 1 [MOD r]) :
    Function.Bijective (indexMap r k hr) ∧
      (∀ i, indexMap r k' hr (indexMap r k hr i)=i) ∧
      (∀ i, indexMap r k hr (indexMap r k' hr i)=i) := by sorry
theorem sigma_coordinates (p r k k' : ℕ) [Fact p.Prime] (hr : 0<r)
    (hk : Nat.Coprime k r) (hinv : k*k' ≡ 1 [MOD r]) (a : Fin r → ZMod p) :
    σ p r k hr hk (coordinateVector p r a) =
      (∑ i : Fin r, algebraMap (ZMod p) (E p r) (a i)*(ξ p r)^(k*i.val)) ∧
    σ p r k hr hk (coordinateVector p r a) =
      coordinateVector p r (fun i => a (indexMap r k' hr i)) := by sorry
end ANTLocal.Ch21
