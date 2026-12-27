/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_77_Construction

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFIndex
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open scoped WithZero
open Modulus Modulus.NFLocalRay NFImage NFChange NFHasse NFReciprocity NFLocal NFExist MulAction _root_.IntermediateField
variable [FiniteDimensional K L]

variable [IsAbelianGalois K L]
variable (p : HeightOneSpectrum (𝓞 K)) (q : HeightOneSpectrum (𝓞 L))
  [q.asIdeal.LiesOver p.asIdeal]

set_option maxHeartbeats 1800000 in
lemma symbol_range (θ : (p.adicCompletion K)ˣ →* Gal(L/K)) (hθ : IsFiniteArtinAt p θ) :
    θ.range = stabilizer Gal(L/K) q.asIdeal := by
  obtain ⟨n,P,φ,hφ,hU,h⟩ := hθ
  let Q : p.asIdeal.primesOver (𝓞 L) := ⟨q.asIdeal,q.isPrime,inferInstance⟩
  rw [← show finiteArtinDecomposition p Q = stabilizer Gal(L/K) q.asIdeal from
    finiteArtinDecomposition_eq_stabilizer p Q,← shiftedArtin_range_eq_finiteDecomposition n p P Q φ hφ]
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    obtain ⟨b,hb⟩ := representative P a
    have e := hU hb
    rw [MonoidHom.mem_ker,map_div,div_eq_one] at e
    exact ⟨b,(h b).symm.trans e⟩
  · rintro _ ⟨b,rfl⟩
    exact ⟨_,h b⟩

variable [Algebra (p.adicCompletion K) (q.adicCompletion L)]
  [ContinuousSMul (p.adicCompletion K) (q.adicCompletion L)]
  [IsScalarTower K (p.adicCompletion K) (q.adicCompletion L)]

lemma norm_kernel (θ : (p.adicCompletion K)ˣ →* Gal(L/K)) (hθ : IsFiniteArtinAt p θ) :
    Algebra.normGroup (p.adicCompletion K) (q.adicCompletion L) ≤ θ.ker := by
  obtain ⟨ψ,hψ⟩ := exists_symbol L q
  rintro _ ⟨a,rfl⟩
  have he := square p q θ ψ hθ hψ a
  have h1 : ψ a = 1 := by
    ext x
    exact (ψ a).commutes x
  rw [h1] at he
  exact he.symm.trans (map_one (AlgEquiv.restrictNormalHom L : Gal(L/K) →* Gal(L/K)))

lemma index_ker (θ : (p.adicCompletion K)ˣ →* Gal(L/K)) (hθ : IsFiniteArtinAt p θ) :
    θ.ker.index = finrank (p.adicCompletion K) (q.adicCompletion L) := by
  rw [Subgroup.index_ker, symbol_range p q θ hθ, rank_card p q]

end NumberField.NFIndex
