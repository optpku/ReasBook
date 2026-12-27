/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_78

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFSequence
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Modulus NFLocal NFIndex MulAction _root_.IntermediateField
variable [FiniteDimensional K L] [IsAbelianGalois K L]

variable (M : IntermediateField K L) (p : HeightOneSpectrum (𝓞 K))
  (r : HeightOneSpectrum (𝓞 M)) [r.asIdeal.LiesOver p.asIdeal]
  [Algebra (p.adicCompletion K) (r.adicCompletion M)]
  [ContinuousSMul (p.adicCompletion K) (r.adicCompletion M)]
  [IsScalarTower K (p.adicCompletion K) (r.adicCompletion M)]

lemma base (A : FiniteArtinSymbol M L r) (B : FiniteArtinSymbol K L p)
    (a : (r.adicCompletion M)ˣ) :
    (A.toFun a).restrictScalars K =
      B.toFun (Units.map (Algebra.norm (p.adicCompletion K)) a) := by
  have he := square p r B.toFun A.toFun B.isArtin A.isArtin a
  rw [← he]
  ext x
  exact AlgEquiv.restrictNormal_commutes ((A.toFun a).restrictScalars K) L x |>.symm

lemma restrict (B : FiniteArtinSymbol K L p) (C : FiniteArtinSymbol K M p)
    (a : (p.adicCompletion K)ˣ) :
    AlgEquiv.restrictNormalHom M (B.toFun a) = C.toFun a := by
  letI : p.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  have he := square p p C.toFun B.toFun C.isArtin B.isArtin a
  rw [Algebra.norm_self] at he
  exact he

set_option maxHeartbeats 1800000 in
lemma compat (q : HeightOneSpectrum (𝓞 L))
    [q.asIdeal.LiesOver p.asIdeal] [q.asIdeal.LiesOver r.asIdeal]
    [Algebra (r.adicCompletion M) (q.adicCompletion L)]
    [ContinuousSMul (r.adicCompletion M) (q.adicCompletion L)]
    [IsScalarTower M (r.adicCompletion M) (q.adicCompletion L)]
    [Algebra (p.adicCompletion K) (q.adicCompletion L)]
    [ContinuousSMul (p.adicCompletion K) (q.adicCompletion L)]
    [IsScalarTower K (p.adicCompletion K) (q.adicCompletion L)]
    (A : FiniteArtinSymbol M L r) (B : FiniteArtinSymbol K L p) (C : FiniteArtinSymbol K M p) :
    let U := Algebra.normGroup (r.adicCompletion M) (q.adicCompletion L)
    let V := Algebra.normGroup (p.adicCompletion K) (q.adicCompletion L)
    let W := Algebra.normGroup (p.adicCompletion K) (r.adicCompletion M)
    let n := Units.map (Algebra.norm (p.adicCompletion K) : r.adicCompletion M →* p.adicCompletion K)
    U = V.comap n ∧ V ≤ W := by
  dsimp only
  rw [← ker_of_isFiniteArtinAt (𝔮 := q) A.toFun A.isArtin,
      ← ker_of_isFiniteArtinAt (𝔮 := q) B.toFun B.isArtin,
      ← ker_of_isFiniteArtinAt (𝔮 := r) C.toFun C.isArtin]
  constructor
  · ext a
    rw [Subgroup.mem_comap,MonoidHom.mem_ker,MonoidHom.mem_ker,← base M p r A B]
    exact (AlgEquiv.restrictScalars_injective K).eq_iff.symm
  · intro a ha
    rw [MonoidHom.mem_ker,← restrict M p B C,MonoidHom.mem_ker.mp ha,map_one]

end NumberField.NFSequence
