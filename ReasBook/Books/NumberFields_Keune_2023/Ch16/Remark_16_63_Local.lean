/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Remark_16_63_Exponent
public import NumberFields_Keune_2023.Ch16.Proposition_16_35_HilbertSymbol

@[expose] public noncomputable section
universe u
open scoped WithZero
namespace LocalField.NFTame
set_option backward.isDefEq.respectTransparency false
variable {F E : Type u} [Field F] [Field E] [Algebra F E] {n : ℕ}
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

local notation "v₀" => ValuativeRel.valuation
local notation "κ[" K "]" => IsLocalRing.ResidueField (Valuation.valuationSubring (v₀ K))
local notation "𝒪[" K "]" => Valuation.valuationSubring (v₀ K)
local notation "q[" K "]" => Nat.card κ[K]
variable {ψ : (T : Type u) → [Field T] → [Algebra F T] → [FiniteDimensional F T] →
    [IsAbelianGalois F T] → Fˣ →* Gal(T/F)}

open NFArtin IsLocalRing
variable [FiniteDimensional F E] [IsAbelianGalois F E]

set_option maxHeartbeats 1600000 in

lemma symbol_of_residue (hψ : IsArtinFamily F ψ)
    (S : HilbertSymbol F E n) (hS : ∀ x, S.artin x = ψ E x)
    (A : ValuationSubring F) (hA : A = 𝒪[F]) (hn : 0 < n) (hp : (n : ResidueField A) ≠ 0)
    {d : ℕ} (hq : n * d + 1 = Nat.card (ResidueField A))
    (b c : A.unitGroup) (hc : ((c : Fˣ) : F) ^ n = 1)
    (he : (A.unitGroupToResidueFieldUnits c : ResidueField A) =
      (A.unitGroupToResidueFieldUnits b : ResidueField A) ^ d)
    (a : Fˣ) (k : ℕ) (hk : valuation F a = (k : ℤ)) :
    S.toFun a b = (algebraMap F E ((c:Fˣ):F))^k := by
  subst A
  let M := IntermediateField.adjoin F ({S.root b} : Set E)
  let r : M := ⟨S.root b, IntermediateField.mem_adjoin_simple_self _ _⟩
  have hr : r^n = algebraMap F M ((b:Fˣ):F) := Subtype.ext (S.root_pow b)
  have hg : IntermediateField.adjoin F ({r} : Set M) = ⊤ := by
    apply IntermediateField.map_injective M.val
    rw [IntermediateField.adjoin_map,Set.image_singleton]
    exact (IntermediateField.lift_top F M).symm
  obtain ⟨v,t,hl,hv⟩ := extend F M
  letI := v
  letI := t
  letI := hl
  letI := hv
  have hh := unit_exponent hψ hn hp hq b c hc he r hr hg a k hk
  have hm := congrArg M.val hh
  rw [← hψ.restrict E M M.val a,restrictAlong_commutes,map_mul,map_pow,
    M.val.commutes] at hm
  have h0 : S.root b ≠ 0 := by
    intro hb
    have h := S.root_pow b
    rw [hb,zero_pow hn.ne'] at h
    exact (map_ne_zero _).mpr b.val.ne_zero h.symm
  rw [S.toFun_eq,hS,div_eq_iff h0]
  exact hm

end LocalField.NFTame
