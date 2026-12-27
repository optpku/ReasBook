/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Lemma_17_99_Boundary
public import NumberFields_Keune_2023.Ch17.Lemma_17_99_Order
public import Mathlib.Algebra.CharP.Reduced

@[expose] public noncomputable section
universe u
open scoped BigOperators
open IsLocalRing NumberFieldText.Ch17
namespace NumberField.Ramification.NormSteps
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
local notation "O[" K "]" => Valuation.valuationSubring (v₀ K)
local notation "P[" K "]" => maximalIdeal O[K]

variable (F E : Type u) [Field F] [Field E] [Algebra F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [(v₀ F).HasExtension (v₀ E)]
    [FiniteDimensional F E] [IsGalois F E]
open Restriction
local notation "U[" K "]" => unitFiltration O[K]
local notation "N[" A "," B "]" => normUnitFiltration A B O[B]
local notation "k[" K "]" => ResidueField O[K]

lemma unit_norm_mem (x : O[E]) (hx : IsUnit x) (s : ℕ)
    (h : liftUnit x hx ∈ U[E] s) :
    liftUnit (nm F E x) (hx.map (nm F E)) ∈ N[F,E] s :=
  ⟨liftUnit x hx,h,Units.ext rfl⟩

set_option maxHeartbeats 1500000 in
lemma wild_zero (ℓ : ℕ) (hℓ : ℓ.Prime) (hd : Module.finrank F E = ℓ)
    (t : ℤ) (ht : IsChainJump (ramificationFiltration F E) t) (hw : 1 ≤ t) :
    U[F] 0 ≤ U[F] 1 ⊔ N[F,E] 0 := by
  letI : Finite k[F] := inferInstanceAs (Finite (ResidueField (v₀ F).integer))
  letI := wild_char F E ℓ hℓ hd t ht hw
  letI : Fact ℓ.Prime := ⟨hℓ⟩
  intro x hx
  rw [unit_at_zero] at hx
  let a := O[F].unitGroupMulEquiv ⟨x,hx⟩
  have ha := (residue_ne_zero_iff_isUnit _).mpr a.isUnit
  obtain ⟨u,hu⟩ := Finite.surjective_of_injective (frobenius_inj k[F] ℓ) (residue O[F] a)
  obtain ⟨v,hv⟩ := residue_surjective (R:=O[F]) u
  have hu' : residue O[F] v ^ ℓ = residue O[F] a := by rw [hv]; exact hu
  have hv' : IsUnit v := (residue_ne_zero_iff_isUnit _).mp (fun h => ha (by
    rw [← hu',h,zero_pow hℓ.ne_zero]))
  let b := algebraMap O[F] O[E] v
  have hb : IsUnit b := hv'.map _
  have hnb : nm F E b = v^ℓ := by
    have hn := nm_scale F E v 1
    rwa [hd,mul_one,map_one,mul_one] at hn
  let y := liftUnit (nm F E b) (hb.map (nm F E))
  have hy : y ∈ N[F,E] 0 := unit_norm_mem F E b hb 0 (by
    rw [Int.natCast_zero,unit_at_zero]
    exact lift_mem _ _)
  have hxy : x / y ∈ U[F] 1 := by
    apply unit_difference 1 x y hx (lift_mem _ _) (a:=(a:O[F])) (b:=nm F E b) rfl rfl
    rw [pow_one,← residue_eq_zero_iff,map_sub,hnb,map_pow,hu',sub_self]
  exact Subgroup.mem_sup.mpr ⟨_,hxy,_,hy,div_mul_cancel _ _⟩

lemma unit_norm_subset (s i : ℕ) (h : ∀ a ∈ P[E] ^ s, nm F E (1 + a) - 1 ∈ P[F] ^ i) :
    N[F,E] s ≤ U[F] i := by
  rintro x ⟨y,hy,rfl⟩
  obtain ⟨hu,a,ha,he⟩ := (mem_level _ _).mp hy
  have hz : Units.map (Algebra.norm F) y ∈ N[F,E] 0 :=
    ⟨y,(unit_at_zero E).symm ▸ hu,rfl⟩
  rw [norm_zero,unit_at_zero] at hz
  refine (mem_level _ _).mpr ⟨hz.2,_,h a ha,?_⟩
  change Algebra.norm F (y:E) = 1+(Algebra.norm F (1+(a:E)) - 1)
  rw [he];ring

set_option maxHeartbeats 1500000 in
lemma norm_bound [IsCyclic Gal(E/F)] [Fact (Nat.card Gal(E/F)).Prime]
    (f : ℕ) (hf : Nat.card (ramificationFiltration F E 0) * f = Module.finrank F E)
    (s i : ℕ) (hs : 0 < s) (hn : i ≤ f * s) (ht : traceIdeal F E s ≤ P[F] ^ i) :
    N[F,E] s ≤ U[F] i := by
  apply unit_norm_subset
  intro a ha
  have he := ht (trace_mono F E (show s ≤ 2*s by omega) (error_mem F E hs ha))
  have h₁ := ht (trace_mem F E ha)
  have h₂ := Ideal.pow_le_pow_right hn (norm_mem F E f hf ha)
  convert Ideal.add_mem _ he (Ideal.add_mem _ h₁ h₂) using 1
  ring

end NumberField.Ramification.NormSteps
