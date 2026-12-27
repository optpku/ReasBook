/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Lemma_17_99_Exponent
public import Mathlib.RingTheory.Norm.Transitivity
public import NumberFields_Keune_2023.Ch17.Lemma_17_107_UnitFiltration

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

lemma integral (x : O[E]) : IsIntegral O[F] (x:E) := by
  letI := NumberField.LocalField.moduleFinite_canonical_integer (F:=F) (E:=E)
  exact (Algebra.IsIntegral.isIntegral x).algebraMap

def nm : O[E] →* O[F] where
  toFun x := ⟨Algebra.norm F (x:E),
    (Valuation.integer.integers (v₀ F)).mem_of_integral
      (Algebra.isIntegral_norm F (integral F E x))⟩
  map_one' := Subtype.ext (map_one (Algebra.norm F : E →* F))
  map_mul' x y := Subtype.ext (map_mul (Algebra.norm F) (x:E) (y:E))

def tr (x : O[E]) : O[F] :=
  ⟨Algebra.trace F E (x:E), (Valuation.integer.integers (v₀ F)).mem_of_integral
    (Algebra.isIntegral_trace (integral F E x))⟩

lemma trace_mem {s : ℕ} {x : O[E]} (h : x ∈ P[E] ^ s) :
    tr F E x ∈ traceIdeal F E s :=
  Ideal.subset_span ⟨x,h,rfl⟩

lemma tr_scale (a : O[F]) (x : O[E]) :
    tr F E (algebraMap O[F] O[E] a * x) = a * tr F E x := by
  apply Subtype.ext
  change Algebra.trace F E (algebraMap F E (a:F) * (x:E)) = (a:F) * Algebra.trace F E (x:E)
  rw [← Algebra.smul_def, map_smul,smul_eq_mul]

lemma nm_scale (a : O[F]) (x : O[E]) :
    nm F E (algebraMap O[F] O[E] a * x) = a ^ Module.finrank F E * nm F E x := by
  rw [map_mul]
  congr 1
  apply Subtype.ext
  exact Algebra.norm_algebraMap (S:=E) (a:F)

lemma nm_prod (x : O[E]) :
    algebraMap O[F] O[E] (nm F E x) = ∏ σ : Gal(E/F), act F E σ x := by
  apply Subtype.ext
  change algebraMap F E (Algebra.norm F (x:E)) =
    O[E].toSubring.subtype (∏ σ : Gal(E/F), act F E σ x)
  rw [Algebra.norm_eq_prod_automorphisms,map_prod]
  rfl

lemma error_mem [IsCyclic Gal(E/F)] [Fact (Nat.card Gal(E/F)).Prime]
    {s : ℕ} (hs : 0 < s) {x : O[E]} (h : x ∈ P[E] ^ s) :
    nm F E (1+x) - (1+tr F E x+nm F E x) ∈ traceIdeal F E (2*s) := by
  letI := field_dvr F
  letI := field_dvr E
  obtain ⟨d,hd,he⟩ := norm_one_add_congr_traceIdeal F E hs x h
  exact (show d = nm F E (1+x) - (1+tr F E x+nm F E x) from Subtype.ext he) ▸ hd

set_option maxHeartbeats 1500000 in
lemma wild_char (ℓ : ℕ) (hℓ : ℓ.Prime) (hd : Module.finrank F E = ℓ)
    (t : ℤ) (ht : IsChainJump (ramificationFiltration F E) t) (hw : 1 ≤ t) : CharP k[F] ℓ := by
  have h := trace_mem F E (s:=0) (x:=1) (by simp)
  have h1 : tr F E 1 = (ℓ:O[F]) := by
    apply Subtype.ext
    change Algebra.trace F E 1 = O[F].toSubring.subtype (ℓ:O[F])
    rw [← map_one (algebraMap F E),Algebra.trace_algebraMap,hd,map_natCast]
    simp
  rw [jump_trace F E ℓ hd t ht 0, if_neg (show t ≠ -1 by omega),h1] at h
  have hp : 1 ≤ ((t+1).toNat * (ℓ-1) + 0) / ℓ := by
    rw [Nat.le_div_iff_mul_le hℓ.pos,one_mul]
    have hh := hℓ.one_lt
    have := Nat.mul_le_mul_right (ℓ-1) (show 2 ≤ (t+1).toNat by omega)
    omega
  apply (CharP.charP_iff_prime_eq_zero hℓ).mpr
  rw [← map_natCast (residue O[F]),residue_eq_zero_iff]
  exact Ideal.pow_le_self (by omega) h

end NumberField.Ramification.NormSteps
