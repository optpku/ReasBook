/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Notation_2_8_1_MthPowers
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Notation_2_8_1_MthPowers
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_8_1_MthPowers

/-!
# The `m`th powers of the unit group `Z_n^*` form a subgroup

Source: Shoup, *A Computational Introduction to Number Theory and Algebra*, Theorem 2.16, carried
under the item label `Theorem 2.8.1`.

Let `n` be a positive integer, let `α, β ∈ Z_n^* = (ZMod n)ˣ`, and let `m` be any integer. For the
set of `m`th powers `(Z_n^*)^m := { β^m : β ∈ Z_n^* }`, the source proves three closure facts:

(i) if `α ∈ (Z_n^*)^m` then `α⁻¹ ∈ (Z_n^*)^m`;
(ii) if `α ∈ (Z_n^*)^m` and `β ∈ (Z_n^*)^m` then `α * β ∈ (Z_n^*)^m`;
(iii) if `α ∈ (Z_n^*)^m` and `β ∉ (Z_n^*)^m` then `α * β ∉ (Z_n^*)^m`.

The set `(Z_n^*)^m` is the existing owner `ZMod.Units.mthPowers n m`, the range of the `m`th-power
endomorphism of the unit group. Taking (i) and (ii) together (with the unit `1 = 1^m`) says that
`(Z_n^*)^m` is a subgroup of the (commutative) group `Z_n^*`; the source-facing package
`ZMod.Units.mthPowerSubgroup n m` records exactly that subgroup, and the three clauses are stated
against the existing submonoid owner `ZMod.Units.mthPowers n m`. The reusable group-theoretic core,
for an arbitrary commutative group, lives in `Theorem_2_8_1_MthPowers.lean`.

Statements only; every proof body is `:= sorry`.
-/

namespace ZMod.Units

@[expose] public section

/-- The subgroup of `m`th powers `(Z_n^*)^m` of the unit group `Z_n^* = (ZMod n)ˣ`: the source's set
of `m`th powers, the submonoid `ZMod.Units.mthPowers n m`, upgraded to a subgroup of the abelian
group `(ZMod n)ˣ` of which it is the `m`th-power subgroup. -/
def mthPowerSubgroup (n : ℕ) (m : ℤ) : Subgroup (ZMod n)ˣ :=
  ZMod.Units.mthPowerSubgroupGeneral m

/-- Membership bridge between the source-facing subgroup `ZMod.Units.mthPowerSubgroup n m` of
`m`th powers and the existing submonoid owner `ZMod.Units.mthPowers n m`: a unit is an `m`th power
as an element of the subgroup exactly when it lies in `(Z_n^*)^m`. -/
theorem mem_mthPowerSubgroup {n : ℕ} {m : ℤ} {α : (ZMod n)ˣ} :
    α ∈ ZMod.Units.mthPowerSubgroup n m ↔ α ∈ ZMod.Units.mthPowers n m :=
  by rfl

/-- The source's set of `m`th powers as a subgroup: the underlying set of
`ZMod.Units.mthPowerSubgroup n m` is the set `(Z_n^*)^m` of all `β^m` with `β ∈ Z_n^*`. -/
theorem coe_mthPowerSubgroup (n : ℕ) (m : ℤ) :
    ((ZMod.Units.mthPowerSubgroup n m : Subgroup (ZMod n)ˣ) : Set (ZMod n)ˣ) =
      (ZMod.Units.mthPowers n m : Set (ZMod n)ˣ) :=
  by rfl

/-- Theorem 2.8.1 (1) (Shoup, Theorem 2.16 (i)): let `n` be a positive integer and `m` any
integer; if a unit `α ∈ Z_n^*` lies in the set `(Z_n^*)^m` of `m`th powers, then so does its
inverse `α⁻¹`. The conclusion needs no positivity of `n`, so the statement holds for every
`n`. -/
theorem inv_mem_mthPowers {n : ℕ} {m : ℤ} {α : (ZMod n)ˣ}
    (hα : α ∈ ZMod.Units.mthPowers n m) :
    α⁻¹ ∈ ZMod.Units.mthPowers n m :=
  by
    change ∃ y : (ZMod n)ˣ, y ^ m = α at hα
    obtain ⟨y, hy⟩ := hα
    change ∃ z : (ZMod n)ˣ, z ^ m = α⁻¹
    exact ⟨y⁻¹, by rw [inv_zpow, hy]⟩

/-- Theorem 2.8.1 (2) (Shoup, Theorem 2.16 (ii)): let `n` be a positive integer and `m` any
integer; if units `α, β ∈ Z_n^*` both lie in the set `(Z_n^*)^m` of `m`th powers, then so does
their product `α * β`. The conclusion needs no positivity of `n`, so the statement holds for
every `n`. -/
theorem mul_mem_mthPowers {n : ℕ} {m : ℤ} {α β : (ZMod n)ˣ}
    (hα : α ∈ ZMod.Units.mthPowers n m) (hβ : β ∈ ZMod.Units.mthPowers n m) :
    α * β ∈ ZMod.Units.mthPowers n m :=
  by
    exact (ZMod.Units.mthPowers n m).mul_mem hα hβ

/-- Theorem 2.8.1 (3) (Shoup, Theorem 2.16 (iii)): let `n` be a positive integer and `m` any
integer; if `α ∈ Z_n^*` lies in the set `(Z_n^*)^m` of `m`th powers while `β ∈ Z_n^*` does
not, then the product `α * β` does not lie in `(Z_n^*)^m` either. The conclusion needs no
positivity of `n`, so the statement holds for every `n`. -/
theorem mul_notMem_mthPowers {n : ℕ} {m : ℤ} {α β : (ZMod n)ˣ}
    (hα : α ∈ ZMod.Units.mthPowers n m) (hβ : β ∉ ZMod.Units.mthPowers n m) :
    α * β ∉ ZMod.Units.mthPowers n m :=
  by
    intro h
    apply hβ
    simpa using (ZMod.Units.mthPowers n m).mul_mem (inv_mem_mthPowers hα) h

end

end ZMod.Units

-- Canonical vocabulary and anchors used by `Theorem 2.8.1`.
#check ZMod
#check ZMod.Units.mthPowers
#check ZMod.Units.mem_mthPowers
#check zpowGroupHom
#check MonoidHom.mrange
#check Subgroup
#check Subgroup.inv_mem
#check ZMod.Units.mthPowerSubgroup
#check ZMod.Units.mem_mthPowerSubgroup
#check ZMod.Units.coe_mthPowerSubgroup
#check ZMod.Units.inv_mem_mthPowers
#check ZMod.Units.mul_mem_mthPowers
#check ZMod.Units.mul_notMem_mthPowers
