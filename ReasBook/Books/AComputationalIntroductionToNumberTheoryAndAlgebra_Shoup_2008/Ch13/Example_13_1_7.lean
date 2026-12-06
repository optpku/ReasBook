/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.OrderOfElement

universe u

namespace ZModModule

variable {G : Type u} [AddCommGroup G]

/-- Example 13.1.7: the source scalar multiplication `[k]ₙ • α = k • α`, evaluated
through the canonical integer representative of a residue. -/
public def zmodScalar (n : ℕ) (c : ZMod n) (α : G) : G := (ZMod.cast c : ℤ) • α

/-- Example 13.1.7: if every element of `G` has additive order dividing `n`, mathlib's
canonical construction makes `G` a `ZMod n`-module. -/
public noncomputable abbrev zmodModule_of_exponent {n : ℕ} (h : ∀ α : G, addOrderOf α ∣ n) :
    Module (ZMod n) G :=
  AddCommGroup.zmodModule (fun α ↦ addOrderOf_dvd_iff_nsmul_eq_zero.mp (h α))

/-- Example 13.1.7: on the residue `[k]ₙ`, the source scalar multiplication is the
integer multiple `k • α`. -/
public theorem zmodScalar_intCast {n : ℕ} (h : ∀ α : G, addOrderOf α ∣ n) (k : ℤ) (α : G) : zmodScalar n (k : ZMod n) α = k • α := sorry

/-- Example 13.1.7: the scalar multiplication `[k]ₙ • α = k • α` is well defined: if
`k ≡ k' (mod n)`, then `k • α = k' • α`. -/
public theorem zmodScalar_wellDefined {n : ℕ} (h : ∀ α : G, addOrderOf α ∣ n)
    {k k' : ℤ} (hk : (k : ZMod n) = (k' : ZMod n)) (α : G) : k • α = k' • α := sorry

/-- Example 13.1.7: the scalar action of `zmodModule_of_exponent` is the well-defined
source scalar multiplication `[k]ₙ • α = k • α`. -/
public theorem zmodModule_of_exponent_smul {n : ℕ} (h : ∀ α : G, addOrderOf α ∣ n)
    (c : ZMod n) (α : G) : (zmodModule_of_exponent h).smul c α = zmodScalar n c α := sorry

/-- Example 13.1.7: if every element of `G` has additive order dividing `n`, then
`n` kills every element, which is the hypothesis mathlib's `AddCommGroup.zmodModule`
consumes. -/
public theorem zmodModule_of_exponent_nsmul {n : ℕ} (h : ∀ α : G, addOrderOf α ∣ n) (α : G) :
    n • α = 0 := sorry

/-- Example 13.1.7: when the exponent of `G` divides `n` (the source's hypothesis),
the canonical construction makes `G` a `ZMod n`-module. -/
public noncomputable abbrev zmodModule_of_dvd_exponent {n : ℕ} (h : AddMonoid.exponent G ∣ n) :
    Module (ZMod n) G :=
  zmodModule_of_exponent (AddMonoid.exponent_dvd.mp h)

end ZModModule
