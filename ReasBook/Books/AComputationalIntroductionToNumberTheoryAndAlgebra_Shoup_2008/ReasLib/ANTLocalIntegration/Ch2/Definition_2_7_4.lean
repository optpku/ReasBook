/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_7_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_7_2_ResidueOrder
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Remark_2_7_4
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Nat.Totient
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.ZMod.Units

/-!
# Definition 2.7.4: primitive roots modulo `n`

Source (Shoup, §2.7 "Euler's theorem and Fermat's little theorem"):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 52.






Translation dictionary: `gcd(a, n) = 1` is `IsCoprime a (n : ℤ)`, the residue class `α = [a]` is
the unit `modUnit a h` of `(ZMod n)ˣ`, the multiplicative order of `a` modulo `n` is
`residueOrder n (a : ZMod n) _` (Definition 2.7.2), which equals `orderOf` of that unit, and
`φ(n)` is `n.totient`. `IsPrimitiveRoot` is the canonical mathlib predicate whose defining law is
`IsPrimitiveRoot.iff_orderOf`.

The final sentence is a forward reference to §7.5 and is recorded as the labeled bridge
`exists_modIsPrimitiveRoot_iff_exists_cyclic` below, through the canonical classification
`ZMod.isCyclic_units_iff_of_pos`.
-/

public section

universe u

namespace Definition_2_7_4

/-- The residue unit `α = [a] ∈ (ZMod n)ˣ` associated with a fixed coprimality witness
`h : IsCoprime a (n : ℤ)`; this is the source's `α = [a]`. -/
@[expose] def modUnit (a : ℤ) {n : ℕ} (h : IsCoprime a (n : ℤ)) : (ZMod n)ˣ :=
  ZMod.unitOfIsCoprime a h

/-- Definition 2.7.4: for a positive integer `n` and an integer `a` with `gcd(a, n) = 1`, `a` is
a primitive root modulo `n` when the residue unit `α = [a] ∈ (ZMod n)ˣ` has multiplicative order
`φ(n)`. The positivity and coprimality hypotheses are explicit parameters; the residue unit is the
explicit construction `modUnit a hcop`. -/
def modIsPrimitiveRoot (a : ℤ) (n : ℕ) (hn : 0 < n) (hcop : IsCoprime a (n : ℤ)) : Prop :=
  IsPrimitiveRoot (modUnit a hcop) n.totient

/-- The underlying residue class of the residue unit `modUnit a h` is `[a]`. -/
theorem modUnit_coe {a : ℤ} {n : ℕ} (h : IsCoprime a (n : ℤ)) :
    ((modUnit a h : (ZMod n)ˣ) : ZMod n) = (a : ZMod n) :=
  ZMod.coe_unitOfIsCoprime a h

/-- Definition 2.7.4 (1): the defining characterization in terms of the multiplicative order of
the residue unit `α = [a] ∈ (ZMod n)ˣ`; the source's literal condition "the multiplicative order of
`a` modulo `n` is `φ(n)`. -/
theorem modIsPrimitiveRoot.iff_orderOf {a : ℤ} {n : ℕ} (hn : 0 < n)
    {hcop : IsCoprime a (n : ℤ)} :
    modIsPrimitiveRoot a n hn hcop ↔ orderOf (modUnit a hcop) = n.totient :=
  IsPrimitiveRoot.iff_orderOf

/-- Definition 2.7.4 (2): the defining condition read in the integer-level multiplicative order
`residueOrder` of Definition 2.7.2: a primitive root modulo `n` has residue order `φ(n)`. -/
theorem modIsPrimitiveRoot.iff_residueOrder {a : ℤ} {n : ℕ} (hn : 0 < n)
    {hcop : IsCoprime a (n : ℤ)} :
    modIsPrimitiveRoot a n hn hcop ↔
      residueOrder n (a : ZMod n) (modUnit a hcop).isUnit = n.totient :=
  sorry

/-- Definition 2.7.4 (3): a primitive root `a` modulo `n` has residue unit `α = [a]` of
multiplicative order `φ(n)`. -/
theorem modIsPrimitiveRoot.order {a : ℤ} {n : ℕ} {hn : 0 < n}
    {hcop : IsCoprime a (n : ℤ)} (h : modIsPrimitiveRoot a n hn hcop) :
    orderOf (modUnit a hcop) = n.totient :=
  IsPrimitiveRoot.iff_orderOf.mp h

/-- A finite group element whose order is the cardinality of the group generates the group. -/
theorem zpowers_eq_top_of_orderOf_eq_card {G : Type u} [Group G] [Finite G] {α : G}
    (h : orderOf α = Nat.card G) : Subgroup.zpowers α = ⊤ :=
  sorry

/-- Definition 2.7.4 (4): if `a` is a primitive root modulo `n` and the unit group `(ZMod n)ˣ` is
cyclic, then `α = [a] ∈ (ZMod n)ˣ` generates the whole unit group. -/
theorem modIsPrimitiveRoot.zpowers_eq_top {a : ℤ} {n : ℕ} {hn : 0 < n}
    {hcop : IsCoprime a (n : ℤ)} (h : modIsPrimitiveRoot a n hn hcop) :
    Subgroup.zpowers (modUnit a hcop) = ⊤ :=
  sorry

/-- Definition 2.7.4 (5): distinctness form of the source's power-range clause. The powers
`α ^ 0, α ^ 1, …, α ^ (φ(n) - 1)` of `α = [a] ∈ (ZMod n)ˣ` are pairwise distinct. -/
theorem modIsPrimitiveRoot.pow_injOn {a : ℤ} {n : ℕ} {hn : 0 < n}
    {hcop : IsCoprime a (n : ℤ)} (h : modIsPrimitiveRoot a n hn hcop) :
    Set.InjOn (fun i ↦ modUnit a hcop ^ i) (Finset.range n.totient) :=
  sorry

/-- Definition 2.7.4 (6): exhaustion form of the source's power-range clause. Every unit of
`ZMod n` is a power `α ^ i` of `α = [a]` with exponent `i = 0, …, φ(n) - 1`. -/
theorem modIsPrimitiveRoot.exists_pow_eq_of_lt {a : ℤ} {n : ℕ} {hn : 0 < n}
    {hcop : IsCoprime a (n : ℤ)} (h : modIsPrimitiveRoot a n hn hcop) (u : (ZMod n)ˣ) :
    ∃ i : ℕ, i < n.totient ∧ modUnit a hcop ^ i = u :=
  sorry

/-- Definition 2.7.4 (7): for a positive `n`, a primitive root modulo `n` exists exactly when the
unit group `(ZMod n)ˣ` is cyclic. -/
theorem exists_modIsPrimitiveRoot_iff {n : ℕ} (hn : 0 < n) :
    (∃ a : ℤ, ∃ hcop : IsCoprime a (n : ℤ), modIsPrimitiveRoot a n hn hcop) ↔
      IsCyclic (ZMod n)ˣ :=
  sorry

/-- Definition 2.7.4 (8): the §7.5 classification quoted in the source — a positive integer `n`
admits a primitive root modulo `n` exactly for `n = 1`, `n = 2`, `n = 4`, `n = p ^ e`, or
`n = 2 * p ^ e` with `p` an odd prime and `e` a positive integer. -/
theorem exists_modIsPrimitiveRoot_iff_exists_cyclic {n : ℕ} (hn : 0 < n) :
    (∃ a : ℤ, ∃ hcop : IsCoprime a (n : ℤ), modIsPrimitiveRoot a n hn hcop) ↔
      n = 1 ∨ n = 2 ∨ n = 4 ∨
        ∃ p e : ℕ, p.Prime ∧ Odd p ∧ 0 < e ∧ (n = p ^ e ∨ n = 2 * p ^ e) :=
  sorry

end Definition_2_7_4

end
