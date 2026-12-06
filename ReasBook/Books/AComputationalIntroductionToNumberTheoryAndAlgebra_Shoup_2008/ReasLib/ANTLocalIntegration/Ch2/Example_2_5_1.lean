/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Example_2_5_1_ResidueClasses

/-!
# Example 2.5.1: the residue ring `Z_6` and the ring structure of `Z_n`

The source lists the six residue classes modulo `6` together with their addition and multiplication
tables, renames the same classes by the representatives `-3, -2, -1, 0, 1, 2` of the interval
`[-3, 3)`, and then records the ring structure of `Z_n`: commutativity and associativity of `+` and
`*`, distributivity, uniqueness of the additive and multiplicative identities, additive inverses
with `-(-α) = α` and `-(α + β) = -α + -β` and `(-α)β = -(αβ) = α(-β)`,
`(-α)(-β) = αβ`, the unit group `Z_n^*` with `Z_n^* = {[a] : gcd(a, n) = 1}`,
`Z_n^* = Z_n \ {[0]}` for prime `n`, properness for composite `n`, and cancellation by units.

Translation: the residue ring `Z_n` is `ZMod n`, `[a]` is `(a : ZMod n)`, `Z_n^*` is the unit group
`(ZMod n)ˣ`, `αβ` is `α * β`, and `α⁻¹` is `↑α⁻¹` for `α ∈ Z_n^*`. The tables and the
`[-3, 3)` representatives are the explicit data `ZMod.sixResidues`, `sixAddTable`,
`sixMulTable`, `negativeRepresentatives` and the integer classes `ZMod.residueClass a` of
`Ch2/Example_2_5_1_ResidueClasses.lean`.
-/

public section

namespace ZMod

/-- Example 2.5.1 (1): the six displayed classes `[0] = {…, -12, -6, 0, 6, 12, …}`,
`[1] = {…, -11, -5, 1, 7, 13, …}`, …, `[5] = {…, -7, -1, 5, 11, 17, …}` are exactly the sets of
integers congruent to `0, 1, …, 5` modulo `6`. -/
theorem residueClass_six_iff (i : Fin 6) (z : ℤ) :
    z ∈ residueClass (i.val : ℤ) ↔ (i.val : ZMod 6) = (z : ZMod 6) :=
  sorry

/-- Example 2.5.1 (2): the displayed class `[0] = {…, -12, -6, 0, 6, 12, …}` is the set of
integer multiples of `6`. -/
theorem residueClassZero_eq_multiples : residueClassZero = (sixMultiples : Set ℤ) :=
  sorry

/-- Example 2.5.1 (3): the six displayed classes are pairwise distinct, i.e. the listing
`[0], [1], …, [5]` names six different residue classes. -/
theorem residueClass_pairwise_disjoint {i j : Fin 6} (hij : i ≠ j) :
    Disjoint (residueClass (i.val : ℤ)) (residueClass (j.val : ℤ)) :=
  sorry

/-- Example 2.5.1 (4): the printed addition table of `Z_6` equals `ZMod.sixAddTable`, whose
entry in row `[i]` and column `[j]` is `[i] + [j]`. -/
theorem sixTables_add (i j : Fin 6) :
    sixAddTable i j = (i.val : ZMod 6) + (j.val : ZMod 6) :=
  sorry

/-- Example 2.5.1 (5): the printed multiplication table of `Z_6` equals `ZMod.sixMulTable`, whose
entry in row `[i]` and column `[j]` is `[i] * [j]`. -/
theorem sixTables_mul (i j : Fin 6) :
    sixMulTable i j = (i.val : ZMod 6) * (j.val : ZMod 6) :=
  sorry

/-- Example 2.5.1 (6): the addition table is the table of residues of the integer sum:
`[i] + [j] = [i + j]`. -/
theorem sixTables_add_cast (i j : Fin 6) :
    sixAddTable i j = ((i.val + j.val : ℕ) : ZMod 6) :=
  sorry

/-- Example 2.5.1 (7): the multiplication table is the table of residues of the integer product:
`[i] * [j] = [i * j]`. -/
theorem sixTables_mul_cast (i j : Fin 6) :
    sixMulTable i j = ((i.val * j.val : ℕ) : ZMod 6) :=
  sorry

/-- Example 2.5.1 (8): the first row of the addition table is trivial: `[0] + [j] = [j]`. -/
theorem sixAddTable_zero_row (j : Fin 6) : sixAddTable 0 j = (j.val : ZMod 6) :=
  sorry

/-- Example 2.5.1 (9): the row `[1]` of the addition table reads
`[1] + [j] = [1 + j]`, wrapping to `[0]` in the last column. -/
theorem sixAddTable_one_row (j : Fin 6) :
    sixAddTable 1 j = ((1 + j.val : ℕ) : ZMod 6) :=
  sorry

/-- Example 2.5.1 (13): the first row of the multiplication table is zero:
`[0] * [j] = [0]`. -/
theorem sixMulTable_zero_row (j : Fin 6) : sixMulTable 0 j = (0 : ZMod 6) :=
  sorry

/-- Example 2.5.1 (14): the row `[1]` of the multiplication table is trivial:
`[1] * [j] = [j]`. -/
theorem sixMulTable_one_row (j : Fin 6) : sixMulTable 1 j = (j.val : ZMod 6) :=
  sorry

/-- Example 2.5.1 (18): the source's alternative naming of the classes by the representatives
`-3, -2, -1, 0, 1, 2` of `[-3, 3)`: `[-3] = [3]`, `[-2] = [4]`, `[-1] = [5]`, and `[0], [1], [2]`
are unchanged. -/
theorem negativeRepresentatives_residue (i : Fin 6) :
    (negativeRepresentatives i : ZMod 6) = sixResidues (i + 3) := by
  fin_cases i <;> decide

/-- Example 2.5.1 (22): addition in `Z_n` is commutative: `α + β = β + α`. -/
theorem example_add_comm {n : ℕ} (α β : ZMod n) : α + β = β + α :=
  sorry

/-- Example 2.5.1 (23): addition in `Z_n` is associative:
`(α + β) + γ = α + (β + γ)`. -/
theorem example_add_assoc {n : ℕ} (α β γ : ZMod n) : (α + β) + γ = α + (β + γ) :=
  sorry

/-- Example 2.5.1 (24): multiplication in `Z_n` is commutative: `αβ = βα`. -/
theorem example_mul_comm {n : ℕ} (α β : ZMod n) : α * β = β * α :=
  sorry

/-- Example 2.5.1 (25): multiplication in `Z_n` is associative:
`(αβ)γ = α(βγ)`. -/
theorem example_mul_assoc {n : ℕ} (α β γ : ZMod n) : (α * β) * γ = α * (β * γ) :=
  sorry

/-- Example 2.5.1 (26): multiplication distributes over addition:
`α(β + γ) = αβ + αγ`. -/
theorem example_mul_add {n : ℕ} (α β γ : ZMod n) : α * (β + γ) = α * β + α * γ :=
  sorry

/-- Example 2.5.1 (27): commutativity of addition in `Z_n` follows from commutativity in `ℤ` on
representatives: `[a] + [b] = [a + b] = [b + a] = [b] + [a]`. -/
theorem example_add_comm_cast {n : ℕ} (a b : ℤ) :
    (a : ZMod n) + (b : ZMod n) = (b : ZMod n) + (a : ZMod n) :=
  sorry

/-- Example 2.5.1 (28): the residue class `[0]` acts as an additive identity in `Z_n`. -/
theorem example_add_zero {n : ℕ} (α : ZMod n) : α + 0 = α :=
  sorry

/-- Example 2.5.1 (29): `[0]` is the only additive identity of `Z_n`. -/
theorem example_add_eq_self_iff_eq_zero {n : ℕ} (z : ZMod n) :
    (∀ a : ℤ, (a : ZMod n) + z = (a : ZMod n)) ↔ z = 0 :=
  sorry

/-- Example 2.5.1 (30): `[0]` is an absorbing element for multiplication in `Z_n`. -/
theorem example_mul_zero {n : ℕ} (α : ZMod n) : α * 0 = 0 :=
  sorry

/-- Example 2.5.1 (31): every residue class `α = [a]` has the additive inverse `[-a]` of a
representative, and that inverse is unique. -/
theorem example_add_inv_unique (n : ℕ) (a : ℤ) (β : ZMod n) :
    (a : ZMod n) + β = 0 ↔ β = -(a : ZMod n) :=
  sorry

/-- Example 2.5.1 (32): the additive inverse of `-α` is `α`. -/
theorem example_neg_neg {n : ℕ} (α : ZMod n) : -(-α) = α :=
  sorry

/-- Example 2.5.1 (33): `-(α + β) = -α + -β` in `Z_n`. -/
theorem example_neg_add {n : ℕ} (α β : ZMod n) : -(α + β) = -α + -β :=
  sorry

/-- Example 2.5.1 (34): `(-α)β = -(αβ)` in `Z_n`. -/
theorem example_neg_mul_left {n : ℕ} (α β : ZMod n) : (-α) * β = -(α * β) :=
  sorry

/-- Example 2.5.1 (35): `α(-β) = -(αβ)` in `Z_n`. -/
theorem example_neg_mul_right {n : ℕ} (α β : ZMod n) : α * (-β) = -(α * β) :=
  sorry

/-- Example 2.5.1 (36): `(-α)(-β) = αβ` in `Z_n`. -/
theorem example_neg_mul_neg {n : ℕ} (α β : ZMod n) : (-α) * (-β) = α * β :=
  sorry

/-- Example 2.5.1 (37): the residue class `[1]` acts as a multiplicative identity in `Z_n`. -/
theorem example_mul_one {n : ℕ} (α : ZMod n) : α * 1 = α :=
  sorry

/-- Example 2.5.1 (38): `[1]` is the only multiplicative identity of `Z_n`. -/
theorem example_mul_eq_self_iff_eq_one {n : ℕ} (z : ZMod n) :
    (∀ a : ℤ, (a : ZMod n) * z = (a : ZMod n)) ↔ z = 1 :=
  sorry

/-- Example 2.5.1 (39): a residue class `[a]` has a multiplicative inverse if and only if
`gcd(a, n) = 1`, which is equivalent to the source's description of the units of `Z_n`. -/
theorem example_isUnit_intCast_iff_coprime {n : ℕ} (a : ℤ) :
    IsUnit (a : ZMod n) ↔ Nat.Coprime a.natAbs n :=
  sorry

/-- Example 2.5.1 (40): a multiplicative inverse of `α ∈ Z_n`, when it exists, is unique. -/
theorem example_inv_unique {n : ℕ} {α β γ : ZMod n} (hβ : α * β = 1) (hγ : α * γ = 1) :
    β = γ :=
  sorry

/-- Example 2.5.1 (41): for prime `n`, `Z_n^* = Z_n \ {[0]}`: every nonzero residue class is a
unit. -/
theorem example_isUnit_of_prime {n : ℕ} (hn : n.Prime) {α : ZMod n} (hα : α ≠ 0) :
    IsUnit α :=
  sorry

/-- Example 2.5.1 (42): for composite `n`, witnessed by a divisor `d` with `1 < d < n`, the residue
class `[d]` is nonzero. -/
theorem example_cast_ne_zero_of_dvd {n d : ℕ} (h1 : 1 < d) (hd : d < n) (hdn : d ∣ n) :
    (d : ZMod n) ≠ 0 :=
  sorry

/-- Example 2.5.1 (43): for composite `n`, witnessed by a divisor `d` with `1 < d < n`, the residue
class `[d]` is not a unit. -/
theorem example_not_isUnit_of_dvd {n d : ℕ} (h1 : 1 < d) (hd : d < n) (hdn : d ∣ n) :
    ¬ IsUnit (d : ZMod n) :=
  sorry

/-- Example 2.5.1 (44): for composite `n`, the units of `Z_n` form a proper subset of the nonzero
residue classes. -/
theorem example_unitSet_ssubset_of_composite {n d : ℕ} (h1 : 1 < d) (hd : d < n) (hdn : d ∣ n) :
    {a : ZMod n | IsUnit a} ⊂ {a : ZMod n | a ≠ 0} :=
  sorry

/-- Example 2.5.1 (45): the units of `Z_n` are closed under inversion, with `(α⁻¹)⁻¹ = α`. -/
theorem example_inv_inv (n : ℕ) (α : (ZMod n)ˣ) : α⁻¹⁻¹ = α :=
  sorry

/-- Example 2.5.1 (46): the units of `Z_n` are closed under multiplication, with
`(αβ)⁻¹ = α⁻¹β⁻¹`. -/
theorem example_mul_inv (n : ℕ) (α β : (ZMod n)ˣ) : (α * β)⁻¹ = α⁻¹ * β⁻¹ :=
  sorry

/-- Example 2.5.1 (47): cancellation by a unit: if `α ∈ Z_n^*` and `αβ = αγ`, then `β = γ`. -/
theorem example_mul_left_cancel_of_isUnit {n : ℕ} {α β γ : ZMod n} (hα : IsUnit α)
    (h : α * β = α * γ) : β = γ :=
  sorry

/-- Example 2.5.1 (48): the cancellation law fails for nonunits: for every nonunit `α` there are
`β ≠ γ` with `αβ = αγ`. -/
theorem example_cancel_counterexample {n : ℕ} (hn : 1 < n) {α : ZMod n} (hα : ¬ IsUnit α) :
    ∃ β γ : ZMod n, β ≠ γ ∧ α * β = α * γ :=
  sorry

/-- Example 2.5.1 (49): the explicit counterexample to cancellation for a nonunit residue class
`[a]` with `1 < d = gcd(a, n)`: `β = [n / d]` and `γ = [0]` satisfy `[a]β = [a]γ` and `β ≠ [0]`. -/
theorem example_cancel_counterexample_gcd {n : ℕ} (hn : 1 < n) (a : ℤ)
    (ha : 1 < a.natAbs.gcd n) :
    (a : ZMod n) * ((n / a.natAbs.gcd n : ℕ) : ZMod n) = (a : ZMod n) * 0 ∧
      ((n / a.natAbs.gcd n : ℕ) : ZMod n) ≠ 0 :=
  sorry

/-- Example 2.5.1 (50): the residue of a unit of `Z_n` is coprime to `n`, i.e. the source's
inclusion `Z_n^* ⊆ {[a] : gcd(a, n) = 1}`. -/
theorem example_isUnit_val_coprime {n : ℕ} (α : (ZMod n)ˣ) : Nat.Coprime (α : ZMod n).val n :=
  sorry

/-- Example 2.5.1 (51): the source's equality `Z_n^* = {[a] : a = 0, …, n - 1, gcd(a, n) = 1}`,
the residues `a < n` coprime to `n` being exactly the units of `Z_n`. -/
theorem example_unitSet_eq_coprime {n : ℕ} :
    {a : ℕ | a < n ∧ Nat.Coprime a n} = {a : ℕ | a < n ∧ IsUnit (a : ZMod n)} :=
  sorry

/-- Example 2.5.1 (52): for prime `n`, `Z_n^* = Z_n \ {[0]}`. -/
theorem example_unitSet_eq_compl_zero {n : ℕ} (hn : n.Prime) :
    {a : ZMod n | IsUnit a} = {a : ZMod n | a ≠ 0} :=
  sorry

end ZMod

end
