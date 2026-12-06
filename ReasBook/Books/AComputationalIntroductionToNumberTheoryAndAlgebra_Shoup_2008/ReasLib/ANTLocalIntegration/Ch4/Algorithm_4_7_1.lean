/-
Authors: Yankun Wang
-/

module
public import Mathlib.Data.List.OfFn

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Algorithm_4_7_1_Iteration
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Remark_4_7_1_Digits

/-!
# Algorithm 4.7.1 (source §4.6.1): Alice's iterative digit computation

Source passage (Shoup, §4.6.1, printed p.93–94):

> "Next, consider Alice. Based on the above discussion, Alice may use the following simple,
> iterative algorithm to compute `z₁, …, z_k`, for arbitrary `k ≥ 1`, after she chooses `s` and `t`:
>
> ```
> x₁ ← s
> for i ← 1 to k do
>   yᵢ ← 10 xᵢ
>   zᵢ ← ⌊yᵢ / t⌋
>   x_{i+1} ← yᵢ mod t
> output z₁, …, z_k
> ```"

> "Correctness follows easily from the observation that for each `i = 1, 2, …`, we have
> `xᵢ = 10 ^ (i - 1) s mod t`; indeed, applying (4.21) with `e = i - 1`, we have
> `xᵢ / t = 0.zᵢ z_{i+1} z_{i+2} ⋯`, and consequently, by (4.20) with `e = 1` and `xᵢ / t` in the
> role of `z`, we have `⌊10 xᵢ / t⌋ = zᵢ`."

## Formalization map

The iterative state data of the source (`xᵢ`, `yᵢ`, `zᵢ`) is the reusable owner `DigitExpansion`
of the sibling `Ch4.Algorithm_4_7_1_Iteration`: `DigitExpansion.aliceX s t i` is the source's
`x_{i+1}`, `DigitExpansion.aliceY` is `yᵢ = 10 xᵢ`, and `DigitExpansion.aliceZ s t i` is the output
digit `z_{i+1} = ⌊yᵢ / t⌋` (all zero-indexed). This file keeps the labeled source-facing entry:

* clause (1), the algorithm's output tuple `algorithm_4_7_1_output s t k`, the source's
  `z₁, …, z_k`, a `Fin k → ℕ` whose `j`-th entry is `z_{j+1}`;
* clause (2), the correctness of the state sequence, the source's `xᵢ = 10 ^ (i - 1) s mod t`;
* clause (3), the correctness of the emitted digits, the source's `⌊10 xᵢ / t⌋ = zᵢ`, stated
  against the canonical digit owner `digits s t i = ⌊10 ^ i * s / t⌋ % 10` of
  `Ch4.Remark_4_7_1_Digits`.

The side condition `0 < t` (the source's choice of a denominator `t > 0`) is made explicit on the
digit-characterization clause. Statements only; every proof body is `:= sorry`.
-/

public section

namespace DigitExpansion

/-- Algorithm 4.7.1 (1): Alice's output `z₁, …, z_k`, the tuple computed by the source's iterative
algorithm after she chooses `s` and `t`. The `j`-th entry is the source's `z_{j+1}`, i.e.
`DigitExpansion.aliceZ s t j = ⌊10 x_{j+1} / t⌋`; the index type `Fin k` records the source's
"for `i ← 1` to `k`". The data is concrete `Nat` arithmetic and carries no proof obligation. -/
def algorithm_4_7_1_output (s t k : ℕ) : Fin k → ℕ :=
  fun j ↦ aliceZ s t j

/-- Algorithm 4.7.1 (2): the source's correctness observation for the state sequence, in
zero-indexed form: after the source chooses `s` and `t`, the iteration's `(i + 1)`-st state is
`aliceX s t i = 10 ^ i * s % t`, i.e. the source's `xᵢ = 10 ^ (i - 1) s mod t` at `i = i + 1`. -/
theorem algorithm_4_7_1_x_correct (s t i : ℕ) (hst : s < t) :
    aliceX s t i = 10 ^ i * s % t :=
  sorry

/-- Algorithm 4.7.1 (3): the source's correctness observation for the emitted digits: for a
positive denominator `t` (the source chooses `0 < t`), the iteration's `(j + 1)`-st output
`⌊10 x_{j+1} / t⌋` is the high-order decimal digit `z_{j+1} = ⌊10 ^ (j + 1) * s / t⌋ % 10`,
identified with the canonical digit owner `digits s t (j + 1)` of `Ch4.Remark_4_7_1_Digits`. This
is the source's `⌊10 xᵢ / t⌋ = zᵢ`. -/
theorem algorithm_4_7_1_z_correct (s t k : ℕ) (hst : s < t) (j : Fin k) :
    algorithm_4_7_1_output s t k j = digits s t (j.1 + 1) :=
  sorry


/-- Update the division remainder exactly once for each emitted digit. -/
def aliceDigitArray (s t k : ℕ) : List ℕ :=
  let (_, digitsRev) := (List.range k).foldl (fun (r, digitsRev) _ ↦
    let y := 10 * r
    (y % t, y / t :: digitsRev)) (s, [])
  digitsRev.reverse

theorem aliceDigitArray_spec (s t k : ℕ) (hst : s < t) :
    aliceDigitArray s t k = List.ofFn (fun j ↦ algorithm_4_7_1_output s t k j) := by
  sorry

end DigitExpansion

-- Canonical anchors for this item: the reusable digit-iteration owner and its companion API,
-- together with the digit owner the output is characterized against.
#check DigitExpansion.aliceX
#check DigitExpansion.aliceY
#check DigitExpansion.aliceZ
#check DigitExpansion.aliceX_zero
#check DigitExpansion.aliceX_succ
#check DigitExpansion.aliceY_eq
#check DigitExpansion.aliceZ_eq
#check DigitExpansion.aliceX_eq_mod
#check DigitExpansion.aliceZ_eq_digit
#check DigitExpansion.algorithm_4_7_1_output
#check DigitExpansion.algorithm_4_7_1_x_correct
#check DigitExpansion.algorithm_4_7_1_z_correct
#check digits

end
