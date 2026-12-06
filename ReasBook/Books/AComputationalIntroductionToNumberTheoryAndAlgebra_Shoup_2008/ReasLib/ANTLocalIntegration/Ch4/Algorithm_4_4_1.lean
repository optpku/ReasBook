/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Assumption_4_4_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Definition_4_4_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_4_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_3_2_ChineseRemainder

/-!
# Algorithm 4.4.1 (Shoup §4.4): modular computation of an integer matrix product

Source (Shoup, §4.4, after the small-prime assumptions of Assumption 4.4.2, printed pp. 85–86):

> To compute `C`, we execute the following steps:
>
> 1. For each `i = 1, …, k`, do the following:
>    (a) compute `â_rs^(i) ← a_rs mod n_i` for `r, s = 1, …, m`,
>    (b) compute `b̂_st^(i) ← b_st mod n_i` for `s, t = 1, …, m`,
>    (c) for `r, t = 1, …, m`, compute
>        `ĉ_rt^(i) ← ∑_{s = 1}^{m} â_rs^(i) b̂_st^(i) mod n_i`.
> 2. For each `r, t = 1, …, m`, apply the Chinese remainder theorem to
>    `ĉ_rt^(1), …, ĉ_rt^(k)`,
>    obtaining an integer `c_rt`, which should be computed as a balanced remainder modulo `n`, so
>    that `-n/2 ≤ c_rt < n/2`.
> 3. Output the matrix `C`, whose entry in row `r` and column `t` is `c_rt`.

## Translation

The pre-computed modulus family `n₁, …, n_k` (and `n := ∏ᵢ nᵢ`) is the data owner
`Ch4.SmallPrimeFamily` of `Ch4.Assumption_4_4_2_SmallPrimes`; the source's `m ≤ M` size
restriction is immaterial to the procedure and is not restated. The algorithm's observations are
explicit non-Prop data:

* clause (1a): the reduced matrix `modReduce hF A i` over `ZMod (F.n i)`, entry
  `a_rs mod n_i` (`Fin.cast` of the canonical reduction `Int.castRingHom`);
* clause (1b): the same operation applied to `B`;
* clause (1c): the matrix product `mulMod hF A B i` over `ZMod (F.n i)`, whose `(r, t)` entry is
  the source's `ĉ_rt^(i)`;
* clause (2): the residue family `residues hF A B` sending `(r, t, i)` to a `ℕ`-value of
  `ĉ_rt^(i)` in `[0, n_i)`, and the Chinese remainder reconstruction `reconstructed hF A B r t`,
  the least-non-negative integer `a` in `[0, n)` congruent to that family; the source's balanced
  remainder `c_rt` is the correction `balancedResidue hF A B r t`, which subtracts `n` when
  `2 * a ≥ n`, and whose defining interval `-n/2 ≤ c_rt < n/2` is the companion theorem
  `balancedResidue_mem_balanced_interval`;
* clause (3): the output matrix `algorithm_4_4_1 hF A B`, whose `(r, t)` entry is `c_rt`.

The correctness statement is the bridge `algorithm_4_4_1_eq` (`C := A * B` when every product entry
`(A * B) r t` lies in the balanced interval `-n/2 ≤ (A * B) r t < n/2`, the bound `M' = M² m` of
Assumption 4.4.1 with `2 * M' < n`), resting on the reduction congruence
`Matrix.modEq_mul_apply` of `Ch4.Definition_4_4_1` and the balanced-representative uniqueness of
`Ch4.Definition_4_4_2`. Statements only; every proof body is `:= sorry`.
-/

@[expose] public section

open scoped BigOperators

open Ch4

namespace Matrix.Algorithm


/-- The source's pre-computed small-prime setup: the family `n₁, …, n_k`, the pairwise
coprimality and primality conditions, and the modulus `n := ∏ᵢ nᵢ`, read from
`Ch4.SmallPrimeFamily`. -/
abbrev Moduli (k : ℕ) (n : Fin k → ℕ) : Type := Ch4.SmallPrimeFamily k n

/-- Step 1(a): *the reduction `â_rs^(i) ← a_rs mod n_i` of the matrix `A`.* This is the entrywise
reduction of `A` by the canonical ring hom `Int.castRingHom (ZMod (n i))`, producing the `m × m`
matrix over `ZMod (n i)`. The source's index ranges `r, s = 1, …, m` are `Fin m`. -/
def modReduce {k m : ℕ} {n : Fin k → ℕ} (_ : Moduli k n) (A : Matrix (Fin m) (Fin m) ℤ)
    (i : Fin k) : Matrix (Fin m) (Fin m) (ZMod (n i)) :=
  A.map (Int.castRingHom (ZMod (n i)))

/-- Defining equation of step 1(a): the reduced entry is the canonical reduction of the integer
entry, `(modReduce hF A i) r s = (A r s : ZMod (n i))`. -/
theorem modReduce_apply {k m : ℕ} {n : Fin k → ℕ} (hF : Moduli k n)
    (A : Matrix (Fin m) (Fin m) ℤ) (i : Fin k) (r s : Fin m) :
    modReduce hF A i r s = (A r s : ZMod (n i)) :=
  sorry

/-- Step 1(c): *the modular product
`ĉ_rt^(i) ← ∑_{s = 1}^{m} â_rs^(i) b̂_st^(i) mod n_i`.* This is the product of the reduced
matrices `modReduce hF A i` and `modReduce hF B i` over the ring
`ZMod (n i)`. Writing `â` and `b̂` for the reduced entries, its `(r, t)` entry is the source's
`ĉ_rt^(i)`. -/
def mulMod {k m : ℕ} {n : Fin k → ℕ} (hF : Moduli k n) (A B : Matrix (Fin m) (Fin m) ℤ)
    (i : Fin k) : Matrix (Fin m) (Fin m) (ZMod (n i)) :=
  modReduce hF A i * modReduce hF B i

/-- Defining equation of step 1(c): the `(r, t)` entry of the modular product is the modular sum
`∑ s, (A r s : ZMod (n i)) * (B s t : ZMod (n i))`. -/
theorem mulMod_apply {k m : ℕ} {n : Fin k → ℕ} (hF : Moduli k n)
    (A B : Matrix (Fin m) (Fin m) ℤ) (i : Fin k) (r t : Fin m) :
    mulMod hF A B i r t = ∑ s, (A r s : ZMod (n i)) * (B s t : ZMod (n i)) :=
  sorry

/-- The canonical non-negative representative of the modular product entry
`ĉ_rt^(i) ∈ ZMod (n i)`, i.e. the value `ĉ_rt^(i)` in `[0, n_i)` that step 2 feeds to the
Chinese remainder reconstruction. -/
def reducedProductValue {k m : ℕ} {n : Fin k → ℕ} (hF : Moduli k n)
    (A B : Matrix (Fin m) (Fin m) ℤ) (r t : Fin m) (i : Fin k) : ℕ :=
  (mulMod hF A B i r t).val

/-- Bound companion for the reduced product value: it lies below the modulus `n_i`, so it is a
residue in the sense of the effective Chinese remainder theorem (`0 ≤ ĉ_rt^(i) < n_i`). -/
theorem reducedProductValue_lt {k m : ℕ} {n : Fin k → ℕ} (hF : Moduli k n)
    (A B : Matrix (Fin m) (Fin m) ℤ) (r t : Fin m) (i : Fin k) :
    reducedProductValue hF A B r t i < n i :=
  sorry

/-- The residue family of step 2: for each matrix position `(r, t)`, the family
`ĉ_rt^(1), …, ĉ_rt^(k)` fed to the Chinese remainder theorem. Its index type is
`Fin m × Fin m × Fin k`. -/
def residues {k m : ℕ} {n : Fin k → ℕ} (hF : Moduli k n) (A B : Matrix (Fin m) (Fin m) ℤ)
    (p : Fin m × Fin m × Fin k) : ℕ :=
  reducedProductValue hF A B p.1 p.2.1 p.2.2

/-- Step 2, raw reconstruction: *apply the Chinese remainder theorem to
`ĉ_rt^(1), …, ĉ_rt^(k)`, obtaining an integer `c_rt`.* The entry `reconstructed hF A B r t` is
`CRT.remainder` of the residue family `i ↦ ĉ_rt^(i)` with modulus family `i ↦ n_i`, i.e. the
least-non-negative integer `a` in `[0, n)` congruent to `ĉ_rt^(i)` modulo `n_i` for every `i`. -/
def reconstructed {k m : ℕ} {n : Fin k → ℕ} (hF : Moduli k n)
    (A B : Matrix (Fin m) (Fin m) ℤ) (r t : Fin m) : ℕ :=
  CRT.remainder n Finset.univ (fun i ↦ residues hF A B (r, t, i))
    (fun i _ ↦ (hF.isPrime i).ne_zero)
    (Set.Pairwise.mono (Set.subset_univ _)
      (Set.pairwise_univ.mpr hF.pairwise_coprime))

/-- Step 2, congruence clause: `c_rt ≡ ĉ_rt^(i) (mod n_i)` for every `i = 1, …, k`. -/
theorem reconstructed_modEq {k m : ℕ} {n : Fin k → ℕ} (hF : Moduli k n)
    (A B : Matrix (Fin m) (Fin m) ℤ) (r t : Fin m) :
    ∀ i, reconstructed hF A B r t ≡ residues hF A B (r, t, i) [MOD n i] :=
  sorry

/-- Step 2, congruence clause: the Chinese remainder reconstruction is congruent modulo the
product modulus `n := ∏ᵢ nᵢ` to every residue `ĉ_rt^(i)` fed to the theorem,
`c_rt ≡ ĉ_rt^(i) (mod n_i)` and hence `c_rt ≡ ĉ_rt^(i) (mod n)`. -/
theorem reconstructed_modEq_prime {k m : ℕ} {n : Fin k → ℕ} (hF : Moduli k n)
    (A B : Matrix (Fin m) (Fin m) ℤ) (r t : Fin m) (i : Fin k) :
    (reconstructed hF A B r t : ℤ) ≡ residues hF A B (r, t, i) [ZMOD n i] :=
  sorry

/-- Step 2, unbalanced residue bound: the least-non-negative Chinese remainder
representative `a := reconstructed hF A B r t` lies below the modulus `n := ∏ᵢ nᵢ`, i.e.
`0 ≤ a < n`. This is the value *before* the source's correction step, not the
balanced output `c_rt`. -/
theorem reconstructed_lt_modulus {k m : ℕ} {n : Fin k → ℕ} (hF : Moduli k n)
    (A B : Matrix (Fin m) (Fin m) ℤ) (r t : Fin m) :
    reconstructed hF A B r t < hF.modulus :=
  sorry

/-- Step 2, correction step (data): *when `a ≥ n/2` subtract `n`*, giving the balanced integer
`c_rt := a` if `2 * a < n`, and `c_rt := a - n` otherwise. Here
`a := reconstructed hF A B r t` is the least-non-negative Chinese remainder representative in
`[0, n)`. -/
def balancedResidue {k m : ℕ} {n : Fin k → ℕ} (hF : Moduli k n)
    (A B : Matrix (Fin m) (Fin m) ℤ) (r t : Fin m) : ℤ :=
  if 2 * reconstructed hF A B r t < hF.modulus then (reconstructed hF A B r t : ℤ)
  else (reconstructed hF A B r t : ℤ) - hF.modulus

/-- Defining equation of the correction step: `c_rt` is the least-non-negative reconstruction `a`
when `2 * a < n`, and `a - n` when `2 * a ≥ n`. -/
theorem balancedResidue_apply {k m : ℕ} {n : Fin k → ℕ} (hF : Moduli k n)
    (A B : Matrix (Fin m) (Fin m) ℤ) (r t : Fin m) :
    balancedResidue hF A B r t =
      if 2 * reconstructed hF A B r t < hF.modulus then (reconstructed hF A B r t : ℤ)
      else (reconstructed hF A B r t : ℤ) - hF.modulus :=
  sorry

/-- Step 2, congruence clause for the output: the balanced remainder `c_rt` is congruent modulo the
product modulus `n := ∏ᵢ nᵢ` to every reduced product residue `ĉ_rt^(i)`. -/
theorem balancedResidue_modEq {k m : ℕ} {n : Fin k → ℕ} (hF : Moduli k n)
    (A B : Matrix (Fin m) (Fin m) ℤ) (r t : Fin m) (i : Fin k) :
    balancedResidue hF A B r t ≡ residues hF A B (r, t, i) [ZMOD n i] :=
  sorry

/-- Step 2, balanced-remainder clause 2: the output `c_rt` is the source's balanced remainder
modulo `n`, `-n/2 ≤ c_rt < n/2`. The explicit hypothesis `0 < n` supplies the nonemptiness of this
interval (the source's algorithmic setting has `n` a product of primes). -/
theorem balancedResidue_mem_balanced_interval {k m : ℕ} {n : Fin k → ℕ} (hF : Moduli k n)
    (A B : Matrix (Fin m) (Fin m) ℤ) (r t : Fin m) (hn : 0 < hF.modulus) :
    -(hF.modulus : ℤ) ≤ 2 * balancedResidue hF A B r t
      ∧ 2 * balancedResidue hF A B r t < (hF.modulus : ℤ) :=
  sorry

/-- Step 3, the algorithm's output: *the matrix `C` whose `(r, t)` entry is `c_rt`.* Its `(r, t)`
entry is the balanced remainder `balancedResidue hF A B r t` of the reduced product entries. -/
def algorithm_4_4_1 {k m : ℕ} {n : Fin k → ℕ}
    (hF : Moduli k n)
    (A B : Matrix (Fin m) (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun r t ↦ balancedResidue hF A B r t

/-- Step 3, defining equation: the output entry is `c_rt = balancedResidue hF A B r t`. -/
theorem algorithm_4_4_1_apply {k m : ℕ} {n : Fin k → ℕ} (hF : Moduli k n)
    (A B : Matrix (Fin m) (Fin m) ℤ) (r t : Fin m) :
    algorithm_4_4_1 hF A B r t = balancedResidue hF A B r t :=
  sorry

/-- Correctness of Algorithm 4.4.1: if the integer product entry `(A * B) r t` already lies in
the balanced interval `-n/2 ≤ (A * B) r t < n/2` modulo `n := ∏ᵢ nᵢ`, then the algorithm's
output is the integer matrix product, `(algorithm_4_4_1 hF A B) r t = (A * B) r t`. This is
the bound `M' := M² m` of Assumption 4.4.1 with `2 * M' < n`, which is exactly the condition
making the source's "correctness of the above algorithm has already been established"
argument valid; it combines the reduction congruence (4.3) with the balanced-representative
uniqueness (4.4)–(4.6) of `Ch4.Definition_4_4_2`. -/
theorem algorithm_4_4_1_eq {k m : ℕ} {n : Fin k → ℕ} (hF : Moduli k n)
    (A B : Matrix (Fin m) (Fin m) ℤ) (r t : Fin m)
    (hlower : -(hF.modulus : ℤ) ≤ 2 * (A * B) r t)
    (hupper : 2 * (A * B) r t < (hF.modulus : ℤ)) :
    algorithm_4_4_1 hF A B r t = (A * B) r t :=
  sorry

end Matrix.Algorithm

end
