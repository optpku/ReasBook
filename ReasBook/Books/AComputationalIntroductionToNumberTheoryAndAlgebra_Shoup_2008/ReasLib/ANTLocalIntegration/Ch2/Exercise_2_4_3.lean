/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Int.GCD
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_4_1

/-!
# Exercise 2.4.3: linear congruences with non-invertible coefficients

The source (EXERCISE 2.16) states: let `{nᵢ}ᵢ₌₁ᵏ` be a pairwise relatively prime family of positive
integers, let `a₁, …, a_k` and `b₁, …, b_k` be integers, and set `dᵢ := gcd(aᵢ, nᵢ)` for
`i = 1, …, k`. Then there exists an integer `z` such that `aᵢ z ≡ bᵢ (mod nᵢ)` for `i = 1, …, k`
if and only if `dᵢ ∣ bᵢ` for `i = 1, …, k`.

Unlike the Chinese remainder theorem (`Ch2.Theorem_2_4_1`), the coefficients `aᵢ` need not be
invertible modulo `nᵢ`, so the system is not a plain congruence system `z ≡ aᵢ [ZMOD nᵢ]`: the
left-hand side is `aᵢ z`, and the obstruction is exactly the per-modulus linear-congruence
criterion `gcd(aᵢ, nᵢ) ∣ bᵢ`. The system is carried by the transparent predicate
`IsLinearCongruenceSystem`, the per-modulus criterion is `linearCongruence_solvable_iff_gcd_dvd`,
the two directed halves are `linearCongruenceSystem_gcd_dvd` (necessity) and
`linearCongruenceSystem_solution_of_gcd_dvd` (existence, gluing per-modulus solutions by the
Chinese remainder theorem `Ch2.exists_crtSolution`), and the labeled source assertion is the
iff `linearCongruenceSystem_hasSolution_iff`.

The source's finite family `i = 1, …, k` is carried by a `Finset` `t` over an index type `ι`,
matching the chapter idiom of `Ch2.Theorem_2_4_1`; the moduli `n i` are natural numbers, the
coefficients `aFam i`, the targets `bFam i`, and the unknown `z` are signed integers, and `dᵢ` is
the canonical `Int.gcd (aFam i) (n i)` coerced to `ℤ` in the divisibility.
-/

public section

universe u

/-- The source's linear congruence system `aᵢ z ≡ bᵢ (mod nᵢ)` for `i = 1, …, k`: a candidate
solution `z : ℤ` satisfies `aFam i * z ≡ bFam i [ZMOD n i]` at every index `i ∈ t`. This is the
transparent hypothesis form of the system, kept as a `∀`-indexed predicate so that later items may
assume "`z` is a solution" and rewrite it congruence by congruence with
`isLinearCongruenceSystem_iff`. It differs from `Ch2.IsCRTSolution` in that the left-hand side
carries the coefficient `aFam i`, which need not be invertible modulo `n i`. -/
def IsLinearCongruenceSystem {ι : Type u} (n : ι → ℕ) (t : Finset ι) (aFam bFam : ι → ℤ)
    (z : ℤ) : Prop :=
  ∀ i ∈ t, aFam i * z ≡ bFam i [ZMOD (n i : ℤ)]

/-- Unfolding of `IsLinearCongruenceSystem`: an integer `z` solves the linear congruence system for
the moduli `n`, the coefficients `aFam`, and the targets `bFam` exactly when
`aFam i * z ≡ bFam i [ZMOD n i]` for every index `i ∈ t`. -/
theorem isLinearCongruenceSystem_iff {ι : Type u} {n : ι → ℕ} {t : Finset ι} {aFam bFam : ι → ℤ}
    {z : ℤ} :
    IsLinearCongruenceSystem n t aFam bFam z ↔
      ∀ i ∈ t, aFam i * z ≡ bFam i [ZMOD (n i : ℤ)] :=
  sorry

/-- Per-modulus linear-congruence criterion: for integers `a`, `b` and a modulus `n`, the single
congruence `a * z ≡ b [ZMOD n]` has a solution `z ∈ ℤ` if and only if `gcd(a, n) ∣ b`, where `gcd`
is the canonical `Int.gcd` (ℕ-valued, coerced to `ℤ`). This is the atomic building block on which
both directions of Exercise 2.4.3 rest: the necessary direction is `gcd(a, n) ∣ a` and
`gcd(a, n) ∣ n`, so `gcd(a, n) ∣ b` follows from `a z ≡ b [ZMOD n]`; the existence direction cancels
the common factor via `Int.ModEq.cancel_left_div_gcd` and reduces to the divisibility form
`Int.gcd_dvd_iff`. -/
theorem linearCongruence_solvable_iff_gcd_dvd {a b : ℤ} {n : ℕ} :
    (∃ z : ℤ, a * z ≡ b [ZMOD (n : ℤ)]) ↔ (Int.gcd a (n : ℤ) : ℤ) ∣ b :=
  sorry

/-- Necessity direction of Exercise 2.4.3: if the linear congruence system
`aFam i * z ≡ bFam i [ZMOD n i]` admits a solution `z ∈ ℤ`, then `dᵢ = gcd(aFam i, n i)` divides
`bFam i` for every `i ∈ t`. This is the source's "only if" half, obtained by applying the
per-modulus criterion `linearCongruence_solvable_iff_gcd_dvd` congruence by congruence; it holds for
arbitrary moduli `n i` and needs neither the non-vanishing nor the pairwise-coprimality
hypotheses. -/
theorem linearCongruenceSystem_gcd_dvd {ι : Type u} {n : ι → ℕ} {t : Finset ι} {aFam bFam : ι → ℤ}
    (h : ∃ z : ℤ, IsLinearCongruenceSystem n t aFam bFam z) :
    ∀ i ∈ t, (Int.gcd (aFam i) (n i) : ℤ) ∣ bFam i :=
  sorry

/-- Sufficiency direction of Exercise 2.4.3: under the source's setup — every modulus `n i` nonzero
and the moduli pairwise coprime over `t` — if `gcd(aFam i, n i) ∣ bFam i` for every `i ∈ t`, then
the linear congruence system has a solution `z ∈ ℤ`. The proof chooses for each modulus a `zᵢ` with
`aFam i * zᵢ ≡ bFam i [ZMOD n i]` using the per-modulus criterion
`linearCongruence_solvable_iff_gcd_dvd` and the divisibility hypothesis, then glues the residues
`zᵢ` by the Chinese remainder theorem `Ch2.exists_crtSolution`; the coefficients `aFam i` need
not be invertible modulo `n i`. -/
theorem linearCongruenceSystem_solution_of_gcd_dvd {ι : Type u} {n : ι → ℕ} {t : Finset ι}
    {aFam bFam : ι → ℤ} (hs : ∀ i ∈ t, n i ≠ 0)
    (pp : Set.Pairwise t (Function.onFun Nat.Coprime n))
    (hd : ∀ i ∈ t, (Int.gcd (aFam i) (n i) : ℤ) ∣ bFam i) :
    ∃ z : ℤ, IsLinearCongruenceSystem n t aFam bFam z :=
  sorry

/-- Exercise 2.4.3: let `{n i}` for `i ∈ t` be a pairwise relatively prime family of positive
integers, let `aFam i` and `bFam i` be arbitrary integers, and set `dᵢ := gcd(aFam i, n i)`. Then
there exists an integer `z` such that `aFam i * z ≡ bFam i [ZMOD n i]` for every `i ∈ t` if and only
if `dᵢ ∣ bFam i` for every `i ∈ t`. The two directions are
`linearCongruenceSystem_gcd_dvd` (necessity) and `linearCongruenceSystem_solution_of_gcd_dvd`
(existence, via the Chinese remainder theorem). -/
theorem linearCongruenceSystem_hasSolution_iff {ι : Type u} {n : ι → ℕ} {t : Finset ι}
    {aFam bFam : ι → ℤ} (hs : ∀ i ∈ t, n i ≠ 0)
    (pp : Set.Pairwise t (Function.onFun Nat.Coprime n)) :
    (∃ z : ℤ, IsLinearCongruenceSystem n t aFam bFam z) ↔
      ∀ i ∈ t, (Int.gcd (aFam i) (n i) : ℤ) ∣ bFam i :=
  sorry

/-- Bridge/view of Exercise 2.4.3 to the residue rings: under the source's setup, if the
divisibility conditions `gcd(aFam i, n i) ∣ bFam i` hold, the system has a solution `z ∈ ℤ`
that satisfies the `ZMod` equations `aFam i * z = bFam i` in `ZMod (n i)`, together with the
integer congruences `aFam i * z ≡ bFam i [ZMOD n i]`. This exposes the solution directly to
`ZMod`-based consumers while keeping the root owner on `ℤ`, as the source quantifies over an
integer `z`. -/
theorem linearCongruenceSystem_modEq_solution {ι : Type u} {n : ι → ℕ} {t : Finset ι}
    {aFam bFam : ι → ℤ} (hs : ∀ i ∈ t, n i ≠ 0)
    (pp : Set.Pairwise t (Function.onFun Nat.Coprime n))
    (hd : ∀ i ∈ t, (Int.gcd (aFam i) (n i) : ℤ) ∣ bFam i) :
    ∃ z : ℤ,
      (∀ i ∈ t, (aFam i : ZMod (n i)) * (z : ZMod (n i)) = (bFam i : ZMod (n i))) ∧
        ∀ i ∈ t, aFam i * z ≡ bFam i [ZMOD (n i : ℤ)] :=
  sorry

-- Canonical mathlib/project owners underlying Exercise 2.4.3: the integer congruence carrier and
-- its divisibility dictionary, the canonical gcd with its divisibility and Bezout lemmas, the
-- per-modulus cancellation owner, the finite-family Chinese remainder producers, the
-- pairwise-coprimality setup, and the chapter's CRT solution predicate.
#check Int.ModEq
#check Int.modEq_iff_dvd
#check Int.gcd_dvd_left
#check Int.gcd_dvd_right
#check Int.dvd_gcd
#check Int.gcd_dvd_iff
#check Int.ModEq.cancel_left_div_gcd
#check Nat.chineseRemainderOfFinset
#check Nat.chineseRemainder'
#check Nat.Coprime
#check Set.Pairwise
#check Function.onFun
#check CRT.IsCRTSolution
#check CRT.exists_crtSolution

end
