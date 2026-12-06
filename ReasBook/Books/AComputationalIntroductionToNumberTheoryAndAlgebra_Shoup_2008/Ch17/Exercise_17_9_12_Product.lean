/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_9_10

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_9_12_FFT
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Range

open Polynomial Finset

/-!
# FFT-based polynomial product (source Exercise 17.23, repo label Exercise 17.9.12)

Reusable Product foundation for `Ch17/Exercise_17_9_12.lean`. Over a commutative ring `R` with
`2_R ∈ R*`, the source pads `g, h ∈ R[X]` of length at most `ℓ` up to `2ⁿ` coefficients
(`2ℓ ≤ 2ⁿ < 4ℓ`), applies `FFT(n, ω; ·)` to both, multiplies pointwise, applies the scaled
inverse transform `2_R^{-n} · FFT(n, ω⁻¹; ·)`, and outputs `∑_{i=0}^{2ℓ-2} cᵢ Xⁱ`. The
certificates for `roundTrip` and `ω⁻¹` are `FFT.inverse_comp` and the explicit reverse tie-in
`hωInv : IsPrimitiveRoot omegaInv (2 ^ n)`; `hmul : ω * omegaInv = 1` alone does not make
`omegaInv` a primitive root.

The concrete data owners are `prodBound ℓ` (the output length `2ℓ-1`), `truncPoly ℓ`
(the output polynomial), `roundTrip` (transform, pointwise product, scaled inverse transform),
and `prodViaFFT` / `prodViaFFTOutput` (the algorithm on `zeroPad g ℓ` and `zeroPad h ℓ`).
`roundTrip_spec` records the inverse-transform identity at an explicit inverse root `omegaInv`
supplied with `hωInv : IsPrimitiveRoot omegaInv (2 ^ n)`, and `prodViaFFTOutput_eq_mul` the
source's correctness claim: the output coefficients in the retained range `i < prodBound ℓ`
agree with those of `g * h` (the output is truncated, so no full polynomial equality).

The source's padding hypothesis "`aᵢ = bᵢ = 0` for `i ≥ ℓ`" says the polynomials have length at
most `ℓ`; this is recorded faithfully as `natDegree < ℓ` in `prodViaFFTOutput_eq_mul`, where it
forces the coefficients of `g * h` of degree at least `ℓ` to vanish. The output
`truncPoly` keeps exactly the indices `i < prodBound ℓ = max (2 * ℓ - 1) 1`, i.e. `i ≤ 2ℓ-2`
for `ℓ ≥ 1`; the canonical coefficient anchor is `Polynomial.coeff_mul`.
-/

public section

namespace FFT

universe u

variable {R : Type u} [CommRing R] [DecidableEq R]

/-- The length of the source's output polynomial `∑_{i=0}^{2ℓ-2} cᵢ Xⁱ`, namely `2ℓ-1` for
`ℓ ≥ 1` and `1` (the empty product padded with a zero constant term) for `ℓ = 0`. This is the
canonical data owner of the output length. -/
def prodBound (ℓ : ℕ) : ℕ :=
  max (2 * ℓ - 2 + 1) 1

/-- Defining equation of the output length: `prodBound ℓ = max (2ℓ - 1) 1`. -/
theorem prodBound_def (ℓ : ℕ) : prodBound ℓ = max (2 * ℓ - 2 + 1) 1 :=
  sorry

/-- The source's output `∑_{i=0}^{2ℓ-2} cᵢ Xⁱ`: the polynomial whose `i`-th coefficient is that
of `q` for `i < prodBound ℓ` and `0` beyond. Explicit `R[X]`-valued data. -/
noncomputable def truncPoly (ℓ : ℕ) (q : R[X]) : R[X] :=
  ∑ i ∈ range (prodBound ℓ), C (q.coeff i) * X ^ i

/-- Unfolding companion for `truncPoly`: the `k`-th coefficient of the truncated polynomial is
`q.coeff k` for `k < prodBound ℓ` and `0` otherwise. -/
theorem truncPoly_coeff (ℓ : ℕ) (q : R[X]) (k : ℕ) :
    (truncPoly ℓ q).coeff k = if k < prodBound ℓ then q.coeff k else 0 :=
  sorry

/-- The source's pipeline "transform, multiply pointwise, scale by `2_R^{-n}` and apply the
inverse transform": `roundTrip n ω ω⁻¹ a = 2_R^{-n} · FFT(n, ω⁻¹; αᵢβᵢ)` with
`α = FFT(n, ω; a)`. The inverse root `omegaInv` and the scale `⅟(2 : R)^n` are explicit data,
the explicit form of the source's `ω⁻¹` (no instance switching). -/
noncomputable def roundTrip [Invertible (2 : R)] (n : ℕ) (ω omegaInv : R)
    (a : Fin (2 ^ n) → R) : Fin (2 ^ n) → R :=
  interpolate n omegaInv (⅟(2 : R) ^ n) (prodVectors (dft n ω a) (fun _ ↦ (1 : R)))

/-- Unfolding companion for `roundTrip`: the pipeline is the scaled inverse transform of the
pointwise product of `FFT(n, ω; a)` with the constant vector `1`, evaluated at powers of the
explicit inverse root `omegaInv`. -/
theorem roundTrip_apply [Invertible (2 : R)] (n : ℕ) (ω omegaInv : R)
    (a : Fin (2 ^ n) → R) :
    roundTrip n ω omegaInv a =
      interpolate n omegaInv (⅟(2 : R) ^ n)
        (prodVectors (dft n ω a) (fun _ ↦ (1 : R))) :=
  sorry

/-- The inverse-transform correctness used by the algorithm: `roundTrip` recovers its input when
`2_R ∈ R*`, `omegaInv` is a primitive `2ⁿ`-th root, and `omegaInv` is tied to `ω` by the
explicit inverse-root conditions `hmul : ω * omegaInv = 1` and `hωinv_mul : omegaInv * ω = 1`;
this is the source's "the scaled inverse FFT inverts the FFT". -/
theorem roundTrip_spec [Invertible (2 : R)] (n : ℕ) (ω omegaInv : R)
    (hω : ANTLocal.Ch17.FFT.PrimitiveTwoPowerRoot ω n)
    (hωInv : ANTLocal.Ch17.FFT.PrimitiveTwoPowerRoot omegaInv n)
    (hmul : ω * omegaInv = 1) (hωinv_mul : omegaInv * ω = 1) (a : Fin (2 ^ n) → R) :
    ∀ i, roundTrip n ω omegaInv a i = a i :=
  sorry

/-- The source's inverse root `omegaInv = ω⁻¹` satisfies the tie-in `ω * omegaInv = 1` used by
`roundTrip_spec`; this holds over a commutative group with zero. -/
theorem mul_inv_eq_one_of_inv {G : Type u} [CommGroupWithZero G] (ω omegaInv : G)
    (hω : ω ≠ 0) (h : omegaInv = ω⁻¹) : ω * omegaInv = 1 :=
  sorry

/-- The source's algorithm output vector: transforms the padded coefficient vectors of `g` and
`h`, multiplies pointwise, and applies the scaled inverse transform. Explicit `R`-valued data
`(c₀, …, c_{2ⁿ-1})`. -/
noncomputable def prodViaFFT [Invertible (2 : R)] (n ℓ : ℕ) (ω omegaInv : R)
    (g h : R[X]) : Fin (2 ^ n) → R :=
  interpolate n omegaInv (⅟(2 : R) ^ n)
    (prodVectors (dft n ω (zeroPad g ℓ)) (dft n ω (zeroPad h ℓ)))

/-- Unfolding companion for `prodViaFFT`: the output vector is the scaled inverse transform of
the pointwise product `αᵢβᵢ` of the two padded transforms. -/
theorem prodViaFFT_apply [Invertible (2 : R)] (n ℓ : ℕ) (ω omegaInv : R) (g h : R[X]) :
    prodViaFFT n ℓ ω omegaInv g h =
      interpolate n omegaInv (⅟(2 : R) ^ n)
        (prodVectors (dft n ω (zeroPad g ℓ)) (dft n ω (zeroPad h ℓ))) :=
  sorry

/-- The source's output polynomial `∑_{i=0}^{2ℓ-2} cᵢ Xⁱ`, where `cᵢ` is the `i`-th entry of
`prodViaFFT n ℓ ω omegaInv g h`. Explicit `R[X]`-valued data. -/
noncomputable def prodViaFFTOutput [Invertible (2 : R)] (n ℓ : ℕ) (ω omegaInv : R)
    (g h : R[X]) : R[X] :=
  truncPoly ℓ (∑ j : Fin (2 ^ n), C (prodViaFFT n ℓ ω omegaInv g h j) * X ^ (j : ℕ))

/-- Unfolding companion for `prodViaFFTOutput`: the output is the truncation of the polynomial
with coefficients `cᵢ` of the FFT product. -/
theorem prodViaFFTOutput_def [Invertible (2 : R)] (n ℓ : ℕ) (ω omegaInv : R) (g h : R[X]) :
    prodViaFFTOutput n ℓ ω omegaInv g h =
      truncPoly ℓ (∑ j : Fin (2 ^ n), C (prodViaFFT n ℓ ω omegaInv g h j) * X ^ (j : ℕ)) :=
  sorry

/-- The source's `cᵢ` for `i ≤ 2ℓ-2`: the `i`-th coefficient of the output polynomial is the
`i`-th entry of the FFT product vector. -/
theorem prodViaFFTOutput_coeff [Invertible (2 : R)] (n ℓ : ℕ) (ω omegaInv : R)
    (g h : R[X]) (i : ℕ) (hi : i < prodBound ℓ) (hin : i < 2 ^ n) :
    (prodViaFFTOutput n ℓ ω omegaInv g h).coeff i =
      prodViaFFT n ℓ ω omegaInv g h ⟨i, hin⟩ :=
  sorry

/-- Source Exercise 17.23 (correctness), in the source's truncation form: the FFT-based
algorithm computes the coefficients of `g * h` in the output range `i < prodBound ℓ` (`i ≤ 2ℓ-2`
for `ℓ ≥ 1`). The source's padding `2ℓ ≤ 2ⁿ < 4ℓ` is recorded as `hpad` and `hub`, the
inverse transform uses the supplied primitive root `omegaInv` (`hωInv`), and the source's
"length at most `ℓ`" as `hg : g.natDegree < ℓ` and `hh : h.natDegree < ℓ` (so `aᵢ = bᵢ = 0`
for `i ≥ ℓ`, and `ℓ = 0` forces both factors to be `0`). Equality with the full product
`g * h` would be false, since the output drops the coefficients of degree `≥ 2ℓ-1`. -/
theorem prodViaFFTOutput_eq_mul [Invertible (2 : R)] (n ℓ : ℕ) (ω omegaInv : R)
    (hω : ANTLocal.Ch17.FFT.PrimitiveTwoPowerRoot ω n)
    (hωInv : ANTLocal.Ch17.FFT.PrimitiveTwoPowerRoot omegaInv n)
    (hmul : ω * omegaInv = 1) (hωinv_mul : omegaInv * ω = 1)
    (hpad : 2 * ℓ ≤ 2 ^ n) (hub : 2 ^ n < 4 * ℓ)
    (g h : R[X]) (hg : g.natDegree < ℓ) (hh : h.natDegree < ℓ) :
    ∀ i < prodBound ℓ,
      (prodViaFFTOutput n ℓ ω omegaInv g h).coeff i = (g * h).coeff i :=
  sorry

/-- Companion coefficient form of the source's correctness claim, with the coefficient index and
its range membership as explicit parameters: `cᵢ = (g * h).coeff i` for `i < prodBound ℓ`. -/
theorem prodViaFFTOutput_coeff_eq_mul [Invertible (2 : R)] (n ℓ : ℕ) (ω omegaInv : R)
    (hω : ANTLocal.Ch17.FFT.PrimitiveTwoPowerRoot ω n)
    (hωInv : ANTLocal.Ch17.FFT.PrimitiveTwoPowerRoot omegaInv n)
    (hmul : ω * omegaInv = 1) (hωinv_mul : omegaInv * ω = 1)
    (hpad : 2 * ℓ ≤ 2 ^ n) (hub : 2 ^ n < 4 * ℓ)
    (g h : R[X]) (hg : g.natDegree < ℓ) (hh : h.natDegree < ℓ)
    (i : ℕ) (hi : i < prodBound ℓ) :
    (prodViaFFTOutput n ℓ ω omegaInv g h).coeff i = (g * h).coeff i :=
  sorry

/-- The recovery form of the source's padding: a polynomial of length `ℓ` is rebuilt from its
padded coefficient vector. This is a bridge to `zeroPad`, not a hypothesis of the correctness
theorem. -/
theorem eq_sum_C_zeroPad_of_natDegree_lt {g : R[X]} {ℓ : ℕ} (hg : g.natDegree < ℓ) :
    g = ∑ i : Fin ℓ, C (zeroPad g ℓ i) * X ^ (i : ℕ) :=
  sorry

end FFT

end
