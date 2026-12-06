/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_9_10

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Range
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Remark_17_1_2_PolyLen

open Polynomial Finset

/-!
# The FFT / discrete Fourier transform owner (source §17.6)

Reusable foundation for `Ch17/Exercise_17_9_12.lean` (source Exercise 17.23, repo label
Exercise 17.9.12) and for the later §17.6/§17.9 FFT items. Shoup §17.6 fixes an integer
`n ≥ 0` and a ring `R`, and calls `ω ∈ R` a *primitive `2ⁿ`-th root of unity* when `n ≥ 1`
and `ω^(2ⁿ) = -1_R`, or `n = 0` and `ω = 1_R`; if `2_R ≠ 0_R` then `ω` has multiplicative
order `2ⁿ`. For such `ω` the source defines the `R`-linear map

> `E_{n,ω} : R^{×2ⁿ} → R^{×2ⁿ}`, `(a₀, …, a_{2ⁿ-1}) ↦ (g(1_R), g(ω), …, g(ω^{2ⁿ-1}))`,
> where `g := ∑_{i=0}^{2ⁿ-1} aᵢ Xⁱ ∈ R[X]`.

This module owns that datum as a bundled object. `FFTSetup R n ω` carries the noncanonical
choice of a primitive root `ω` of order `2ⁿ` (`hω : IsPrimitiveRoot ω (2^n)`) together with
its evaluation map `dft`. The subsequent §17.6-schedule data — the zero-padded coefficient
vector `zeroPad`, the pointwise product `prodVectors`, the scaled inverse transform
`interpolate`, the recursion `recFFT`, and the inverse/orthogonality identity `inverse_comp`
— are stated as companion API. Everything is over an arbitrary `CommRing R` with decidable
equality; `2_R ∈ R*` (used to clear the `2ⁿ` factor) is the ambient assumption
`[Invertible (2 : R)]`.
-/

public section

namespace FFT

universe u

variable {R : Type u} [CommRing R] [DecidableEq R]

/-- The source's FFT datum of §17.6: an integer `n`, a value `ω ∈ R`, and the proof that `ω`
is a primitive `2ⁿ`-th root of unity (`IsPrimitiveRoot ω (2^n)`). This is the noncanonical
choice driving the evaluation map `dft` and, through it, the product algorithm of Exercise
17.23. It carries genuine data (`n`, `ω`) and one `Prop`-valued field (the root-of-unity
condition); it is a plain structure with a `mkFFTSetup` floor and registers no instance. -/
structure FFTSetup (R : Type u) [CommRing R] (n : ℕ) (ω : R) where
  /-- The integer `n` of the source's `ω ∈ R` a primitive `2ⁿ`-th root of unity. -/
  node : ℕ
  /-- The primitive `2ⁿ`-th root of unity `ω ∈ R`. -/
  root : R
  /-- The source's condition that `ω` is a primitive `2ⁿ`-th root of unity. -/
  hω : IsPrimitiveRoot root (2 ^ node)

/-- Structure floor for `FFTSetup`: build the FFT datum from the source's explicit data — the
integer `n`, the root of unity `ω`, and the proof `IsPrimitiveRoot ω (2^n)`. No instance
declaration or registration mentions `FFTSetup`; the datum is passed as an explicit
parameter. -/
def mkFFTSetup (n : ℕ) (ω : R) (hω : IsPrimitiveRoot ω (2 ^ n)) : FFTSetup R n ω where
  node := n
  root := ω
  hω := hω

/-- Companion unfolding equation for the structure floor: the `ω` of `mkFFTSetup n ω hω` is
exactly the supplied root of unity. -/
theorem mkFFTSetup_root (n : ℕ) (ω : R) (hω : IsPrimitiveRoot ω (2 ^ n)) :
    (mkFFTSetup n ω hω).root = ω :=
  sorry

/-- Companion unfolding equation for the structure floor: the `n` of `mkFFTSetup n ω hω` is
exactly the supplied integer. -/
theorem mkFFTSetup_node (n : ℕ) (ω : R) (hω : IsPrimitiveRoot ω (2 ^ n)) :
    (mkFFTSetup n ω hω).node = n :=
  sorry

/-- The source's Fourier transform `E_{n,ω}` of §17.6: the `R`-linear map sending the vector
`(a₀, …, a_{2ⁿ-1})` to `(g(1_R), g(ω), …, g(ω^{2ⁿ-1}))`, where `g := ∑_{i} aᵢ Xⁱ`. This is
the function `FFT(n, ω; a₀, …, a_{2ⁿ-1})` computed by the recursive algorithm of Exercise
17.22, presented here as explicit `Type`-valued data. -/
noncomputable def dft (n : ℕ) (ω : R) (a : Fin (2 ^ n) → R) : Fin (2 ^ n) → R :=
  fun i ↦ (∑ j : Fin (2 ^ n), C (a j) * X ^ (j : ℕ)).eval (ω ^ (i : ℕ))

/-- Unfolding companion for `dft`: the `i`-th transform value is the evaluation at `ω^i` of the
polynomial `g := ∑_{j} aⱼ Xʲ` formed from the coefficient vector — the source's defining
equation for `E_{n,ω}`. -/
theorem dft_apply (n : ℕ) (ω : R) (a : Fin (2 ^ n) → R) (i : Fin (2 ^ n)) :
    dft n ω a i = (∑ j : Fin (2 ^ n), C (a j) * X ^ (j : ℕ)).eval (ω ^ (i : ℕ)) :=
  sorry

/-- Unfolding companion for `mkFFTSetup` at the evaluation map: applying the transform built
from `mkFFTSetup n ω hω` to a coefficient vector evaluates the associated polynomial at the
powers of the supplied root of unity. -/
theorem mkFFTSetup_dft (n : ℕ) (ω : R) (hω : IsPrimitiveRoot ω (2 ^ n))
    (a : Fin (2 ^ n) → R) (i : Fin (2 ^ n)) :
    dft n ω a i = (∑ j : Fin (2 ^ n), C (a j) * X ^ (j : ℕ)).eval (ω ^ (i : ℕ)) :=
  sorry

/-- The source's constant `1_R` (the value `ω⁰ = ω^0` at which `E_{n,ω}` evaluates `g` in its
first coordinate), recorded as explicit data so the recursive FFT schedule can refer to it. -/
def oneVal (R : Type u) [CommRing R] : R := 1

/-- The source's pointwise product `(γ₀, …, γ_{2ⁿ-1}) ← (α₀β₀, …, α_{2ⁿ-1}β_{2ⁿ-1})` of the
two transform vectors. Explicit `R`-valued data. -/
def prodVectors {M : ℕ} (α β : Fin M → R) : Fin M → R :=
  fun i ↦ α i * β i

/-- Unfolding companion for `prodVectors`: the `i`-th entry of the pointwise product is `αᵢβᵢ`,
the source's `γᵢ = αᵢβᵢ`. -/
theorem prodVectors_apply {M : ℕ} (α β : Fin M → R) (i : Fin M) :
    prodVectors α β i = α i * β i :=
  sorry

/-- The source's zero-padded coefficient vector `(a₀, …, a_{2ⁿ-1})` of a polynomial `g`: the
`i`-th entry is `g.coeff i` for `i < ℓ` and `0` for `i ≥ ℓ`, matching the source's "`aᵢ` and
`bᵢ` are zero for `i ≥ ℓ`". Explicit `R`-valued data. (The source's index range is
`i = 0, …, 2ⁿ-1`, realized by the `Fin (2^n)` indexing.) -/
def zeroPad (g : R[X]) (ℓ : ℕ) {N : ℕ} : Fin N → R :=
  fun i ↦ if (i : ℕ) < ℓ then g.coeff (i : ℕ) else 0

/-- Unfolding companion for `zeroPad`: the `i`-th padded coefficient is `g.coeff i` when `i < ℓ`
and `0` otherwise — the source's padding convention. -/
theorem zeroPad_coeff (g : R[X]) (ℓ : ℕ) {N : ℕ} (i : Fin N) :
    zeroPad g ℓ i = if (i : ℕ) < ℓ then g.coeff (i : ℕ) else 0 :=
  sorry

/-- The source's scaled inverse transform `(c₀, …, c_{2ⁿ-1}) ← 2_R^{-n} · FFT(n, ω^{-1}; γ₀,
…, γ_{2ⁿ-1})`: the evaluation map at the powers of `ω⁻¹`, rescaled by the explicit factor
`2_R^{-n}`. The scale `sInv` is passed as explicit data so no `Invertible`-instance switching
is needed inside the definition. -/
noncomputable def interpolate (n : ℕ) (omegaInv : R) (sInv : R) (γ : Fin (2 ^ n) → R) :
    Fin (2 ^ n) → R :=
  fun i ↦ sInv * (∑ j : Fin (2 ^ n), C (γ j) * X ^ (j : ℕ)).eval (omegaInv ^ (i : ℕ))

/-- Unfolding companion for `interpolate`: the `i`-th interpolated value is `2_R^{-n}` times
the evaluation at `(ω⁻¹)^i` of `∑_{j} γⱼ Xʲ` — the source's scaled inverse-transform step. -/
theorem interpolate_apply (n : ℕ) (omegaInv : R) (sInv : R) (γ : Fin (2 ^ n) → R)
    (i : Fin (2 ^ n)) :
    interpolate n omegaInv sInv γ i =
      sInv * (∑ j : Fin (2 ^ n), C (γ j) * X ^ (j : ℕ)).eval (omegaInv ^ (i : ℕ)) :=
  sorry

/-- The source's recursive FFT schedule of Exercise 17.22, packaged as a recursive map.
`recFFT n ω hω a` returns `a₀` when `n = 0`, and otherwise splits the input into its
even/odd-indexed halves, recurses at the primitive `2^{n-1}`-th root `ω²`, and recombines via
`γᵢ = αᵢ + βᵢωⁱ`, `γ_{i+2^{n-1}} = αᵢ - βᵢωⁱ`. This is the concrete top-level algorithm whose
cost Exercise 17.23 argues; the root-of-unity proof is an explicit argument `hω` so the
recursion is well-founded on `n`. -/
noncomputable def recFFT : (m : ℕ) → (ω : R) → IsPrimitiveRoot ω (2 ^ m) →
    (Fin (2 ^ m) → R) → (Fin (2 ^ m) → R)
  | 0, _, _, a => a
  | m + 1, ω, hω, a =>
      fun i =>
        let hω2 : IsPrimitiveRoot (ω ^ 2) (2 ^ m) :=
          ⟨by
              rw [← pow_mul]
              conv_lhs => rw [show 2 * 2 ^ m = 2 ^ (m + 1) by rw [pow_succ, Nat.mul_comm]]
              exact hω.pow_eq_one,
            fun l hl ↦ by
              rw [← pow_mul] at hl
              have hdiv : 2 ^ (m + 1) ∣ 2 * l := (hω.pow_eq_one_iff_dvd (2 * l)).mp hl
              rw [pow_succ, Nat.mul_comm] at hdiv
              exact Nat.dvd_of_mul_dvd_mul_left (show 0 < 2 by norm_num) hdiv⟩
        let α := recFFT m (ω ^ 2) hω2 (fun j ↦ a ⟨2 * (j : ℕ), by sorry⟩)
        let β := recFFT m (ω ^ 2) hω2 (fun j ↦ a ⟨2 * (j : ℕ) + 1, by sorry⟩)
        if h : (i : ℕ) < 2 ^ m then α ⟨i, h⟩ + β ⟨i, h⟩ * ω ^ (i : ℕ)
        else α ⟨(i : ℕ) - 2 ^ m, by sorry⟩ - β ⟨(i : ℕ) - 2 ^ m, by sorry⟩ * ω ^ ((i : ℕ) - 2 ^ m)

/-- The correctness of the recursive FFT schedule: `recFFT` computes the source's transform
`E_{n,ω}`. This is Exercise 17.22's "this algorithm correctly computes `E_{n,ω}`", recorded as
a companion so Exercise 17.23's pipeline can be read as the textbook's `FFT(n, ω; …)`. -/
theorem recFFT_eq_dft (n : ℕ) (ω : R) (hω : IsPrimitiveRoot ω (2 ^ n))
    (hsource : ANTLocal.Ch17.FFT.PrimitiveTwoPowerRoot ω n)
    (a : Fin (2 ^ n) → R) :
    recFFT n ω hω a = dft n ω a :=
  sorry

/-- The inverse/orthogonality identity of Exercise 17.21(e), in the scaled interpolation form
used to invert the pipeline: for `2_R ∈ R*`, applying `E_{n,ω}` and then the scaled transform
`2_R^{-n} · E_{n,ω⁻¹}` returns the input vector. Concretely, with `α` the transform of `a`
and `γ := prodVectors α (fun _ ↦ 1)`, the interpolated vector `interpolate n ω sInv γ` with
`sInv = 2_R^{-n}` recovers `a`; this is the source's `M_{2ⁿ}^{-1} ∘ E_{n,ω⁻¹}` inverse. The
factor `2_R^{-n}` is supplied as explicit data `sInv` (no instance switching); the hypothesis
`hs` ties it to `⅟(2 : R)^n`. -/
theorem inverse_comp [Invertible (2 : R)] (n : ℕ) (ω omegaInv : R)
    (hω : ANTLocal.Ch17.FFT.PrimitiveTwoPowerRoot ω n) (hinv : ω*omegaInv=1)
    (sInv : R) (hs : sInv = ⅟(2 : R) ^ n)
    (a : Fin (2 ^ n) → R) :
    let α : Fin (2 ^ n) → R := dft n ω a
    let γ : Fin (2 ^ n) → R := prodVectors α (fun _ ↦ (1 : R))
    let c : Fin (2 ^ n) → R := interpolate n omegaInv sInv γ
    ∀ i, c i = a i :=
  sorry

end FFT

-- Canonical anchors for this FFT owner: the primitive-root predicate, the polynomial
-- evaluation map, the product-coefficient identity, and the chapter's polynomial length.
#check IsPrimitiveRoot
#check Polynomial.eval
#check Polynomial.coeff_mul
#check PolyQuotient.polyLen



end
