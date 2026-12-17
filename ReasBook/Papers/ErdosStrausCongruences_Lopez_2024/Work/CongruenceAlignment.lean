/-
Authors: Yankun Wang
-/

import ErdosStrausCongruences_Lopez_2024.Work.Extensions

/-!
Source-facing exact-quotient bridges for the paper's Proposition 5.
All divisions below are accompanied by positivity and exact divisibility.
The iff concerns positive companion witnesses; no arbitrary floor quotient
is substituted for a nonintegral modulus.
-/

namespace ESExperiment

theorem typeB_equation_of_companion_linear {p d u v : ℕ}
    (hd : 0 < d) (hv : 0 < v)
    (h : u * (4 * d * v - 1) = p + v) :
    4*(d*(u*v)) = p+u+v := by
  have hpos : 0 < 4*d*v := Nat.mul_pos (Nat.mul_pos (by decide) hd) hv
  have hsplit : 4*d*v = (4*d*v-1)+1 := by omega
  calc
    4*(d*(u*v)) = u*(4*d*v) := by ring
    _ = u*((4*d*v-1)+1) := congrArg (fun a => u*a) hsplit
    _ = (p+v)+u := by rw [Nat.mul_add, Nat.mul_one, h]
    _ = p+u+v := by omega

/-- The two exact positive-witness equations have the same truth value. -/
theorem source_companion_equation_iff {p d u v : ℕ}
    (hd : 0 < d) (hu : 0 < u) (hv : 0 < v) :
    (u*(4*d*v-1) = p+v) ↔ (v*(4*d*u-1) = p+u) := by
  constructor
  · intro h
    exact typeB_equation_linear hd hu
      (typeB_equation_swap (typeB_equation_of_companion_linear hd hv h))
  · intro h
    exact typeB_equation_linear hd hv
      (typeB_equation_swap (typeB_equation_of_companion_linear hd hu h))

theorem source_typeB_modulus_pos {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    0 < 4*d*n-1 := by
  have hdn : 1 ≤ d*n := Nat.mul_pos hd hn
  have h4 := Nat.mul_le_mul_left 4 hdn
  rw [← Nat.mul_assoc] at h4
  omega

/-- A source-facing iff that retains both the congruence and its exact
companion quotient. Unlike an iff on arbitrary floor quotients, this has
the same positive witness data on its two sides. -/
theorem source_companion_congruence_iff {p d n u : ℕ}
    (hd : 0 < d) (hn : 0 < n) (hu : 0 < u) :
    ((4*d*n-1) ∣ p+n ∧ u = (p+n)/(4*d*n-1)) ↔
      ((4*d*u-1) ∣ p+u ∧ n = (p+u)/(4*d*u-1)) := by
  constructor
  · rintro ⟨hdiv, heq⟩
    have hlinear : u*(4*d*n-1) = p+n := by
      rw [heq]
      exact Nat.div_mul_cancel hdiv
    have hswap := (source_companion_equation_iff hd hu hn).mp hlinear
    refine ⟨⟨n, by simpa [Nat.mul_comm] using hswap.symm⟩, ?_⟩
    rw [← hswap]
    exact (Nat.mul_div_cancel n (source_typeB_modulus_pos hd hu)).symm
  · rintro ⟨hdiv, heq⟩
    have hlinear : n*(4*d*u-1) = p+u := by
      rw [heq]
      exact Nat.div_mul_cancel hdiv
    have hswap := (source_companion_equation_iff hd hu hn).mpr hlinear
    refine ⟨⟨u, by simpa [Nat.mul_comm] using hswap.symm⟩, ?_⟩
    rw [← hswap]
    exact (Nat.mul_div_cancel u (source_typeB_modulus_pos hd hn)).symm

/-- The second modulus displayed as a quotient in the source is integral. -/
theorem source_companion_modulus_dvd {p d n : ℕ}
    (hp : 0 < p) (hd : 0 < d) (hn : 0 < n)
    (h : (4 * d * n - 1) ∣ p + n) :
    (4*d*n-1) ∣ 4*d*p+1 := by
  refine ⟨4*d*SwapWitness p d n-1, ?_⟩
  simpa [Nat.mul_comm] using (swapWitness_modulus_product hp hd hn h).symm

theorem source_companion_modulus_quotient {p d n : ℕ}
    (hp : 0 < p) (hd : 0 < d) (hn : 0 < n)
    (h : (4 * d * n - 1) ∣ p + n) :
    (4*d*p+1)/(4*d*n-1) = 4*d*SwapWitness p d n-1 := by
  rw [← swapWitness_modulus_product hp hd hn h]
  exact Nat.mul_div_cancel _ (source_typeB_modulus_pos hd hn)

/-- Full source formulas, the companion congruence, cyclic reconstruction,
and the same actual unit-fraction solution are connected in one interface. -/
theorem source_companion_data {p d n : ℕ}
    (hp : 0 < p) (hd : 0 < d) (hn : 0 < n)
    (h : (4 * d * n - 1) ∣ p + n) :
    let u := (p+n)/(4*d*n-1)
    let q' := (4*d*p+1)/(4*d*n-1)
    0 < u ∧ 0 < q' ∧
      u*(4*d*n-1) = p+n ∧
      q' = 4*d*u-1 ∧
      (4*d*n-1)*q' = 4*d*p+1 ∧
      q' ∣ p+u ∧
      (p+u)/q' = n ∧
      Solution p (d*u*n) (d*u*p) (d*n*p) ∧
      List.Perm [d*u*n,d*u*p,d*n*p] [d*n*u,d*n*p,d*u*p] := by
  obtain ⟨hu, he⟩ := swapWitness_spec hp hd hn h
  have hq := source_companion_modulus_quotient hp hd hn h
  change (4*d*p+1)/(4*d*n-1) = 4*d*SwapWitness p d n-1 at hq
  dsimp only
  change 0 < SwapWitness p d n ∧ _
  refine ⟨hu, ?_, Nat.div_mul_cancel h, hq, ?_, ?_, ?_,
    typeBWith_solution hp hd hu hn he, ?_⟩
  · rw [hq]
    exact source_typeB_modulus_pos hd hu
  · rw [hq]
    simpa [Nat.mul_comm] using swapWitness_modulus_product hp hd hn h
  · rw [hq]
    exact swapWitness_congruence hp hd hn h
  · rw [hq]
    exact swapWitness_involutive hp hd hn h
  · change List.Perm
      [d*SwapWitness p d n*n,d*SwapWitness p d n*p,d*n*p]
      [d*n*SwapWitness p d n,d*n*p,d*SwapWitness p d n*p]
    have hc : d*n*SwapWitness p d n = d*SwapWitness p d n*n := by ring
    rw [hc]
    exact List.Perm.cons _ (List.Perm.swap _ _ [])

/-- The paper's two specializations, retaining natural parameters. -/
theorem source_polynomial_specializations (x y t : ℕ) :
    SourcePolynomial.R x y t 1 = SourcePolynomial.P x y t ∧
      SourcePolynomial.R 1 y t x = SourcePolynomial.Q x y t :=
  ⟨SourcePolynomial.R_at_one x y t, SourcePolynomial.R_first_one x y t⟩

theorem source_polynomial_middle_one (x t z : ℕ) :
    SourcePolynomial.R x 1 t z =
      (4*(x:ℤ)*z-1)*(3+4*(t:ℤ))-4*(x:ℤ)^2 :=
  SourcePolynomial.R_middle_one x t z

/-- Preserve the source's explicit family for every t, rather than only
its consequence that arbitrarily large suitable pairs exist. -/
theorem source_explicit_polynomial_pair (s t : ℕ) (_hs : 1 ≤ s) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      (a:ℤ) = SourcePolynomial.P 1 ((s:ℤ)+1) t ∧
      (b:ℤ) = SourcePolynomial.S 1 ((s:ℤ)+1) t ∧
      a % 4 = 1 ∧ b % 4 = 1 ∧ b = a+4*s ∧ HasES a ∧ HasES b := by
  obtain ⟨hl, hu, he⟩ := pair_residue_distance s t
  refine ⟨PairLower s t, PairUpper s t, ?_, ?_,
    SourcePolynomial.pair_lower_is_P s t, SourcePolynomial.pair_upper_is_S s t,
    hl, hu, he, pair_lower_hasES s t, pair_upper_hasES s t⟩
  · dsimp [PairLower]
    omega
  · dsimp [PairUpper, PairLower]
    omega

end ESExperiment
