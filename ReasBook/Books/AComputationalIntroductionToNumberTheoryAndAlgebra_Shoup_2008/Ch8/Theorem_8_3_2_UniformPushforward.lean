/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_2_Distribution
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Proposition_8_3_1_Regular
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Proposition_8_3_1

/-!
# Uniform pushforward at the distribution layer

Reusable distribution-layer facts behind Theorem 8.5 of *A Computational Introduction to Number
Theory and Algebra* (item label Theorem 8.3.2): pushing the uniform distribution `PMF.uniformOfFintype`
along a surjective regular map again gives the uniform distribution, and the distribution `P_X` of a
random variable commutes with composition by an additive homomorphism. These declarations are
independent of the finite abelian group structure of the source theorem and are imported directly by
later items that need them.
-/

open MeasureTheory ProbabilityTheory

open scoped ENNReal

universe u v w

@[expose] public section

namespace PMF

/-- **Core uniform pushforward.** If `f : S → T` is a surjective regular map between finite nonempty
types, then pushing the uniform distribution on `S` forward along `f` yields the uniform
distribution on `T`: `map f (uniformOfFintype S) = uniformOfFintype T`. -/
theorem uniformOfFintype_map_of_surjective_regular {S : Type u} {T : Type v} [Fintype S]
    [Fintype T] [Nonempty S] [Nonempty T] {f : S → T} (hf : Function.Surjective f)
    (hreg : Function.Regular f) :
    PMF.map f (PMF.uniformOfFintype S) = PMF.uniformOfFintype T := by
      classical
      ext t
      let c := (f ⁻¹' {t}).ncard
      have hcard (j : T) : (Finset.univ.filter (fun x : S => f x = j)).card = c := by
        have he : (↑(Finset.univ.filter (fun x : S => f x = j)) : Set S) = f ⁻¹' {j} := by
          ext x
          simp
        rw [← Set.ncard_coe_finset, he]
        exact hreg j (hf j) t (hf t)
      have htotal : Fintype.card S = Fintype.card T * c := by
        rw [← Finset.card_univ (α := S)]
        rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (by simp)]
        rw [Finset.sum_const_nat (fun j _ => hcard j), Finset.card_univ]
      have hc : (c : ℝ≥0∞) ≠ 0 := by
        intro he
        have hz : c = 0 := by exact_mod_cast he
        rw [hz, mul_zero] at htotal
        exact Fintype.card_ne_zero htotal
      rw [PMF.map_apply, tsum_fintype]
      simp_rw [PMF.uniformOfFintype_apply, eq_comm (a := t)]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard t, htotal]
      push_cast
      calc
        (c : ℝ≥0∞) * ((Fintype.card T : ℝ≥0∞) * c)⁻¹ =
            (1 * (c : ℝ≥0∞)) / ((Fintype.card T : ℝ≥0∞) * c) := by rw [one_mul, div_eq_mul_inv]
        _ = ((Fintype.card T : ℝ≥0∞))⁻¹ := by
          rw [ENNReal.mul_div_mul_right _ _ hc (ENNReal.natCast_ne_top c), one_div]

end PMF

namespace ProbabilityTheory

/-- The distribution of a composed random variable is the pushforward of the distribution:
`rvDist (rho ∘ X) p = PMF.map rho (rvDist X p)`, the distribution-layer form of `PMF.map_comp`. -/
theorem rvDist_comp_addMonoidHom {Ω : Type u} {G : Type v} {G' : Type w} [AddMonoid G]
    [AddMonoid G'] (p : PMF Ω) (X : Ω → G) (rho : G →+ G') :
    rvDist (fun ω ↦ rho (X ω)) p = (rvDist X p).map rho := by
      unfold rvDist
      exact (PMF.map_comp X p rho).symm

end ProbabilityTheory

end
