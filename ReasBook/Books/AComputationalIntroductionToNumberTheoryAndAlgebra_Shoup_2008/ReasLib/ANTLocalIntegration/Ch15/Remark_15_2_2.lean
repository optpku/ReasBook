/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Remark_15_2_2_Uniforms

/-!
# Remark 15.2.2: the product `β δ` and the `q`-power law

Shoup, §15.2. For `β` uniform on the order-`q` subgroup `G = Subgroup.zpowers γ ≤ Z_p^*` and `δ`
uniform on `H = (powMonoidHom q).range ≤ Z_p^*`, chosen independently, the product `β * δ` is
uniform on `Z_p^*`; and, since `H` is the image of the `q`-power map, `δ̂ ^ q` with `δ̂` uniform
in `Z_p^*` is uniform on `H`.

The setup `Ch15.SedlUnitSetup`, the product equivalence `mulEquiv`, and the explicit mass
functions are owned by `Ch15.Remark_15_2_2_Uniforms`; the declarations below are the
source-facing entries.
-/

public section

namespace Ch15

/-- Remark 15.2.2 (1): the multiplication map `G × H → Z_p^*`, `(β, δ) ↦ β * δ`, is a bijection
of `G × H` onto `Z_p^*` (as a group equivalence). -/
noncomputable def SedlUnitSetup.productMap {p q : ℕ} [NeZero p] (S : SedlUnitSetup p q) :
    S.G × S.H ≃* (ZMod p)ˣ :=
  S.mulEquiv

/-- Remark 15.2.2 (2): if `β` is chosen uniformly from `G` and `δ` uniformly from `H`,
independent of `β`, then `β * δ` is uniformly distributed over `Z_p^*`. -/
theorem SedlUnitSetup.uniformProduct_law {p q : ℕ} [NeZero p] (S : SedlUnitSetup p q)
    [Fintype S.G] [Fintype S.H] :
    S.uniformProduct = PMF.uniformOfFintype (ZMod p)ˣ :=
  S.uniformProduct_eq

/-- Remark 15.2.2 (3): since `H` is the image of the `q`-power map on `Z_p^*`, choosing `δ̂`
uniformly in `Z_p^*` and setting `δ := δ̂ ^ q` generates a uniform random element of `H`. -/
theorem SedlUnitSetup.uniformHOfSource_law {p q : ℕ} [NeZero p] (S : SedlUnitSetup p q)
    [Fintype S.H] :
    S.uniformPullback = PMF.uniformOfFintype S.H :=
  S.uniformHOfSource

end Ch15

end
