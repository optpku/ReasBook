/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_6_4
@[expose] public section
open Polynomial
namespace ANTLocal.Ch18
theorem full_minpoly_iff_top_primary_components {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] (t : Module.End F V) (h : minpoly F t ≠ 0)
    {r : ℕ} (f : Fin r → F[X]) (e : Fin r → ℕ)
    (hf : ∀ i, (f i).Monic ∧ Irreducible (f i) ∧ 0 < e i)
    (hd : Function.Injective f) (hfac : minpoly F t = ∏ i, f i ^ e i) (v : V) :
    vectorMinpoly t v = minpoly F t ↔
      ∀ i, (aeval t ((minpoly F t) /ₘ (f i))) v ≠ 0 := by sorry
end ANTLocal.Ch18
