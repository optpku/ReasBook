/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.MatrixEncoding
public import Mathlib.Algebra.Polynomial.Eval.Defs
/-! A deterministic quadratic-root algorithm supplied with a nonresidue.
The nonzero polynomial assumption is the source's 0≤deg f; the zero
polynomial, with p roots, is excluded from the degree≤2 input promise. -/
@[expose] public section
namespace ANTLocal.Ch12.QuadraticRoots
open Polynomial ANTLocal.IntRAM
theorem all_roots_polynomial_time :
    ∃ code : Program, ∃ C d storeC storeD : ℕ, 0 < C ∧
      ∀ p : ℕ, ∀ hp : p.Prime, p ≠ 2 →
        ∀ γ : ZMod p, IsUnit γ → ¬ IsSquare γ →
          ∀ f : (ZMod p)[X], f ≠ 0 → f.natDegree ≤ 2 →
            ∃ roots : List (ZMod p), roots.Nodup ∧
              (∀ a, a ∈ roots ↔ f.eval a = 0) ∧
              ComputesWithin code
                ([(p:ℤ),(γ.val:ℤ)] ++
                  (List.range 3).map (fun i => ((f.coeff i).val:ℤ)))
                (roots.map (fun a => (a.val:ℤ)))
                ((C * bitLength (p:ℤ)^d : ℕ):ℝ) storeC storeD := by sorry
end ANTLocal.Ch12.QuadraticRoots
