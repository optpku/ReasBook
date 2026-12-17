/-
Authors: Yankun Wang
-/

import ErdosStrausCongruences_Lopez_2024.Work.Extensions

namespace ESExperiment

/-- Theorem 10: arbitrary finite runs.  The factorial part follows the source's
argument, with the actual varying witnesses u=2*d-1 and v=2*d made explicit. -/
theorem arbitrary_consecutive_ES (L : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ j : ℕ, j < L → HasES (a+j) := by
  let D := L+1
  let N := 2*D
  let K := N.factorial
  let a := 4*(K-D)+1
  have hD : 0 < D := by dsimp [D]; omega
  have hNK : N ≤ K := Nat.self_le_factorial N
  have h2DK : 2*D ≤ K := by simpa only [N] using hNK
  have hDK : D ≤ K := by omega
  refine ⟨a, by dsimp [a]; omega, ?_⟩
  intro j hj
  let n := a+j
  have hn : 0 < n := by dsimp [n, a]; omega
  change HasES n
  by_cases heven : n % 2 = 0
  · have hn2 : n = 2*(n/2) := by omega
    have hhalf : 0 < n/2 := by omega
    rw [hn2]
    exact even_hasES (n/2) hhalf
  · have hres : n % 4 = 1 ∨ n % 4 = 3 := by omega
    rcases hres with hres | hres
    · let k := n/4
      have hnk : n = 4*k+1 := by dsimp [k]; omega
      have hjD : j < D := by dsimp [D]; omega
      have hna : n = 4*(K-D)+1+j := by rfl
      have hkK : k < K := by omega
      have hkl : K-D ≤ k := by omega
      have hd : 0 < K-k := by omega
      have hdN : 2*(K-k) ≤ N := by dsimp [N]; omega
      have hf := factorial_interval_hasES N (K-k) hd hdN
      have hcancel : N.factorial-(K-k) = k := by change K-(K-k)=k; omega
      rw [hcancel] at hf
      rw [hnk]
      exact hf
    · have hn3 : n = 4*(n/4)+3 := by omega
      rw [hn3]
      exact fourKAddThree_hasES (n/4)

end ESExperiment
