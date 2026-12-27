/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Lemma_4_25_OddPrimeFactorization

/-! # Lemma 4.10 · Keune, *Number Fields* -/

@[expose] public section

namespace Int

namespace OddPrimeFactorization

theorem exists_unique (n : ℤ) (hn : n ≠ 0) :
    ∃ F : OddPrimeFactorization n, ∀ G : OddPrimeFactorization n, G = F :=
  ⟨oddPrimeFactorization n hn, fun G => eq_of_neZero hn G _⟩

end OddPrimeFactorization

end Int
