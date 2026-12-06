/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Int.ModEq

/-!
# Chinese-remainder recombination for Algorithm 4.8.1

The first step of Algorithm 4.8.1 combines Bob's received residues `b i` into an integer
`0 ≤ b < ∏ i, n i` with `b ≡ b i (mod n i)`. This module owns the source residue map and the
canonical, choice-free Chinese-remainder value used by the decoder.
-/

public section

namespace CRTWithErrors

/-- The source's residue of the received integer `b i` modulo `n i`: the representative in
`[0, n i)` used as the input of the Chinese remainder combination. -/
def natResidue {ι : Type u} (n : ι → ℕ) (b : ι → ℤ) (i : ι) : ℕ :=
  (b i % (n i : ℤ)).toNat

/-- The canonical Chinese-remainder combination of the residues `natResidue n b i` in `[0, n)`
whenever the moduli `n i` are positive and pairwise coprime. -/
def recombination {ι : Type u} [Fintype ι] (n : ι → ℕ) (b : ι → ℤ)
    (h : ∀ i, 0 < n i) (hc : Pairwise (fun i j ↦ (n i).Coprime (n j))) : ℕ :=
  Nat.chineseRemainderOfFinset (natResidue n b) n Finset.univ
    (fun i _ ↦ (h i).ne') (fun _ _ _ _ hij ↦ hc hij)

/-- The recombination value is congruent to each received residue modulo the corresponding
modulus. -/
theorem recombination_congruent {ι : Type u} [Fintype ι] (n : ι → ℕ) (b : ι → ℤ)
    (h : ∀ i, 0 < n i) (hc : Pairwise (fun i j ↦ (n i).Coprime (n j))) (i : ι) :
    (recombination n b h hc : ℤ) ≡ b i [ZMOD (n i : ℤ)] :=
  sorry

/-- The recombination value lies in the source's range `0 ≤ b < n`. -/
theorem recombination_lt_prod {ι : Type u} [Fintype ι] (n : ι → ℕ) (b : ι → ℤ)
    (h : ∀ i, 0 < n i) (hc : Pairwise (fun i j ↦ (n i).Coprime (n j))) :
    recombination n b h hc < ∏ i, n i :=
  sorry

end CRTWithErrors
