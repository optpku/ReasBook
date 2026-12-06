/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_6_2_CollisionBound
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_6_1_Setup

/-!
# `Theorem 8.6.2`: the collision probability bound in the balls-and-bins experiment

Source Theorem 8.26: if `{X_i}_{i ∈ I}` is a pairwise independent family of random variables, each
uniformly distributed over the bin set `S` of size `m`, and `n = |I|`, then the probability of a
collision `𝒞` — that `X i = X j` for some distinct `i, j ∈ I` — satisfies

`P [𝒞] ≤ n (n - 1)/(2m)`.

The proof sums the pair probabilities `P [X i = X j] = 1/m` (Theorem 8.6.1) over the set
`I^(2) = {J ⊆ I : |J| = 2}` of unordered pairs of distinct balls and applies Boole's inequality.
The reusable layers live in `Ch8.Theorem_8_6_2_CollisionBound`: the pair count `nodeCount`, the pair
events `collisionPair`, the pair sum `collisionPairSum`, and the intermediate estimate
`collisionProbability_le_nodeCount`.
-/

open MeasureTheory

public section

universe u

namespace BallsAndBins

variable {Ω : Type u} [MeasurableSpace Ω]

/-- `Theorem 8.6.2` (source Theorem 8.26). In the balls-and-bins experiment `B : Setup Ω` with
`n = |I|` balls and `m = |S| > 0` bins, if each coordinate `X i` is measurable and uniformly
distributed over `S`, and the family `{X_i}_{i ∈ I}` is pairwise independent, then the probability
of a collision `𝒞` is at most `n (n - 1)/(2m)`:
`P [𝒞] ≤ ((n * (n - 1) : ℕ) : ENNReal) * (2 * m : ENNReal)⁻¹`. -/
theorem collisionProbability_le_card (B : Setup Ω) (hmeas : ∀ i, Measurable (B.X i))
    (hUnif : B.IsUniform) (hPair : B.IsPairwiseIndependent)
    [MeasurableSingletonClass B.S] [Nonempty B.S] :
    B.P B.collision ≤
      ((Fintype.card B.I * (Fintype.card B.I - 1) : ℕ) : ENNReal) *
        (2 * Fintype.card B.S : ENNReal)⁻¹ := by
          classical
          let J := {p : Sym2 B.I // ¬ p.IsDiag}
          let E : J → Set Ω := fun p => {w | ∃ a b : B.I, p.val = Sym2.mk a b ∧ B.X a w = B.X b w}
          have hE (a b : B.I) (hab : a ≠ b) :
              E ⟨Sym2.mk a b, fun h => hab (Sym2.mk_isDiag_iff.mp h)⟩ = {w | B.X a w = B.X b w} := by
            ext w
            refine ⟨?_, fun hw => ⟨a,b,rfl,hw⟩⟩
            rintro ⟨i,j,he,hw⟩
            have he' : Sym2.mk a b = Sym2.mk i j := he
            obtain ha | hb := (Sym2.mk_eq_mk_iff (p := (a,b)) (q := (i,j))).mp he'
            · have h1 := congrArg Prod.fst ha
              have h2 := congrArg Prod.snd ha
              exact (congrArg (fun k => B.X k w) h1).trans (hw.trans (congrArg (fun k => B.X k w) h2).symm)
            · have h1 := congrArg Prod.fst hb
              have h2 := congrArg Prod.snd hb
              exact (congrArg (fun k => B.X k w) h1).trans (hw.symm.trans (congrArg (fun k => B.X k w) h2).symm)
          have hU : B.collision = ⋃ p, E p := by
            unfold Setup.collision
            ext w
            constructor
            · rintro ⟨a,b,hab,he⟩
              exact Set.mem_iUnion.mpr ⟨⟨Sym2.mk a b, fun h => hab (Sym2.mk_isDiag_iff.mp h)⟩, a,b,rfl,he⟩
            · intro hw
              obtain ⟨p,a,b,heq,he⟩ := Set.mem_iUnion.mp hw
              exact ⟨a,b,fun hab => p.property (heq.symm ▸ Sym2.mk_isDiag_iff.mpr hab),he⟩
          have hmass (p : J) : B.P (E p) = (Fintype.card B.S : ENNReal)⁻¹ := by
            obtain ⟨q,hq⟩ := p
            revert hq
            induction q using Sym2.ind with
            | _ a b =>
              intro h
              have hab : a ≠ b := fun he => h (Sym2.mk_isDiag_iff.mpr he)
              rw [hE a b hab]
              exact Setup.collisionProbability_eq_one_div_card B hmeas hUnif hPair a b hab
          calc
            B.P B.collision ≤ ∑' p : J, B.P (E p) := hU.symm ▸ measure_iUnion_le E
            _ = (Fintype.card B.I).choose 2 * (Fintype.card B.S : ENNReal)⁻¹ := by
              rw [tsum_fintype]
              simp only [hmass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, J, Sym2.card_subtype_not_diag]
            _ = _ := by
              let n := Fintype.card B.I
              have hc : 2 * n.choose 2 = n * (n - 1) := by
                rw [Nat.choose_two_right, mul_comm 2, Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self n)]
              rw [← hc, Nat.cast_mul]
              push_cast
              rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
              rw [mul_comm 2, mul_assoc, ENNReal.mul_inv_cancel_left (by norm_num) (by norm_num)]

end BallsAndBins
