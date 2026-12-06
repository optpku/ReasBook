/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_1_1_EuclidSequence
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Theorem 4.1.1: gcd and step count of the basic Euclidean algorithm

Source (Shoup, §4.1). Let `a ≥ b ≥ 0` be integers and use division with remainder to
define `r 0 = a`, `r 1 = b`, `r (i - 1) = r i * q i + r (i + 1)` with `0 < r (i + 1) < r i`,
stopping at the first `λ ≥ 0` with `r (λ + 1) = 0`. Then `r λ = gcd(a, b)`, and if `b > 0`
then `λ ≤ log b / log φ + 1` with `φ = (1 + √5) / 2`.

The concrete sequence is the owner `EuclidSequence.EuclidSequenceData` (see
`Ch4/Theorem_4_1_1_EuclidSequence`): `S.r` is the remainder column, `S.q` the quotient column
(`S.q n` is the source's `q (n + 1)`), and `S.stepCount` is the source's `λ`, the number of
divisions actually performed: `stepCount = 0` exactly when `b = 0`, and `stepCount > 0` when
`b > 0`. For `b > 0` the last positive remainder is `S.r S.stepCount`, the terminal remainder is
`S.r (S.stepCount + 1) = 0`, and `S.r S.stepCount = gcd a b`. Only the statement skeletons are
given here.
-/

@[expose] public section

namespace EuclidSequence

open EuclidSequence

/-- The source-faithful sequence owner of Theorem 4.1.1 built from `b ≤ a` and a vanishing
division-step witness: the concrete remainder and quotient columns together with the concrete
step count `λ`. For `b = 0` the step count is `0`. -/
abbrev seq (a b : ℕ) (h : b ≤ a)
    (hz : ∃ n, remainder a b (n + 2) = 0) : EuclidSequenceData a b h :=
  ofNat a b h hz

/-- For `b > 0` and `b ≤ a` a vanishing division step exists, giving the sequence `seq`. -/
noncomputable def seqOfPos {a b : ℕ} (hb : 0 < b) (h : b ≤ a) : EuclidSequenceData a b h :=
  seq a b h (remainder_two_zero_nonempty hb h)

/-- The sequence owner of `seqOfPos` is `ofNat a b h` built from the canonical vanishing-step
witness. -/
theorem seqOfPos_eq_ofNat {a b : ℕ} (hb : 0 < b) (h : b ≤ a) :
    seqOfPos hb h = ofNat a b h (remainder_two_zero_nonempty hb h) :=
  rfl

/-- Theorem 4.1.1 (1): for `b > 0` the remainder sequence of the basic Euclidean algorithm on
`(a, b)`, built by `seqOfPos hb h`, ends with `r λ = gcd(a, b)`, where `λ = S.stepCount` is the
number of divisions. For `b = 0` the source's convention `λ = 0` and `r 0 = a = gcd(a, 0)` is
already owned by `EuclidSequenceData` (`stepCount_eq_zero_iff`, `gcd_eq_last_of_pos`). -/
theorem gcd_last_remainder {a b : ℕ} (hb : 0 < b) (h : b ≤ a) :
    (seqOfPos hb h).r (seqOfPos hb h).stepCount = Nat.gcd a b :=
  by
    exact (seqOfPos hb h).gcd_eq_last hb

/-- Theorem 4.1.1 (2): for `b > 0` the number of divisions `λ = S.stepCount` satisfies the
source's non-strict bound `λ ≤ log b / log φ + 1`, written here as `λ ≤ logb φ b + 1`, where
`φ = (1 + √5) / 2` is `Real.goldenRatio`. The formal side condition is `1 < b`, covering the
source regime `b > 0` other than the separate edge cases: at `b = 1` the bound is tight
(`λ = 1 = logb φ 1 + 1`), and at `b = 0` the source's convention `λ = 0` applies. -/
theorem stepCount_le_log {a b : ℕ} (hb : 1 < b) (h : b ≤ a) :
    ((seqOfPos (Nat.zero_lt_of_lt hb) h).stepCount : ℝ) ≤
      Real.logb Real.goldenRatio (b : ℝ) + 1 :=
  by
    exact ((seqOfPos (Nat.zero_lt_of_lt hb) h).stepCount_bound hb).le


/-- The source theorem, including the zero divisor and b=1 boundary cases. -/
theorem source_euclid_remainder_theorem (a b : ℕ) (hab : b ≤ a) :
    let divisions := ANTLocal.Euclid.divisions a b
    ANTLocal.Euclid.r a b 0 = a ∧ ANTLocal.Euclid.r a b 1 = b ∧
    (∀ i, 1 ≤ i → i ≤ divisions →
      ANTLocal.Euclid.r a b (i - 1) =
        ANTLocal.Euclid.r a b i * ANTLocal.Euclid.q a b i + ANTLocal.Euclid.r a b (i + 1)) ∧
    (∀ i, 1 ≤ i → i < divisions →
      0 < ANTLocal.Euclid.r a b (i + 1) ∧ ANTLocal.Euclid.r a b (i + 1) < ANTLocal.Euclid.r a b i) ∧
    ANTLocal.Euclid.r a b (divisions + 1) = 0 ∧ (divisions = 0 ↔ b = 0) ∧
    ANTLocal.Euclid.r a b divisions = Nat.gcd a b ∧
    (0 < b → (divisions : ℝ) ≤ Real.logb Real.goldenRatio (b : ℝ) + 1) := by
      have hremshift (A B : ℕ) (hB : B ≠ 0) (i : ℕ) :
          remainder A B (i + 1) = remainder B (A % B) i := by
        induction i using Nat.twoStepInduction with
        | zero => rfl
        | one =>
          exact remainder_succ_of_nonzero (show remainder A B (0 + 1) ≠ 0 from hB)
        | more i ih ih' =>
          change remainder A B ((i + 1) + 2) = remainder B (A % B) (i + 2)
          by_cases hz : remainder B (A % B) (i + 1) = 0
          · rw [remainder_succ_of_zero (ih'.trans hz), remainder_succ_of_zero hz]
          · have hnz : remainder A B ((i + 1) + 1) ≠ 0 := by
              intro h
              exact hz (ih'.symm.trans h)
            rw [remainder_succ_of_nonzero hnz, remainder_succ_of_nonzero hz, ih, ih']
      have hframes : ∀ B A : ℕ,
          2 ≤ (ANTLocal.Euclid.trace A B).length ∧
          (∀ i, ANTLocal.Euclid.r A B i = remainder A B i) ∧
          ANTLocal.Euclid.r A B (ANTLocal.Euclid.divisions A B + 1) = 0 ∧
          (0 < A → ∀ i ≤ ANTLocal.Euclid.divisions A B, 0 < ANTLocal.Euclid.r A B i) := by
        intro B
        induction B using Nat.strong_induction_on with
        | h B ih =>
          intro A
          by_cases hB : B = 0
          · subst B
            have hdiv : ANTLocal.Euclid.divisions A 0 = 0 := by
              simp [ANTLocal.Euclid.divisions, ANTLocal.Euclid.trace]
            have hr : ∀ i, ANTLocal.Euclid.r A 0 i = remainder A 0 i := by
              have hz : ∀ n, remainder A 0 (n + 1) = 0 := by
                intro n
                induction n with
                | zero => rfl
                | succ n ih =>
                  exact remainder_succ_of_zero ih
              intro i
              cases i with
              | zero => simp [ANTLocal.Euclid.r, ANTLocal.Euclid.row, ANTLocal.Euclid.trace, List.getD, remainder]
              | succ i =>
                rw [hz]
                cases i <;> simp [ANTLocal.Euclid.r, ANTLocal.Euclid.row, ANTLocal.Euclid.trace, List.getD]
            refine ⟨by simp [ANTLocal.Euclid.trace], hr, ?_, ?_⟩
            · rw [hdiv, hr]
              rfl
            · intro hA i hi
              rw [hdiv] at hi
              have hi0 : i = 0 := by omega
              simpa [hr, hi0, remainder] using hA
          · have hlt := Nat.mod_lt A (Nat.pos_of_ne_zero hB)
            obtain ⟨hlen, hr, hz, hp⟩ := ih (A % B) hlt B
            let f : ANTLocal.Euclid.Row → ANTLocal.Euclid.Row :=
              fun row ↦ ⟨row.r, row.t, row.s - (A / B : ℕ) * row.t⟩
            have htr : ANTLocal.Euclid.trace A B =
                ⟨A, 1, 0⟩ :: (ANTLocal.Euclid.trace B (A % B)).map f := by
              rw [ANTLocal.Euclid.trace]
              simp only [hB, reduceDIte, f]
            have hdiv : ANTLocal.Euclid.divisions A B =
                ANTLocal.Euclid.divisions B (A % B) + 1 := by
              unfold ANTLocal.Euclid.divisions
              rw [htr, List.length_cons, List.length_map]
              omega
            have hzero : ANTLocal.Euclid.r A B 0 = A := by
              change ((ANTLocal.Euclid.trace A B).getD 0 ⟨0, 0, 0⟩).r = A
              rw [htr]
              rfl
            have hshift (i : ℕ) : ANTLocal.Euclid.r A B (i + 1) = ANTLocal.Euclid.r B (A % B) i := by
              change ((ANTLocal.Euclid.trace A B).getD (i + 1) ⟨0, 0, 0⟩).r = _
              rw [htr]
              change (((ANTLocal.Euclid.trace B (A % B)).map f).getD i ⟨0, 0, 0⟩).r = _
              have hm (xs : List ANTLocal.Euclid.Row) (j : ℕ) :
                  ((xs.map f).getD j ⟨0, 0, 0⟩).r = (xs.getD j ⟨0, 0, 0⟩).r := by
                induction xs generalizing j with
                | nil => rfl
                | cons x xs ih =>
                  cases j with
                  | zero => rfl
                  | succ j => exact ih j
              exact hm _ _
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [htr, List.length_cons, List.length_map]
              omega
            · intro i
              cases i with
              | zero => exact hzero
              | succ i => exact (hshift i).trans ((hr i).trans (hremshift A B hB i).symm)
            · rw [hdiv, hshift, hz]
            · intro hA i hi
              cases i with
              | zero => rwa [hzero]
              | succ i =>
                rw [hshift]
                exact hp (Nat.pos_of_ne_zero hB) i (by omega)
      obtain ⟨hlen, hr, hz, hp⟩ := hframes b a
      have hfirst : ANTLocal.Euclid.r a b 0 = a := hr 0
      have hsecond : ANTLocal.Euclid.r a b 1 = b := hr 1
      refine ⟨hfirst, hsecond, ?_, ?_, hz, ?_, ANTLocal.Euclid.result_gcd a b hab, ?_⟩
      · intro i hi hlast
        have ha : 0 < a := by
          by_contra h
          have ha0 : a = 0 := by omega
          have hb0 : b = 0 := by omega
          have hdiv : ANTLocal.Euclid.divisions a b = 0 := by
            simp [ANTLocal.Euclid.divisions, ANTLocal.Euclid.trace, hb0]
          omega
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have hne : remainder a b (j + 1) ≠ 0 := by
          rw [← hr]
          exact (hp ha _ hlast).ne'
        unfold ANTLocal.Euclid.q
        rw [if_neg (show j + 1 ≠ 0 by omega)]
        change ANTLocal.Euclid.r a b j =
          ANTLocal.Euclid.r a b (j + 1) *
            (ANTLocal.Euclid.r a b j / ANTLocal.Euclid.r a b (j + 1)) +
            ANTLocal.Euclid.r a b (j + 2)
        simp only [hr, remainder_succ_of_nonzero hne]
        simpa only [Nat.add_comm] using (Nat.mod_add_div (remainder a b j) (remainder a b (j + 1))).symm
      · intro i hi hlast
        have ha : 0 < a := by
          by_contra h
          have hb0 : b = 0 := by omega
          have hdiv : ANTLocal.Euclid.divisions a b = 0 := by
            simp [ANTLocal.Euclid.divisions, ANTLocal.Euclid.trace, hb0]
          omega
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have hp' := hp ha (j + 1) (by omega)
        have hne : remainder a b (j + 1) ≠ 0 := ((hr _).symm ▸ hp').ne'
        refine ⟨hp ha ((j + 1) + 1) (by omega), ?_⟩
        rw [hr, hr]
        change remainder a b (j + 2) < remainder a b (j + 1)
        rw [remainder_succ_of_nonzero hne]
        exact Nat.mod_lt _ (Nat.pos_of_ne_zero hne)
      · constructor
        · intro hd
          rwa [hd, zero_add, hsecond] at hz
        · intro hb
          simp [ANTLocal.Euclid.divisions, ANTLocal.Euclid.trace, hb]
      · intro hb
        let S := seqOfPos hb hab
        have hs (n : ℕ) : S.r n = ANTLocal.Euclid.r a b n := by
          rw [S.r_def, hr]
        have hdiv : ANTLocal.Euclid.divisions a b = S.stepCount := by
          by_contra he
          rcases lt_or_gt_of_ne he with ht | ht
          · have hpS := S.remainder_pos (lt_of_lt_of_le hb hab)
              (ANTLocal.Euclid.divisions a b + 1) (by omega)
            rw [hs, hz] at hpS
            omega
          · have hpT := hp (lt_of_lt_of_le hb hab) (S.stepCount + 1) (by omega)
            rw [← hs, S.stop] at hpT
            omega
        rw [hdiv]
        change ((seqOfPos hb hab).stepCount : ℝ) ≤ Real.logb Real.goldenRatio (b : ℝ) + 1
        by_cases h1 : b = 1
        · subst b
          rw [seqOfPos_eq_ofNat]
          have hne : remainder a 1 (0 + 1) ≠ 0 := by
            change (1 : ℕ) ≠ 0
            decide
          have hzero : remainder a 1 (0 + 2) = 0 := by
            rw [remainder_succ_of_nonzero hne]
            change a % 1 = 0
            exact Nat.mod_one a
          have hfind : Nat.find (remainder_two_zero_nonempty hb hab) = 0 :=
            Nat.eq_zero_of_le_zero (Nat.find_min' _ hzero)
          rw [(ofNat a 1 hab (remainder_two_zero_nonempty hb hab)).stepCount_def
            (remainder_two_zero_nonempty hb hab)]
          simp [stepCount, hfind]
        · exact stepCount_le_log (by omega) hab

theorem stepCount_le_log_of_pos {a b : ℕ} (hb : 0 < b) (hab : b ≤ a) :
    ((seqOfPos hb hab).stepCount : ℝ) ≤ Real.logb Real.goldenRatio (b : ℝ) + 1 := by
      by_cases h1 : b = 1
      · subst b
        rw [seqOfPos_eq_ofNat]
        have hne : remainder a 1 (0 + 1) ≠ 0 := by
          change (1 : ℕ) ≠ 0
          decide
        have hzero : remainder a 1 (0 + 2) = 0 := by
          rw [remainder_succ_of_nonzero hne]
          change a % 1 = 0
          exact Nat.mod_one a
        have hfind : Nat.find (remainder_two_zero_nonempty hb hab) = 0 :=
          Nat.eq_zero_of_le_zero (Nat.find_min' _ hzero)
        rw [(ofNat a 1 hab (remainder_two_zero_nonempty hb hab)).stepCount_def
          (remainder_two_zero_nonempty hb hab)]
        simp [stepCount, hfind]
      · exact stepCount_le_log (by omega) hab

end EuclidSequence
