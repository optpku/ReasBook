/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.ExponentFactoring
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Algorithm_10_4_2
import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch10.Lemma_10_4_5
/-! The source JSON repeats the preceding Blum discussion before the
general case. The actual general trial is squareLoop: h gcd checks, squaring
β after each unsuccessful check. Its standing assumptions are odd n>1,
composite and not a perfect power, equivalently n>1 and not a prime power. -/
@[expose] public section
namespace ANTLocal.Ch10.GeneralExponentTrial
open ANTLocal.ExponentFactoring
private theorem squareLoop_sound (n : ℕ) (k : ℕ) (b : ZMod n) (d : ℕ)
    (hd : squareLoop n k b = some d) : ProperFactor n d := by
  induction k generalizing b with
  | zero => simp [squareLoop] at hd
  | succ k ih =>
    rw [squareLoop] at hd
    split at hd
    · rename_i h
      obtain rfl := Option.some.inj hd
      exact ⟨h.1, h.2, Nat.gcd_dvd_right _ _⟩
    · exact ih _ hd

theorem trial_sound (n f a d : ℕ) (ha : 1 ≤ a) (han : a < n)
    (hd : trial n f a = some d) : ProperFactor n d := by
  change (if Nat.gcd a n ≠ 1 then some (Nat.gcd a n) else
    squareLoop n (twoExp f) ((a : ZMod n) ^ oddPart f)) = some d at hd
  split at hd
  · rename_i hg
    obtain rfl := Option.some.inj hd
    have ha' : 0 < a := by omega
    have hpos := Nat.gcd_pos_of_pos_left n ha'
    exact ⟨by omega, (Nat.gcd_le_left n ha').trans_lt han, Nat.gcd_dvd_right _ _⟩
  · exact squareLoop_sound n _ _ d hd
theorem success_at_least_half (n f : ℕ) (hn : 1 < n) (hnodd : Odd n)
    (hnpp : ¬ IsPrimePow n) (hf : 0 < f) (hlambda : reducedTotient n ∣ f) :
    n - 1 ≤ 2 * (successfulBases n f).card := by
  have h := ANTLocal.Ch10.GeneralSplitProbability.split_probability n f hn hnodd hnpp hf hlambda
  have hn' : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < n - 1 by omega)
  have h' := (le_div_iff₀ hn').mp h
  have fact : (((n - 1 : ℕ) : ℝ)) ≤ 2 * ((successfulBases n f).card : ℝ) := by
    linarith
  exact_mod_cast fact
end ANTLocal.Ch10.GeneralExponentTrial
