/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Definition_20_5_7
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_5
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Size
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace ANTLocal.Ch20.PrintedTheorem_20_8

open Polynomial ANTLocal.Computation
open scoped ENNReal

/-- The exponent of the odd-characteristic splitting step (20.5) has at most
`k * len(q)` bits, the exponent-length bound for modular binary powering. -/
theorem splitter_exponent_size_le (q k : ℕ) (hk : 0 < k) :
    Nat.size ((q ^ k - 1) / 2) ≤ k * Nat.size q := by
  apply Nat.size_le.mpr
  calc
    (q ^ k - 1) / 2 ≤ q ^ k := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    _ < 2 ^ (k * Nat.size q) := by
      rw [Nat.mul_comm k, pow_mul]
      exact Nat.pow_lt_pow_left (Nat.lt_size_self q) (Nat.ne_of_gt hk)

/-- Exactly half of the nonzero residues have splitter value zero. This uses
the kernel of the power map on the actual finite field's cyclic unit group. -/
theorem zero_splitter_fiber_card {E : Type*} [Field E] [Fintype E]
    (hchar : 2 < ringChar E) :
    Nat.card {a : E // a ^ ((Fintype.card E - 1) / 2) - 1 = 0} =
      (Fintype.card E - 1) / 2 := by
  classical
  let e := (Fintype.card E - 1) / 2
  have odd := FiniteField.odd_card_of_char_ne_two hchar.ne'
  have hq : 1 < Fintype.card E := Fintype.one_lt_card
  have twice : 2 * e = Fintype.card E - 1 := by
    dsimp [e]
    omega
  have hexp : 0 < e := by
    omega
  let φ : Eˣ →* Eˣ := powMonoidHom e
  have nz (a : {a : E // a ^ e - 1 = 0}) : (a : E) ≠ 0 := by
    intro h
    have ha := sub_eq_zero.mp a.property
    rw [h, zero_pow hexp.ne'] at ha
    exact zero_ne_one ha
  let equiv : {a : E // a ^ e - 1 = 0} ≃ φ.ker := {
    toFun a := ⟨Units.mk0 (a : E) (nz a), by
      change (Units.mk0 (a : E) (nz a)) ^ e = 1
      apply Units.val_injective
      simpa only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
        using sub_eq_zero.mp a.property⟩,
    invFun a := ⟨a.1, by
      have ha : a.1 ^ e = 1 := a.property
      exact sub_eq_zero.mpr (congrArg Units.val ha)⟩,
    left_inv a := Subtype.ext rfl,
    right_inv a := Subtype.ext (Units.ext rfl) }
  have dvd : e ∣ Fintype.card E - 1 := ⟨2, by omega⟩
  change Nat.card {a : E // a ^ e - 1 = 0} = e
  rw [Nat.card_congr equiv, IsCyclic.card_powMonoidHom_ker,
    Nat.card_units, Nat.card_eq_fintype_card, Nat.gcd_eq_right dvd]

/-- For two independent residue coordinates of cardinality `Q = q^k ≥ 3`,
the zero and nonzero alternatives of (20.5) give these two squared masses. -/
theorem two_factor_same_side_bound (Q : ℕ) (hQ : 3 ≤ Q) :
    (((Q : ℚ) - 1) / (2 * Q)) ^ 2 + (((Q : ℚ) + 1) / (2 * Q)) ^ 2 =
      (1 + 1 / (Q : ℚ) ^ 2) / 2 ∧
    (1 + 1 / (Q : ℚ) ^ 2) / 2 ≤ 5 / 9 := by
  have hq : (3 : ℚ) ≤ Q := by exact_mod_cast hQ
  have hq0 : (0 : ℚ) < Q := by linarith
  constructor
  · field_simp
    ring
  · have hq2 : (9 : ℚ) ≤ (Q : ℚ) ^ 2 := by nlinarith [sq_nonneg ((Q : ℚ) - 3)]
    have hinv : (1 : ℚ) / (Q : ℚ) ^ 2 ≤ 1 / 9 :=
      one_div_le_one_div_of_le (by norm_num) hq2
    linarith

/-- A pair that remains together in each subsequent stage with conditional
probability at most 5/9 contributes at most 9/4 stages in expectation. -/
theorem pair_survival_sum_le (survival : ℕ → ℝ≥0∞) (start : survival 0 ≤ 1)
    (step : ∀ n, survival (n + 1) ≤ (5 / 9) * survival n) :
    (∑' n, survival n) ≤ 9 / 4 := by
  have bound (n : ℕ) : survival n ≤ (5 / 9 : ℝ≥0∞) ^ n := by
    induction n with
    | zero => simpa using start
    | succ n ih =>
      rw [pow_succ']
      exact (step n).trans (mul_le_mul_right ih _)
  calc
    (∑' n, survival n) ≤ ∑' n : ℕ, (5 / 9 : ℝ≥0∞) ^ n :=
      ENNReal.tsum_le_tsum bound
    _ = 9 / 4 := by
      rw [ENNReal.tsum_geometric]
      have sub : (1 : ℝ≥0∞) - 5 / 9 = 4 / 9 := by
        apply ENNReal.sub_eq_of_eq_add' (by simp)
        rw [ENNReal.div_add_div_same, show (4 + 5 : ℝ≥0∞) = 9 by norm_num]
        exact (ENNReal.div_self (by norm_num) (by simp)).symm
      rw [sub, ENNReal.inv_div (Or.inl (by simp)) (Or.inl (by norm_num))]

/-- In one source iteration, draw a uniform degree-bounded representative
in every quotient. Uniform sampling of the full family gives independent
coefficient draws within and across all the current blocks. -/
noncomputable def oddStage {F : Type*} [Field F] [Fintype F]
    (k : ℕ) (H : Finset F[X]) : PMF (Finset F[X]) := by
  classical
  let samples : PMF ((h : H) → Fin h.val.natDegree → F) := PMF.uniformOfFintype _
  exact samples.map fun a ↦ EdFComplexity.oddEdfIteration k H fun h ↦
    if hm : h ∈ H then ANTLocal.Ch18.boundedPolynomial (a ⟨h, hm⟩) else 0

/-- Run the actual field tape until the next observed stage boundary or until
the fuel is exhausted. Reached boundaries are absorbing for this prefix. -/
noncomputable def stopAtStage {F : Type*} [Field F] [Fintype F]
    (code : RandomFieldRAM.Program)
    (view : FieldRAM.State F → Option (ℕ × Finset F[X])) (stage : ℕ)
    (start : FieldRAM.State F) : ℕ → PMF (FieldRAM.State F)
  | 0 => PMF.pure start
  | fuel + 1 => (stopAtStage code view stage start fuel).bind fun s ↦
    if (view s).map Prod.fst = some stage then PMF.pure s
    else RandomFieldRAM.step code s

/-- A tape realizes the source iteration law at its stage boundaries.
The second condition concerns the distribution from each reachable stage
configuration, including configurations that have the same factor set but
different internal registers. The terminal observer records the factors
actually returned by the tape. -/
def RealizesOddEDF {F : Type*} [Field F] [Fintype F] (f : F[X]) (k : ℕ)
    (code : RandomFieldRAM.Program) : Prop := by
  classical
  let input := polynomialInput [k, Fintype.card F] [f]
  exact ∃ view : FieldRAM.State F → Option (ℕ × Finset F[X]),
    view (FieldRAM.initial input) = some (0, {f}) ∧
    (∀ fuel s, s ∈ (RandomFieldRAM.run code input fuel).support →
      ∀ n H, view s = some (n, H) → H.card < f.natDegree / k →
        ∀ H', (⨆ fuel' : ℕ, ∑' s', if view s' = some (n + 1, H') then
          stopAtStage code view (n + 1) s fuel' s' else 0) = oddStage k H H') ∧
    (∀ fuel s, s ∈ (RandomFieldRAM.run code input fuel).support →
      s.status = .done →
        ∃ n H factors, view s = some (n, H) ∧ H.card = f.natDegree / k ∧
          ANTLocal.Ch20.factorizationOutput (FieldRAM.readOutput s) factors ∧
          (factors.map Prod.fst).toFinset = H)

/-- Printed Theorem 20.8, §20.4.2 (PDF page 554). In odd characteristic the
EDF refinement uses `EdFComplexity.oddEdfIteration`, the monic GCD after
modular evaluation of `X^((q^k - 1)/2) - 1`. The uniform constant bounds
expected field arithmetic and independent uniform field draws for a single
implementation, over all finite coefficient fields and valid EDF inputs.
The tape's checkpoint law realizes the actual source iteration.

The complete odd-characteristic tape and its correspondence to the refinement
and to the geometric charge analysis remain to be proved. -/
theorem odd_characteristic_edf_expected_field_operations :
    ∃ (code : RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F], 2 < ringChar F →
        ∀ (f : F[X]) (k : ℕ), EqualDegreeInput f k →
          RealizesOddEDF f k code ∧
          CountedRandomFieldRAM.Within code (polynomialInput [k, Fintype.card F] [f])
            (EqualDegreeOutput f k) (C * k * f.natDegree ^ 2 * Nat.size (Fintype.card F)) := by
  sorry

end ANTLocal.Ch20.PrintedTheorem_20_8
end
