/-
Authors: Yankun Wang
-/

module
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Real.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Algorithm_20_6_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.CountedRandomFieldRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Definition_20_5_2
@[expose] public section
open Polynomial ANTLocal.Computation
namespace ANTLocal.Ch20.Berlekamp




end ANTLocal.Ch20.Berlekamp

@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace ANTLocal.Ch20.Berlekamp.Probability

/-!
The probabilistic input is a finite CRT law: uniform sampling on a finite
source is transported by an equivalence to a history of independent uniform
pairs, together with unused randomness.

The algebraic assertions that a particular Berlekamp implementation supplies
this equivalence, the stated predicate cardinality, and the surviving-pair
cover are explicit hypotheses. No machine-cost assertion is made here.
-/

def Agree {F : Type*} (A : Finset F) (u v : F) : Prop :=
  u ∈ A ↔ v ∈ A

def Survives {F : Type*} (A : Finset F) {n : ℕ}
    (h : Fin n → F × F) : Prop :=
  ∀ t, Agree A (h t).1 (h t).2

def agreePairEquiv {F : Type*} [Fintype F] (A : Finset F) :
    {p : F × F // Agree A p.1 p.2} ≃
      ((↥A × ↥A) ⊕ (↥(Aᶜ) × ↥(Aᶜ))) where
  toFun p :=
    if h : p.val.1 ∈ A then
      Sum.inl (⟨p.val.1, h⟩, ⟨p.val.2, p.property.mp h⟩)
    else
      Sum.inr
        (⟨p.val.1, Finset.mem_compl.mpr h⟩,
         ⟨p.val.2, Finset.mem_compl.mpr
           (fun hy => h (p.property.mpr hy))⟩)
  invFun z :=
    match z with
    | Sum.inl p =>
        ⟨(p.1.val, p.2.val), iff_of_true p.1.property p.2.property⟩
    | Sum.inr p =>
        ⟨(p.1.val, p.2.val),
          iff_of_false
            (Finset.mem_compl.mp p.1.property)
            (Finset.mem_compl.mp p.2.property)⟩
  left_inv p := by
    apply Subtype.ext
    by_cases h : p.val.1 ∈ A <;> simp [h]
  right_inv z := by
    rcases z with ⟨x, y⟩ | ⟨x, y⟩
    · simp [x.property]
    · simp [Finset.mem_compl.mp x.property]

/-- Actual finite counting law for one independent uniform pair. -/
theorem agree_pair_card {F : Type*} [Fintype F] (A : Finset F) :
    Fintype.card {p : F × F // Agree A p.1 p.2} =
      A.card ^ 2 + (Fintype.card F - A.card) ^ 2 := by
  rw [Fintype.card_congr (agreePairEquiv A)]
  simp [pow_two, Finset.card_compl]

def survivingHistoryEquiv {F : Type*} (A : Finset F) (n : ℕ) :
    {h : Fin n → F × F // Survives A h} ≃
      (Fin n → {p : F × F // Agree A p.1 p.2}) where
  toFun h t := ⟨h.val t, h.property t⟩
  invFun h := ⟨fun t => (h t).val, fun t => (h t).property⟩
  left_inv h := by rfl
  right_inv h := by rfl

/-- The sample space is a product of independent draws over rounds. -/
theorem surviving_histories_card {F : Type*} [Fintype F]
    (A : Finset F) (n : ℕ) :
    Fintype.card {h : Fin n → F × F // Survives A h} =
      (A.card ^ 2 + (Fintype.card F - A.card) ^ 2) ^ n := by
  rw [Fintype.card_congr (survivingHistoryEquiv A n)]
  rw [← Nat.card_eq_fintype_card, Nat.card_fun]
  simp [Nat.card_eq_fintype_card, agree_pair_card]

/-- Uniform probability on a finite source, expressed by event cardinality. -/
def uniformProbability (Ω : Type*) [Fintype Ω] (P : Ω → Prop) : ℝ :=
  (Fintype.card {ω // P ω} : ℝ) / (Fintype.card Ω : ℝ)

theorem uniform_pair_failure {F : Type*} [Fintype F] [Nonempty F]
    (A : Finset F) :
    uniformProbability (F × F) (fun p => Agree A p.1 p.2) =
      ((A.card : ℝ) / (Fintype.card F : ℝ)) ^ 2 +
        (1 - (A.card : ℝ) / (Fintype.card F : ℝ)) ^ 2 := by
  have hs : A.card ≤ Fintype.card F := Finset.card_le_univ A
  have hq : (Fintype.card F : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Fintype.card_pos : 0 < Fintype.card F))
  unfold uniformProbability
  rw [agree_pair_card]
  simp only [Fintype.card_prod, Nat.cast_add, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_sub hs]
  field_simp [hq] <;> ring

theorem uniform_history_failure {F : Type*} [Fintype F]
    (A : Finset F) (n : ℕ) :
    uniformProbability (Fin n → F × F) (Survives A) =
      (uniformProbability (F × F) (fun p => Agree A p.1 p.2)) ^ n := by
  unfold uniformProbability
  rw [surviving_histories_card, agree_pair_card]
  have size : Fintype.card (Fin n → F × F) = (Fintype.card F * Fintype.card F) ^ n := by
    rw [← Nat.card_eq_fintype_card, Nat.card_fun]
    simp [Nat.card_eq_fintype_card]
  rw [size]
  simp only [Fintype.card_prod, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, div_pow]

def eventProductEquiv {Ω X R : Type*}
    (e : Ω ≃ X × R) (P : X → Prop) :
    {ω // P (e ω).1} ≃ ({x // P x} × R) where
  toFun ω := (⟨(e ω.val).1, ω.property⟩, (e ω.val).2)
  invFun z := ⟨e.symm (z.1.val, z.2), by simpa using z.1.property⟩
  left_inv ω := by
    apply Subtype.ext
    simp
  right_inv z := by
    rcases z with ⟨⟨x, hx⟩, r⟩
    simp

private theorem uniformProbability_equiv_product
    {Ω X R : Type*} [Fintype Ω] [Fintype X] [Fintype R]
    [Nonempty X] [Nonempty R]
    (e : Ω ≃ X × R) (P : X → Prop) :
    uniformProbability Ω (fun ω => P (e ω).1) =
      uniformProbability X P := by
  have hx : (Fintype.card X : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Fintype.card_pos : 0 < Fintype.card X))
  have hr : (Fintype.card R : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Fintype.card_pos : 0 < Fintype.card R))
  unfold uniformProbability
  rw [Fintype.card_congr (eventProductEquiv e P), Fintype.card_congr e]
  simp only [Fintype.card_prod, Nat.cast_mul]
  field_simp [hx, hr] <;> ring

/-- Precise finite CRT law, including independence between different rounds. -/
theorem finite_CRT_failure
    {F Ω R : Type*} [Fintype F] [Nonempty F]
    [Fintype Ω] [Fintype R] [Nonempty R]
    (A : Finset F) (n : ℕ)
    (e : Ω ≃ ((Fin n → F × F) × R)) :
    uniformProbability Ω (fun ω => Survives A (e ω).1) =
      (((A.card : ℝ) / (Fintype.card F : ℝ)) ^ 2 +
        (1 - (A.card : ℝ) / (Fintype.card F : ℝ)) ^ 2) ^ n := by
  rw [uniformProbability_equiv_product e (Survives A),
    uniform_history_failure, uniform_pair_failure]

private theorem odd_half_identity (q : ℕ) (hodd : Odd q) :
    2 * ((q - 1) / 2) + 1 = q := by
  obtain ⟨k, hk⟩ := hodd
  omega

theorem odd_failure_le (q s : ℕ)
    (hq : 3 ≤ q) (hodd : Odd q) (hs : s = (q - 1) / 2) :
    ((s : ℝ) / (q : ℝ)) ^ 2 +
      (1 - (s : ℝ) / (q : ℝ)) ^ 2 ≤ (5 / 9 : ℝ) := by
  have he : 2 * s + 1 = q := by
    rw [hs]
    exact odd_half_identity q hodd
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have heR : 2 * (s : ℝ) + 1 = (q : ℝ) := by exact_mod_cast he
  have hp : 0 < (q : ℝ) := by linarith
  have hlo : (1 / 3 : ℝ) ≤ (s : ℝ) / (q : ℝ) :=
    (le_div_iff₀ hp).2 (by linarith)
  have hhi : (s : ℝ) / (q : ℝ) ≤ (1 / 2 : ℝ) :=
    (div_le_iff₀ hp).2 (by linarith)
  have hprod := mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
  nlinarith only [hlo, hhi, hprod]

theorem balanced_failure_eq (q s : ℕ)
    (hq : q ≠ 0) (hs : 2 * s = q) :
    ((s : ℝ) / (q : ℝ)) ^ 2 +
      (1 - (s : ℝ) / (q : ℝ)) ^ 2 = (1 / 2 : ℝ) := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hsR : 2 * (s : ℝ) = (q : ℝ) := by exact_mod_cast hs
  have hfrac : (s : ℝ) / (q : ℝ) = (1 / 2 : ℝ) :=
    (div_eq_iff hqR).2 (by linarith)
  rw [hfrac]
  norm_num
end ANTLocal.Ch20.Berlekamp.Probability

end
end

@[expose] public section
open Polynomial
namespace ANTLocal.Ch20.Berlekamp.Probability

/-- The zero set of the exact B2 scalar splitter. -/
noncomputable def splitterZero (F : Type*) [Field F] [Fintype F] : Finset F := by
  classical
  exact Finset.univ.filter (fun x => (splitter F).eval x = 0)

theorem mem_splitterZero {F : Type*} [Field F] [Fintype F] {x : F} :
    x ∈ splitterZero F ↔ (splitter F).eval x = 0 := by
  classical
  simp [splitterZero]

private theorem odd_field_card {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2) :
    3 ≤ Fintype.card F ∧ Odd (Fintype.card F) := by
  have two : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have odd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
  exact ⟨by omega, Nat.odd_iff.mpr odd⟩

/-- The odd-characteristic B2 test accepts exactly half of the nonzero field
elements, by cyclicity of the multiplicative group. -/
theorem odd_splitterZero_card (F : Type*) [Field F] [Fintype F] (hF : ringChar F ≠ 2) :
    (splitterZero F).card = (Fintype.card F - 1) / 2 := by
  classical
  let k := (Fintype.card F - 1) / 2
  obtain ⟨q3, qodd⟩ := odd_field_card hF
  have hk : 0 < k := by dsimp [k]; omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hg' : IsPrimitiveRoot g (Fintype.card F - 1) := by
    apply IsPrimitiveRoot.iff_orderOf.mpr
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card]
  have hdiv : 2 ∣ Fintype.card F - 1 := by
    obtain ⟨i, hi⟩ := qodd
    exact ⟨i, by omega⟩
  have primitive : IsPrimitiveRoot ((g : F) ^ 2) k := by
    have hu := (IsPrimitiveRoot.coe_units_iff).mpr (hg'.pow_of_dvd (by decide) hdiv)
    simpa [k] using hu
  have eq : splitterZero F = nthRootsFinset k (1 : F) := by
    ext x
    rw [mem_splitterZero, Polynomial.mem_nthRootsFinset hk (1 : F)]
    simp [splitter, hF, k, sub_eq_zero]
  rw [eq, primitive.card_nthRootsFinset]

/-- The exact odd-characteristic test fails to distinguish two coordinates
with probability at most `(5/9)^n` after n independent CRT samples. -/
theorem odd_splitter_history_failure_le
    {F Ω R : Type*} [Field F] [Fintype F] [Fintype Ω] [Fintype R] [Nonempty R]
    (hF : ringChar F ≠ 2) (n : ℕ) (e : Ω ≃ ((Fin n → F × F) × R)) :
    uniformProbability Ω (fun ω => Survives (splitterZero F) (e ω).1) ≤ (5 / 9 : ℝ) ^ n := by
  obtain ⟨q3, qodd⟩ := odd_field_card hF
  rw [finite_CRT_failure (splitterZero F) n e]
  exact pow_le_pow_left₀ (by positivity)
    (odd_failure_le (Fintype.card F) (splitterZero F).card q3 qodd (odd_splitterZero_card F hF)) n

end ANTLocal.Ch20.Berlekamp.Probability
end

@[expose] public section
open Polynomial
namespace ANTLocal.Ch20.Berlekamp.Probability

private theorem binary_degree {F : Type*} [Field F] (n : ℕ) :
    (binaryTracePolynomial (F := F) (n + 1) 1).natDegree = 2 ^ n := by
  induction n with
  | zero => simp [binaryTracePolynomial]
  | succ n ih =>
    have expand :
        (binaryTracePolynomial (n + 1 + 1) 1 : F[X]) =
          binaryTracePolynomial (n + 1) 1 + X ^ (2 ^ (n + 1)) := by
      simp only [binaryTracePolynomial, mul_one, Finset.sum_range_succ (n := n + 1)]
    rw [expand, natDegree_add_eq_right_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow, ih, pow_succ]
    have hp : 0 < 2 ^ n := by positivity
    omega

private theorem binary_eval {F : Type*} [Field F] (n : ℕ) (x : F) :
    (binaryTracePolynomial n 1).eval x = ∑ j ∈ Finset.range n, x ^ (2 ^ j) := by
  simp [binaryTracePolynomial, eval_finsetSum]

private theorem binary_eval_add {F : Type*} [Field F] [CharP F 2] (n : ℕ) (x y : F) :
    (binaryTracePolynomial n 1).eval (x + y) =
      (binaryTracePolynomial n 1).eval x + (binaryTracePolynomial n 1).eval y := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simp only [binary_eval, add_pow_char_pow, Finset.sum_add_distrib]

private theorem binary_eval_zero_or_one {F : Type*} [Field F] [CharP F 2] [Fintype F]
    (n : ℕ) (q : Fintype.card F = 2 ^ n) (x : F) :
    (binaryTracePolynomial n 1).eval x = 0 ∨ (binaryTracePolynomial n 1).eval x = 1 := by
  let s := ∑ j ∈ Finset.range n, x ^ (2 ^ j)
  have shift : s ^ 2 = ∑ j ∈ Finset.range n, x ^ (2 ^ (j + 1)) := by
    change frobenius F 2 (∑ j ∈ Finset.range n, x ^ (2 ^ j)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (x ^ 2 ^ j) ^ 2 = _
    rw [← pow_mul, pow_succ]
  have telescope :
      (∑ j ∈ Finset.range n, x ^ (2 ^ (j + 1))) + x = s + x ^ (2 ^ n) := by
    calc
      _ = ∑ j ∈ Finset.range (n + 1), x ^ (2 ^ j) := by
        rw [Finset.sum_range_succ']
        simp [add_comm]
      _ = _ := by rw [Finset.sum_range_succ]
  have self : s ^ 2 = s :=
    add_right_cancel (by rw [shift, telescope, ← q, FiniteField.pow_card])
  have hz : s * (s - 1) = 0 := by rw [mul_sub, ← pow_two, self, mul_one, sub_self]
  simpa only [binary_eval, s, sub_eq_zero] using mul_eq_zero.mp hz

/-- In characteristic two the actual B2 splitter has a zero fibre of
exactly half the field, certified via the trace and translation by a
trace-one element. -/
theorem even_splitterZero_card (F : Type*) [Field F] [Fintype F] (hF : ringChar F = 2) :
    2 * (splitterZero F).card = Fintype.card F := by
  classical
  letI : CharP F 2 := ringChar.of_eq hF
  obtain ⟨n, _, hn⟩ := FiniteField.card F 2
  obtain ⟨w, hw⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt n.pos)
  have nq : Fintype.card F = 2 ^ (w + 1) := hn.trans (congrArg (fun x : ℕ => 2 ^ x) hw)
  let p : F[X] := binaryTracePolynomial (w + 1) 1
  have split : splitter F = p := by
    simp [splitter, hF, nq, Nat.log_pow (by decide : 1 < 2), p]
  have pdeg : p.natDegree = 2 ^ w := binary_degree w
  have posdeg : 0 < p.degree := by
    have hp : 0 < p.natDegree := by rw [pdeg]; positivity
    have ne : p ≠ 0 := fun he => by simp [he] at hp
    rw [degree_eq_natDegree ne]
    exact_mod_cast hp
  have ex : ∃ η : F, p.eval η ≠ 0 := by
    by_contra! h
    have im : (Finset.univ.image fun x : F => p.eval x) = {0} := by
      ext x
      simp [h, eq_comm]
    have bound := FiniteField.card_image_polynomial_eval posdeg
    rw [im, Finset.card_singleton, mul_one, pdeg, nq, pow_succ] at bound
    have pw : 0 < (2 : ℕ) ^ w := by positivity
    omega
  obtain ⟨η, hη₀⟩ := ex
  have val (x : F) : p.eval x = 0 ∨ p.eval x = 1 :=
    binary_eval_zero_or_one (w + 1) nq x
  have hη : p.eval η = 1 := (val η).resolve_left hη₀
  have shift :
      (splitterZero F).map (Equiv.addRight η).toEmbedding = (splitterZero F)ᶜ := by
    ext x
    obtain ⟨y, rfl⟩ := (Equiv.addRight η).surjective x
    simp only [Finset.mem_map_equiv, Equiv.symm_apply_apply, Finset.mem_compl,
      mem_splitterZero, split]
    change p.eval y = 0 ↔ p.eval (y + η) ≠ 0
    rw [show p.eval (y + η) = p.eval y + p.eval η from binary_eval_add _ _ _, hη]
    rcases val y with h | h
    · simp [h]
    · have two : (1 : F) + 1 = 0 := by
        rw [one_add_one_eq_two]
        exact CharP.cast_eq_zero F 2
      simp [h, two]
  have hc := congrArg Finset.card shift
  rw [Finset.card_map, Finset.card_compl] at hc
  have le := Finset.card_le_univ (splitterZero F)
  omega

/-- In characteristic two, an independent pair of CRT coordinates survives
the actual scalar splitter in each round with probability exactly one half. -/
theorem even_splitter_history_failure
    {F Ω R : Type*} [Field F] [Fintype F] [Fintype Ω] [Finite R] [Nonempty R]
    (hF : ringChar F = 2) (n : ℕ) (e : Ω ≃ ((Fin n → F × F) × R)) :
    uniformProbability Ω (fun ω => Survives (splitterZero F) (e ω).1) = (1 / 2 : ℝ) ^ n := by
  letI := Fintype.ofFinite R
  rw [finite_CRT_failure (splitterZero F) n e,
    balanced_failure_eq _ _ (Nat.ne_of_gt Fintype.card_pos) (even_splitterZero_card F hF)]

end ANTLocal.Ch20.Berlekamp.Probability
end
