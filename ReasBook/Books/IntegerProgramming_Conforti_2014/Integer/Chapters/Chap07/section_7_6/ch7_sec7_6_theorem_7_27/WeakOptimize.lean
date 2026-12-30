/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_6.ch7_sec7_6_theorem_7_27.WeakCut

namespace Weak727
open EllipsoidCut Matrix EncodingSize
open FixedQuery (realVec)
open scoped Matrix
variable {n : ℕ}

lemma rational_bounds {a : ℚ} (ha : 0 < a) :
    ((2:ℝ)^rational a)⁻¹ ≤ (a:ℝ) ∧ (a:ℝ) ≤ (2:ℝ)^rational a := by
  have hn : a.num.natAbs < 2^rational a := Nat.size_le.mp (by rw [rational_eq]; omega)
  have hd : a.den < 2^rational a := Nat.size_le.mp (by rw [rational_eq]; omega)
  have hn' : (a.num:ℝ) ≤ 2^rational a := by
    have hle : a.num ≤ (↑(2^rational a : ℕ) : ℤ) :=
      Int.le_natAbs.trans (by exact_mod_cast hn.le)
    exact_mod_cast hle
  have hd' : (a.den:ℝ) ≤ 2^rational a := by exact_mod_cast hd.le
  have hd₁ : (1:ℝ) ≤ a.den := by exact_mod_cast (show 1 ≤ a.den from a.den_pos)
  have hn₁ : (1:ℝ) ≤ a.num := by exact_mod_cast (show 1 ≤ a.num from Rat.num_pos.mpr ha)
  have hd₀ : (0:ℝ) < a.den := by exact_mod_cast a.den_pos
  rw [Rat.cast_def, le_div_iff₀ hd₀,div_le_iff₀ hd₀]
  constructor
  · rw [inv_mul_le_iff₀ (by positivity)]
    exact hd'.trans (le_mul_of_one_le_right (by positivity) hn₁)
  · exact hn'.trans (le_mul_of_one_le_right (by positivity) hd₁)

def precision (q : WeakOptimizationQuery n) := rational q.epsilon + normBits q.objective + 2

lemma precision_spec (q : WeakOptimizationQuery n) :
    ((2:ℝ)^precision q)⁻¹ ≤ (q.epsilon:ℝ)/4 ∧
    ((2:ℝ)^precision q)⁻¹ *
      Real.sqrt (realVec q.objective ⬝ᵥ realVec q.objective) ≤ q.epsilon := by
  have hm : ((2:ℝ)^precision q)⁻¹ * 2^normBits q.objective ≤ (q.epsilon:ℝ)/4 := by
    apply le_trans _ (div_le_div_of_nonneg_right (rational_bounds q.epsilon_pos).1 (by norm_num))
    apply le_of_eq
    unfold precision
    rw [pow_add,pow_add]
    field_simp
    ring
  have he : 0 < (q.epsilon:ℝ) := by exact_mod_cast q.epsilon_pos
  exact ⟨(le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))).trans hm,
    (mul_le_mul_of_nonneg_left (norm_le _) (by positivity)).trans (hm.trans (by linarith))⟩

lemma dot_nonneg (v : V n) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

lemma ball_add {x y z : V n} {ε : ℝ} (hy : y ∈ ball x (ε/4))
    (hz : z ∈ ball y (ε/4)) : z ∈ ball x ε := by
  let u := y-x
  let v := z-y
  have h₁ : u ⬝ᵥ u ≤ (ε/4)^2 := hy
  have h₂ : v ⬝ᵥ v ≤ (ε/4)^2 := hz
  have h := dot_nonneg (u-v)
  change (z-x) ⬝ᵥ (z-x) ≤ ε^2
  rw [show z-x = u+v by unfold u v; abel]
  simp only [dotProduct_sub,sub_dotProduct,dotProduct_add,add_dotProduct] at h ⊢
  nlinarith only [h,h₁,h₂,sq_nonneg ε]

lemma padded_ball {x : V n} {y : V (n+1)} {r : ℝ}
    (hy : y ∈ ball (vecCons 0 x) r) :
    (y 0)^2 ≤ r^2 ∧ vecTail y ∈ ball x r := by
  have h : (y 0)^2 + (vecTail y-x) ⬝ᵥ (vecTail y-x) ≤ r^2 := by
    simpa [ball,dotProduct,Fin.sum_univ_succ,vecTail,pow_two] using hy
  exact ⟨(le_add_of_nonneg_right (dot_nonneg _)).trans h,
    (le_add_of_nonneg_left (sq_nonneg _)).trans h⟩

lemma objectives {x y : V n} {r : ℝ} (hr : 0 ≤ r) (hy : y ∈ ball x r) (c : V n) :
    c ⬝ᵥ x ≤ c ⬝ᵥ y + r * Real.sqrt (c ⬝ᵥ c) := by
  have h : (y-x) ⬝ᵥ (y-x) ≤ r^2 := hy
  have hs : |c ⬝ᵥ (y-x)| ≤ r * Real.sqrt (c ⬝ᵥ c) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,Real.sq_sqrt (dot_nonneg c),mul_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_left h (dot_nonneg c))
    simpa only [dotProduct,pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c (y-x)
  rw [dotProduct_sub] at hs
  linarith only [(abs_le.mp hs).1]

/-- Each point of the inner set has a whole protected ball in the lifted space.
Its tail lies in the quarter-core, so it lies in K even if K is not closed. -/
theorem protected_ball {K : Set (V n)} {R : ℚ} (hK : circumscribed K R)
    (q : WeakOptimizationQuery n) {x : V n} (hx : x ∈ core K q.epsilon)
    {y : V (n+1)} (hy : y ∈ ball (vecCons 0 x) ((2^precision q)⁻¹)) :
    y ∈ cylinder (core K ((q.epsilon:ℝ)/4)) ∧
    y ∈ ball 0 (2^(rational R + 1)) ∧
    realVec q.objective ⬝ᵥ x ≤ realVec (pad q.objective) ⬝ᵥ y + q.epsilon := by
  obtain ⟨hh,ht⟩ := padded_ball hy
  have ht' := smaller (by positivity) (precision_spec q).1 ht
  have hcore : vecTail y ∈ core K ((q.epsilon:ℝ)/4) :=
    fun _ hz => hx (ball_add ht' hz)
  refine ⟨hcore,?_,?_⟩
  · have hR : 0 < (R:ℝ) := by exact_mod_cast hK.2.1
    have hyK : vecTail y ∈ K := hcore (center_mem _ _)
    have hs := smaller hR.le (rational_bounds hK.2.1).2 (hK.2.2.2 hyK)
    have ht2 : vecTail y ⬝ᵥ vecTail y ≤ ((2:ℝ)^rational R)^2 := by simpa [ball] using hs
    have h1 : ((2:ℝ)^precision q)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have h2 : (1:ℝ) ≤ 2^rational R := one_le_pow₀ (by norm_num)
    have hs0 := hh.trans (pow_le_pow_left₀ (by positivity) (h1.trans h2) 2)
    have he : y ⬝ᵥ y = (y 0)^2 + vecTail y ⬝ᵥ vecTail y := by
      simp [dotProduct,Fin.sum_univ_succ,vecTail,pow_two]
    simp only [ball,Set.mem_setOf_eq,sub_zero,he,pow_succ (2:ℝ) (rational R)]
    nlinarith only [hs0,ht2,sq_nonneg ((2:ℝ)^rational R)]
  · rw [pad_dot]
    exact (objectives (by positivity) ht _).trans (add_le_add_right (precision_spec q).2 _)

def calls (R : ℚ) (q : WeakOptimizationQuery n) :=
  4*(n+1)*(n+2)*(rational R + 1 + (rational q.epsilon +
    (2*(rationalVector q.objective + rationalVector q.objective)+3) + 2))+1

def primalRun (R : ℚ) (o : SepOracle n) (q : WeakOptimizationQuery n) : Run (n+1) :=
  traceRun (fun z => (step o q z,true)) (pad q.objective) (calls R q) 0
    (start (n+1) (rational R + 1))

/-- The first projection is the actual WOPT answer. The second counts WSEP calls,
including the last call when the zero objective terminates early. -/
def optimize (R : ℚ) (o : SepOracle n) (q : WeakOptimizationQuery n) : Option (Vec n) × ℕ :=
  let s := primalRun R o q
  (s.answer.map vecTail,s.queries.length)

theorem optimize_spec {K : Set (V n)} {R : ℚ} (hK : circumscribed K R)
    {o : SepOracle n} (ho : ∀ q, validSep K q (o q)) (q : WeakOptimizationQuery n) :
    validOpt K q (optimize R o q).1 ∧ (optimize R o q).2 ≤ calls R q := by
  let B := rational R + 1
  let b := precision q
  have hs := trace_spec (Nat.succ_lt_succ hK.1) (fun z => (step o q z,true))
    (pad q.objective) (calls R q) 0 (start (n+1) B) (Grid.initial _ B)
    (N := calls R q) (by omega)
  refine ⟨?_,hs.2.count⟩
  unfold optimize primalRun
  dsimp only
  rw [hs.1]
  obtain ⟨hf,hm⟩ := maximize_spec (B := B) (Nat.succ_lt_succ hK.1) b
    (step_spec ho q) (pad q.objective)
  let out := Grid.maximize B b (step o q) (pad q.objective)
  have hw (x : V n) (hx : x ∈ core K q.epsilon) :
      ∃ y ∈ out, realVec q.objective ⬝ᵥ x ≤
        realVec q.objective ⬝ᵥ realVec (vecTail y) + q.epsilon := by
    obtain ⟨z,hz,hbad⟩ := hm (vecCons 0 x)
      (fun _ h => (protected_ball hK q hx h).1)
      (fun _ h => (protected_ball hK q hx h).2.1)
    unfold improves at hbad
    push Not at hbad
    obtain ⟨y,hy,hle⟩ := hbad
    refine ⟨y,hy,?_⟩
    have hd := (protected_ball hK q hx hz).2.2.trans (add_le_add_left hle _)
    rw [pad_dot,tail_real] at hd
    exact hd
  change validOpt K q (out.map vecTail)
  cases e : out with
  | none =>
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨y,hy,_⟩ := hw x hx
    simp [e] at hy
  | some y =>
    refine ⟨hf y e,fun x hx => ?_⟩
    obtain ⟨z,hz,hle⟩ := hw x hx
    simp [e] at hz
    exact hz ▸ hle

end Weak727
