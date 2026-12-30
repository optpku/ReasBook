/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_ReducedSize
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Graph
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Projection

/-! Coefficient lengths through successive eliminations. The bound is
linear in the input bit length for fixed dimension. It is exponential in
the number of eliminated coordinates. -/

namespace FlatnessBits.Projection
open ReducedSize

variable {m n : ℕ}

def Fits (s : System n) (k : ℕ) : Prop :=
  (∀ i j, EncodingSize.rational (s.A i j) ≤ k) ∧
  (∀ i, EncodingSize.rational (s.b i) ≤ k)

def HeightFits (s : System n) (k : ℕ) : Prop :=
  (∀ i j, height (s.A i j) + 1 ≤ k) ∧ (∀ i, height (s.b i) + 1 ≤ k)

theorem height_mul (a b : ℚ) : height (a * b) ≤ height a + height b := by
  have ha : (a.den : ℤ) ≠ 0 := by exact_mod_cast a.den_ne_zero
  have hb : (b.den : ℤ) ≠ 0 := by exact_mod_cast b.den_ne_zero
  have eq : a * b = Rat.divInt (a.num * b.num) ((a.den : ℤ) * b.den) := by
    rw [← Rat.divInt_mul_divInt, Rat.num_divInt_den, Rat.num_divInt_den]
  have hd : (a*b).den ≤ a.den * b.den := by
    rw [eq]
    simpa using Int.natAbs_le_of_dvd_ne_zero
      (Rat.den_dvd (a.num * b.num) ((a.den : ℤ) * b.den)) (mul_ne_zero ha hb)
  have hn : (a*b).num.natAbs ≤ a.num.natAbs * b.num.natAbs := by
    rw [eq, ← Int.natAbs_mul]
    by_cases h : a.num * b.num = 0
    · rw [(Rat.divInt_eq_zero (mul_ne_zero ha hb)).mpr h,h]
      simp
    exact Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd _ (mul_ne_zero ha hb)) h
  have aux (u v : ℕ) : (u*v).size ≤ u.size + v.size := by
    rw [Nat.size_le, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self _) (Nat.lt_size_self _)
  exact max_le ((Nat.size_le_size hn).trans ((aux _ _).trans
    (Nat.add_le_add (le_max_left _ _) (le_max_left _ _))))
    ((Nat.size_le_size hd).trans ((aux _ _).trans
      (Nat.add_le_add (le_max_right _ _) (le_max_right _ _))))

theorem height_sub (a b : ℚ) : height (a - b) ≤ height a + height b + 1 := by
  rw [sub_eq_add_neg]
  have e : height (-b) = height b := by simp [height]
  exact (height_add _ _).trans_eq (by rw [e])

theorem combine_height (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (v : Fin m → ℚ) (k : ℕ)
    (ha : ∀ i, height (A i (Fin.last n)) + 1 ≤ k)
    (hv : ∀ i, height (v i) + 1 ≤ k) (r : Index m) :
    height (combine A v r) + 1 ≤ 4 * k := by
  rcases r with ⟨i,j⟩|i
  · rw [combine]
    have h₁ := height_mul (A i (Fin.last n)) (v j)
    have h₂ := height_mul (A j (Fin.last n)) (v i)
    have h₃ := height_sub (A i (Fin.last n) * v j) (A j (Fin.last n) * v i)
    have := ha i
    have := ha j
    have := hv i
    have := hv j
    omega
  · rw [combine]
    have := hv i
    omega

theorem step_height (s : System (n + 1)) (k : ℕ) (h : HeightFits s k) :
    HeightFits (step s.A s.b) (4 * k) := by
  constructor
  · intro i j
    exact combine_height s.A (fun r ↦ s.A r j.castSucc) k
      (fun r ↦ h.1 r _) (fun r ↦ h.1 r _) ((rows s.A).get i)
  · intro i
    exact combine_height s.A s.b k (fun r ↦ h.1 r _) h.2 ((rows s.A).get i)

theorem first_height (s : System (n + 1)) (k : ℕ) (h : HeightFits s k) :
    HeightFits (first s) (4^n * k) := by
  induction n generalizing k with
  | zero => simpa [first] using h
  | succ n ih =>
    rw [first, pow_succ, mul_assoc]
    exact ih _ _ (step_height s k h)

theorem first_fits (s : System (n + 1)) (k : ℕ) (h : Fits s k) :
    Fits (first s) (2 * (4^n * (k + 1)) + 1) := by
  have start (q : ℚ) (hq : EncodingSize.rational q ≤ k) : height q + 1 ≤ k + 1 := by
    rw [EncodingSize.rational_eq] at hq
    unfold height
    omega
  have t := first_height s (k + 1)
    ⟨fun i j ↦ start _ (h.1 i j), fun i ↦ start _ (h.2 i)⟩
  have finish (q : ℚ) (hq : height q + 1 ≤ 4^n * (k + 1)) :
      EncodingSize.rational q ≤ 2 * (4^n * (k + 1)) + 1 := by
    rw [EncodingSize.rational_eq]
    unfold height at hq
    omega
  exact ⟨fun i j ↦ finish _ (t.1 i j), fun i ↦ finish _ (t.2 i)⟩

theorem graph_fits (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (d : Fin n → ℤ) :
    Fits (⟨m + 2, Graph.mat A d, Graph.rhs b⟩ : System (n + 1))
      (rational_linear_system_encoding_size A b + EncodingSize.integerVector d + 3) := by
  let k := rational_linear_system_encoding_size A b + EncodingSize.integerVector d + 3
  have h0 : EncodingSize.rational 0 ≤ k :=
    (show EncodingSize.rational 0 ≤ 3 by decide).trans (Nat.le_add_left _ _)
  have h1 : EncodingSize.rational 1 ≤ k :=
    (show EncodingSize.rational 1 ≤ 3 by decide).trans (Nat.le_add_left _ _)
  have hneg (q : ℚ) : EncodingSize.rational (-q) = EncodingSize.rational q := by simp
  have hd (j : Fin n) : EncodingSize.rational (d j : ℚ) ≤ k := by
    have hh := RestoreSize.entry_size d j
    have he : EncodingSize.rational (d j : ℚ) = EncodingSize.integer (d j) + 1 := by
      simp
    unfold k
    omega
  have he {r : ℕ} (v : Fin r → ℚ) (i : Fin r) :
      EncodingSize.rational (v i) ≤ EncodingSize.rationalVector v :=
    Finset.single_le_sum (f := fun t ↦ EncodingSize.rational (v t))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  change (∀ i j, EncodingSize.rational (Graph.mat A d i j) ≤ k) ∧
         (∀ i, EncodingSize.rational (Graph.rhs b i) ≤ k)
  constructor
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ (n := m)]
    refine ⟨?_,?_,?_⟩
    · rw [Fin.forall_fin_succ]
      exact ⟨h1, fun j ↦ (hneg (d j)).le.trans (hd j)⟩
    · rw [Fin.forall_fin_succ]
      exact ⟨(hneg 1).le.trans h1, hd⟩
    · intro i
      rw [Fin.forall_fin_succ]
      refine ⟨h0, ?_⟩
      intro j
      change EncodingSize.rational (A i j) ≤ k
      have hrow : EncodingSize.rationalVector (A i) ≤ rational_matrix_encoding_size A :=
        Finset.single_le_sum (f := fun t ↦ EncodingSize.rationalVector (A t))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      unfold k rational_linear_system_encoding_size
      exact (he (A i) j).trans (hrow.trans (by omega))
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ]
    refine ⟨h0, h0, ?_⟩
    intro i
    change EncodingSize.rational (b i) ≤ k
    unfold k rational_linear_system_encoding_size
    exact (he b i).trans (by omega)

end FlatnessBits.Projection
