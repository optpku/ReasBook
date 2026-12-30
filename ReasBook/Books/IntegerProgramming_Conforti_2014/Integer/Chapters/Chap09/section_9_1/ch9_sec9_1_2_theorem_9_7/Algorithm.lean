/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_theorem_9_7
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_theorem_9_7.BitMachine

namespace FlatnessBits

/-- Two finite programs. The second reads the bits emitted by the first, and
uses only the remaining fuel. No certificate, oracle or clock is an argument. -/
structure Pipeline where
  first : Solver
  second : Solver

def Pipeline.runPair (s : Pipeline) (x : Bits) (fuel : ℕ) : Option (Bits × ℕ) := do
  let a ← run s.first.code x fuel
  let b ← run s.second.code a.1 (fuel - a.2)
  return (b.1, a.2 + b.2)

noncomputable def Pipeline.bound (s : Pipeline) : Polynomial ℕ :=
  s.first.bound + s.second.bound.comp s.first.bound

def Pipeline.Produces (s : Pipeline) (x z : Bits) : Prop :=
  ∃ cost, s.runPair x (s.bound.eval x.length) = some (z, cost)

theorem run_mono {p : Program} {x : Bits} {a : Bits × ℕ} {f g : ℕ}
    (h : run p x f = some a) (le : f ≤ g) : run p x g = some a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  unfold run at *
  exact stable h k

theorem evalMono (p : Polynomial ℕ) {x y : ℕ} (h : x ≤ y) :
    p.eval x ≤ p.eval y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    exact Nat.add_le_add hp hq
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left h n)

theorem Pipeline.compose {s : Pipeline} {x y z : Bits}
    (h : s.first.Produces x y) (g : s.second.Produces y z) : s.Produces x z := by
  obtain ⟨a, ha, hlen, hcost⟩ := Solver.measured h
  obtain ⟨b, hb, _, _⟩ := Solver.measured g
  have hm := evalMono s.second.bound (hlen.le.trans hcost)
  have ht : s.bound.eval x.length =
      s.first.bound.eval x.length + s.second.bound.eval (s.first.bound.eval x.length) := by
    rw [bound, Polynomial.eval_add, Polynomial.eval_comp]
  have h1 := run_mono ha (show s.first.bound.eval x.length ≤ s.bound.eval x.length by omega)
  have h2 := run_mono hb (show s.second.bound.eval y.length ≤ s.bound.eval x.length - a by omega)
  exact ⟨a+b, by simp [runPair, h1, h2]⟩

theorem Pipeline.trace {s : Pipeline} {x z : Bits} {fuel cost : ℕ}
    (h : s.runPair x fuel = some (z, cost)) :
    ∃ y a b, run s.first.code x fuel = some (y, a) ∧
      run s.second.code y (fuel - a) = some (z, b) ∧ cost = a + b ∧
      y.length < a ∧ z.length < b ∧ cost ≤ fuel := by
  cases ha : run s.first.code x fuel with
  | none => simp [runPair, ha] at h
  | some pair =>
    obtain ⟨y, a⟩ := pair
    cases hb : run s.second.code y (fuel - a) with
    | none => simp [runPair, ha, hb] at h
    | some result =>
      obtain ⟨out, b⟩ := result
      simp [runPair, ha, hb] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨y, a, b, rfl, hb, rfl, ?_⟩
      unfold run at ha hb
      have h₁ := cost_bounds ha
      have h₂ := cost_bounds hb
      simp only [List.length_nil, Nat.zero_add] at h₁ h₂
      omega

theorem Pipeline.unique {s : Pipeline} {x y z : Bits} {f g a b : ℕ}
    (h : s.runPair x f = some (y, a)) (k : s.runPair x g = some (z, b)) :
    y = z ∧ a = b := by
  obtain ⟨_, _, _, h₁, h₂, rfl, _⟩ := trace h
  obtain ⟨_, _, _, k₁, k₂, rfl, _⟩ := trace k
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (run_unique h₁ k₁)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (run_unique h₂ k₂)
  exact ⟨rfl, rfl⟩

def encodeAnswer {n : ℕ} : Sum (Fin n → ℤ) (Fin n → ℤ) → Bits
  | .inl z => false :: vector z
  | .inr d => true :: vector d

theorem encodeAnswer_injective {n : ℕ} : Function.Injective (@encodeAnswer n) := by
  intro x y h
  cases x <;> cases y <;> simp [encodeAnswer, vector_injective.eq_iff] at h ⊢ <;> assumption

def encodeCertificate {n : ℕ} {P : Set (Fin n → ℝ)}
    (c : Sum (IntegralPointCertificate P) (FlatDirectionCertificate P)) : Bits :=
  encodeAnswer (c.map (fun z ↦ z.1) (fun d ↦ d.1))

def PolytopeCorrect (s : Pipeline) (n : ℕ) : Prop :=
  ∀ {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
    (interior (rational_matrix_polyhedron A b)).Nonempty →
    IsCompact (rational_matrix_polyhedron A b) →
    ∃ c : Sum (IntegralPointCertificate (rational_matrix_polyhedron A b))
      (FlatDirectionCertificate (rational_matrix_polyhedron A b)),
      s.Produces (system A b) (encodeCertificate c)

/-- Open computational goal of Theorem 9.7 (2). One program pair for all inputs. -/
def UniformPolytopeFlatness : Prop := ∃ s : Pipeline, ∀ n, PolytopeCorrect s n

end FlatnessBits

namespace FlatnessBits

theorem flat_length {α : Type} {n : ℕ} (f : Fin n → α) (g : α → Bits) :
    ((List.ofFn f).flatMap g).length = ∑ i, (g (f i)).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.flatMap_cons, List.length_append, Fin.sum_univ_succ, ih]

theorem rationals_length {n : ℕ} (v : Fin n → ℚ) :
    (rationals v).length = 2 * EncodingSize.rationalVector v + n := by
  simp only [rationals, flat_length, rational_length, EncodingSize.rationalVector,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]

theorem system_length {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    (system A b).length = 2 * rational_linear_system_encoding_size A b +
      m * n + m + 2 * m.size + 2 * n.size + 2 := by
  simp only [system, List.length_append, natural_length, flat_length, rationals_length,
    rational_linear_system_encoding_size, rational_matrix_encoding_size,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring

theorem vector_size_ge {n : ℕ} (v : Fin n → ℚ) : n ≤ EncodingSize.rationalVector v := by
  calc
    n = ∑ _i : Fin n, (1 : ℕ) := by simp
    _ ≤ _ := by
      unfold EncodingSize.rationalVector
      exact Finset.sum_le_sum fun i _ ↦ by rw [EncodingSize.rational_eq]; omega

theorem size_bounds {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    rational_linear_system_encoding_size A b ≤ (system A b).length ∧
    (system A b).length ≤ 5 * rational_linear_system_encoding_size A b + 2 * n.size + 2 := by
  have hm : m.size ≤ m := Nat.size_le.mpr (Nat.lt_two_pow_self)
  have ha : m * n ≤ rational_matrix_encoding_size A := by
    calc
      m * n = ∑ _i : Fin m, n := by simp
      _ ≤ _ := by
        unfold rational_matrix_encoding_size
        exact Finset.sum_le_sum fun i _ ↦ vector_size_ge (A i)
  have hb := vector_size_ge b
  rw [system_length, rational_linear_system_encoding_size]
  omega

/-- Translate the measured bound back to the book's size at any fixed dimension. -/
theorem Pipeline.textbook_cost (s : Pipeline) (n : ℕ) :
    ∃ p : Polynomial ℕ, ∀ {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
      (z : Bits), s.Produces (system A b) z →
        ∃ cost, s.runPair (system A b) (s.bound.eval (system A b).length) = some (z,cost) ∧
          z.length < cost ∧ cost ≤ p.eval (rational_linear_system_encoding_size A b) := by
  refine ⟨s.bound.comp (Polynomial.C 5 * Polynomial.X + Polynomial.C (2 * n.size + 2)), ?_⟩
  intro m A b z h
  obtain ⟨cost, hc⟩ := h
  obtain ⟨_, _, _, _, _, heq, _, hz, hle⟩ := trace hc
  refine ⟨cost, hc, by omega, hle.trans ?_⟩
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_C]
  exact evalMono _ (by have := (size_bounds A b).2; omega)

end FlatnessBits
