/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_GlobalDescent

/-! A feasible zero-dimensional leaf needs no remaining search. Replay its
substitutions immediately. A positive-dimensional residual remains an
explicit obligation, accompanied by the rounding certificate. -/
namespace FlatnessBits.DescentResult
open LiftPath BranchSearch Polynomial
open Binary (Witness Built pathPolynomial eval_pathPolynomial)
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

inductive Result (n : ℕ) where
  | infeasible
  | found (z : Fin n → ℤ)
  | pending (r : Residual n)

def payload : Result n → ℕ
  | .infeasible => 0
  | .found z => EncodingSize.integerVector z
  | .pending r => r.costSize

def sound : Result n → Prop
  | .infeasible => ¬ contains_integral_point (rational_matrix_polyhedron A b)
  | .found z => z ∈ points A b
  | .pending r => 0 < r.s.n ∧ r.s.n ≤ n ∧ GlobalDescent.Reduced A b (some r) ∧
      ∃ y, r.ellipsoid = some y ∧ FrameRounding.Valid r.s.A r.s.b y

def finish (a : Answer n) (t : ℕ) : Option (Result n × ℕ) := do
  match a with
  | none => return (.infeasible, t)
  | some r =>
    if r.s.n = 0 then
      let w ← r.path.replay 0
      return (.found w.point, t + w.ticks)
    else return (.pending r, t)

theorem recover (r : Residual n) (h : GlobalDescent.Reduced A b (some r))
    (z : Fin r.s.n → ℤ) (hz : z ∈ points r.s.A r.s.b) :
    ∃ w, r.path.replay z = some w ∧ w.point ∈ points A b ∧ Built w ∧
      w.dataSize = r.path.size + EncodingSize.integerVector z ∧ w.trace.length + r.s.n = n := by
  obtain ⟨w, hw, hp, hb, hs, hd⟩ := r.path.exact z
  exact ⟨w, hw, h.2.1 ⟨z, hz, hp.symm⟩, hb, hs, hd⟩

theorem zero (r : Residual n) (h : GlobalDescent.Reduced A b (some r)) (he : r.s.n = 0) :
    ∃ w, r.path.replay 0 = some w ∧ w.point ∈ points A b ∧
      w.ticks ≤ (pathPolynomial n).eval r.path.size ∧
      EncodingSize.integerVector w.point ≤ n.factorial * r.path.size := by
  have hz : (0 : Fin r.s.n → ℤ) ∈ points r.s.A r.s.b := by
    obtain ⟨x, hx⟩ := h.1.2.1.mono interior_subset
    have e : (Int.cast ∘ (0 : Fin r.s.n → ℤ) : Fin r.s.n → ℝ) = x := by
      funext i
      have := i.isLt
      omega
    change Int.cast ∘ (0 : Fin r.s.n → ℤ) ∈ rational_matrix_polyhedron r.s.A r.s.b
    rwa [e]
  obtain ⟨w, hw, hp, hb, hs, _⟩ := recover A b r h 0 hz
  have es : EncodingSize.integerVector (0 : Fin r.s.n → ℤ) = 0 := by
    generalize r.s.n = k at he ⊢
    subst k
    simp [EncodingSize.integerVector]
  rw [es, Nat.add_zero] at hs
  exact ⟨w, hw, hp, by rw [eval_pathPolynomial, ← hs]; exact hb.total,
    by rw [← hs]; exact hb.size⟩

theorem pending (r : Residual n) (h : GlobalDescent.Reduced A b (some r))
    (he : r.s.n ≠ 0) : sound A b (.pending r) := by
  refine ⟨Nat.pos_of_ne_zero he, r.path.dimension, h, ?_⟩
  have hy := h.1.2.2
  cases e : r.ellipsoid with
  | none => rw [e] at hy; exact (he hy).elim
  | some y => rw [e] at hy; exact ⟨y, rfl, hy⟩

noncomputable def budget (n : ℕ) (p : Polynomial ℕ) :=
  p + (pathPolynomial n).comp p + C n.factorial * p

theorem finished (a : Answer n) (t : ℕ) (h : GlobalDescent.Reduced A b a)
    (p : Polynomial ℕ) (x : ℕ) (hb : t + size a ≤ p.eval x) :
    ∃ y u, finish a t = some (y, u) ∧ sound A b y ∧ u + payload y ≤ (budget n p).eval x := by
  simp only [budget, eval_add, eval_comp, eval_mul, eval_C]
  have h₁ := hb.trans ((Nat.le_add_right _ ((pathPolynomial n).eval (p.eval x))).trans
    (Nat.le_add_right _ (n.factorial * p.eval x)))
  cases a with
  | none => exact ⟨.infeasible, t, rfl, h, h₁⟩
  | some r =>
    by_cases he : r.s.n = 0
    · obtain ⟨w, hw, hp, ht, hs⟩ := zero A b r h he
      have hr : r.path.size ≤ p.eval x :=
        (Nat.le_add_right _ _).trans ((Nat.le_add_left _ _).trans hb)
      refine ⟨.found w.point, t + w.ticks, ?_, hp,
        Nat.add_le_add (Nat.add_le_add ((Nat.le_add_right _ _).trans hb)
          (ht.trans (evalMono _ hr))) (hs.trans (Nat.mul_le_mul_left _ hr))⟩
      simp [finish, he, hw]
    · exact ⟨.pending r, t, by simp [finish, he], pending A b r h he, h₁⟩

end FlatnessBits.DescentResult
