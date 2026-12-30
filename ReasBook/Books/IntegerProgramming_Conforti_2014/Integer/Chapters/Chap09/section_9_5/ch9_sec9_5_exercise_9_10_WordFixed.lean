/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_WordExtrema
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_EndpointSize
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DetSign

/-! Check whether a nonzero functional projects to a singleton.
The counted instructions come from projection, endpoint extraction and
sign tests. List construction and control are outside this count. -/

namespace FlatnessBits.WordFixed
open FractionExpr Polynomial
variable {n : ℕ} (v : Fin n → ℚ)

def flag : Option (ℚ × ℚ) → Bool
  | none => false
  | some (l,u) => decide (v ≠ 0) && decide (l = u)

theorem flag_iff (z : Option (ℚ × ℚ)) :
    flag v z = true ↔ v ≠ 0 ∧ ∃ l, z = some (l,l) := by
  rcases z with _ | ⟨l,u⟩ <;> simp [flag]
  grind

private def scan : List (Fin n) → Option (Bool × ℕ)
  | [] => some (false,0)
  | j :: js => do
    let (nz,t) ← DetSign.test (.lit (v j))
    let (any,u) ← scan js
    return (nz || any,t+u)

private def charges (js : List (Fin n)) :=
  (js.map (fun j ↦ DetSign.subtotal (.lit (v j)))).sum

private theorem scan_spec (js : List (Fin n)) :
    scan v js = some (js.any (fun j ↦ decide (v j ≠ 0)), charges v js) := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [scan, DetSign.execution, val, ih, charges]

private theorem scan_all :
    scan v (List.finRange n) = some (decide (v ≠ 0), charges v (List.finRange n)) := by
  rw [scan_spec]
  congr 2
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true,funext_iff]

private def equalEnds : Option (ℚ × ℚ) → Option (Bool × ℕ)
  | none => some (false,0)
  | some (l,u) => do
    let (apart,t) ← DetSign.test (.sub (.lit l) (.lit u))
    return (!apart,t)

private def compareCost : Option (ℚ × ℚ) → ℕ
  | none => 0
  | some (l,u) => DetSign.subtotal (.sub (.lit l) (.lit u))

variable (s : Projection.System (n + 1))

def run : Option (Bool × ℕ) := do
  let (z,t) ← WordExtrema.read s
  let (nz,u) ← scan v (List.finRange n)
  let (same,w) ← equalEnds z
  return (nz && same,t+u+w)

def cost := WordExtrema.subtotal s + charges v (List.finRange n) +
  compareCost (Endpoints.bounds (Projection.first s).A (Projection.first s).b)

theorem execution : run v s =
    some (flag v (Endpoints.bounds (Projection.first s).A (Projection.first s).b),cost v s) := by
  rw [run, WordExtrema.read_spec, scan_all, cost]
  rcases Endpoints.bounds (Projection.first s).A (Projection.first s).b with _ | ⟨l,u⟩ <;>
    simp [equalEnds,DetSign.execution,compareCost,val,flag,sub_eq_zero]

private theorem scan_bound (x : ℕ) (h : ∀ j, EncodingSize.rational (v j) ≤ x)
    (js : List (Fin n)) :
    charges v js ≤ js.length * (2 * FractionCost.limit (x+8)) := by
  induction js with
  | nil => simp [charges]
  | cons j js ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm (_ * _)]
    have hw : weight (.lit (v j)) + 6 ≤ x+8 := by rw [weight]; have := h j; omega
    exact Nat.add_le_add ((DetSign.bound _).trans
      (Nat.mul_le_mul_left _ (FractionCost.mono hw))) ih

private theorem compare_bound (t : Projection.System 1) (k : ℕ) (h : Projection.Fits t k) :
    compareCost (Endpoints.bounds t.A t.b) ≤ 2 * FractionCost.limit (4*k+16) := by
  cases he : Endpoints.bounds t.A t.b with
  | none => exact Nat.zero_le _
  | some pair =>
    obtain ⟨l,u⟩ := pair
    have := Endpoints.bounds_size t.A t.b (fun i ↦ h.1 i 0) h.2 he
    apply (DetSign.bound _).trans
    apply Nat.mul_le_mul_left
    apply FractionCost.mono
    simp only [weight]
    omega

theorem polynomial (n : ℕ) : ∃ p : Polynomial ℕ, ∀ (v : Fin n → ℚ)
    (s : Projection.System (n + 1)) (x : ℕ),
    (∀ j, EncodingSize.rational (v j) ≤ x) → s.m ≤ x+2 → Projection.Fits s (x+3) →
    cost v s ≤ p.eval x := by
  let k : Polynomial ℕ := 2 * (C (4^n) * (X + 3 + 1)) + 1
  refine ⟨ProjectionPolynomial.poly n + C n * (2 * WordPolynomial.limit (X+8)) +
    2 * WordPolynomial.limit (4*k+16), ?_⟩
  intro v s x hv hm hf
  have hc := scan_bound v x hv (List.finRange n)
  rw [List.length_finRange] at hc
  have hd := compare_bound _ _ (Projection.first_fits s _ hf)
  simp only [k, eval_add,eval_mul,eval_ofNat,eval_X,eval_C,eval_one,WordPolynomial.limit_eval]
  exact Nat.add_le_add (Nat.add_le_add (WordExtrema.read_bound s x hm hf) hc) hd

end FlatnessBits.WordFixed
