/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordVertex
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_VertexList
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DetRowSize
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DetSign

/-! Visit ordered tuples, retaining every occurrence of a feasible vertex.
Only successful determinant and feasibility tests lead to coordinate recovery.
The count includes the arithmetic instructions of all visited tuples. -/

namespace FlatnessBits.WordVertices
open VertexTest DetRows FractionExpr Polynomial
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def row (r : Fin n → Fin m) : Option (Option (Fin n → ℚ) × ℕ) := do
  let (ok,t) ← DetSign.test (denom A r)
  if !ok then return (none,t)
  let (feas,u) ← FractionCost.run (rows A b r)
  if !feas then return (none,t+u)
  let (v,s) ← WordVertex.run A b r
  return (some v,t+u+s)

def charge (r : Fin n → Fin m) :=
  let t := DetSign.subtotal (denom A r)
  if (A.submatrix r id).det = 0 then t else
    let u := ((rows A b r).map FractionEval.steps).sum
    if feasible A b (candidate A b r) then t+u+WordVertex.cost A b r else t+u

theorem row_spec (r : Fin n → Fin m) :
    row A b r = some ((if VertexList.valid A b r then some (candidate A b r) else none),
      charge A b r) := by
  by_cases h : (A.submatrix r id).det = 0
  · simp [row, DetSign.execution, denom_val, h, VertexList.valid, charge]
  have hu := isUnit_iff_ne_zero.mpr h
  have hf := Bool.eq_iff_iff.mpr (rows_spec A b r hu)
  cases he : feasible A b (candidate A b r) <;>
    simp [row, DetSign.execution, denom_val, h, FractionCost.execution, hf, he,
      WordVertex.execution A b r hu, VertexList.valid, charge]

def scan : List (Fin n → Fin m) → Option (List (Fin n → ℚ) × ℕ)
  | [] => some ([],0)
  | r :: rs => do
    let (x,t) ← row A b r
    let (xs,u) ← scan rs
    return (x.toList ++ xs,t+u)

theorem scan_spec (rs : List (Fin n → Fin m)) :
    scan A b rs = some ((rs.filter (VertexList.valid A b)).map (candidate A b),
      (rs.map (charge A b)).sum) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases h : VertexList.valid A b r <;> simp [scan, row_spec, ih, h]

def run := scan A b (tuples m n)
def cost := ((tuples m n).map (charge A b)).sum

theorem execution : run A b = some (VertexList.points A b, cost A b) :=
  scan_spec A b _

theorem polynomial (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ),
    cost A b ≤ p.eval (n + rational_linear_system_encoding_size A b) := by
  obtain ⟨p,hp⟩ := DetRowSize.polynomial n
  obtain ⟨q,hq⟩ := WordVertex.polynomial n
  let z := rational_linear_system_encoding_size (m:=n) (n:=n) 0 0
  let u := p.comp (X + C z)
  refine ⟨X^n * (2*WordPolynomial.limit (u+6) + X*WordPolynomial.limit u + q),?_⟩
  intro m A b
  let s := n + rational_linear_system_encoding_size A b
  have hm : m ≤ s := by
    have := vector_size_ge b
    unfold s rational_linear_system_encoding_size
    omega
  let k := u.eval s
  let B := 2*FractionCost.limit (k+6) + s*FractionCost.limit k + q.eval s
  have hrow (r : Fin n → Fin m) : charge A b r ≤ B := by
    have hk : p.eval (WordSandwich.size A b 0 0) = k := by
      simp only [k,u,eval_comp,eval_add,eval_X,eval_C,z,s,WordSandwich.size]
    obtain ⟨hd,hr,_⟩ := hp A b 0 0 r
    rw [hk] at hd hr
    have ht := (DetSign.bound _).trans
      (Nat.mul_le_mul_left 2 (FractionCost.mono (Nat.add_le_add_right hd 6)))
    have hu := FractionCost.sum_bound _ _ hr
    rw [show (rows A b r).length = m by simp [rows]] at hu
    have hv := hu.trans (Nat.mul_le_mul_right _ hm)
    have hx : WordVertex.cost A b r ≤ q.eval s := hq A b r
    simp only [charge,B]
    split_ifs <;> omega
  simp only [eval_mul, eval_add, eval_X, eval_pow, eval_ofNat, WordPolynomial.limit_eval]
  change cost A b ≤ s^n * B
  have hall (rs : List (Fin n → Fin m)) : (rs.map (charge A b)).sum ≤ rs.length * B := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm (_ * _)]
      exact Nat.add_le_add (hrow r) ih
  apply (hall (tuples m n)).trans
  rw [tuples_length]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm n)

end FlatnessBits.WordVertices
