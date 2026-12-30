/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordFrameMatrix

/-! Return the matrix and center in the original coordinate system.
The bound includes the arithmetic subcalls and output representation length. -/
open scoped Matrix
namespace FlatnessBits.WordBackMap
open Columns FractionRows FractionExpr Polynomial

variable {n : ℕ} (B W : Shape n) (u : Fin n → ℚ) (D : Shape n) (a : Fin n → ℚ)

def dot (r v : Fin n → ℚ) : Expr := total fun j ↦ .mul (.lit (r j)) (.lit (v j))

def entry (i j : Fin n) := dot (D i) (fun k ↦ W k j)

def coord (i : Fin n) : Expr := .add (.lit (u i)) (dot (B i) a)

theorem entry_val (i j : Fin n) : val (entry W D i j) = (D * W) i j := by
  rw [entry, dot, total_val]
  rfl

theorem coord_val (i : Fin n) : val (coord B u a i) = (u + B *ᵥ a) i := by
  rw [coord, val, dot, total_val]
  rfl

def charge (e : Expr) := FractionEval.charge (weight e) e

def cost := (∑ i, ∑ j, charge (entry W D i j)) + ∑ i, charge (coord B u a i)

def run : Option ((Shape n × (Fin n → ℚ)) × ℕ) := do
  let (M,t) ← FractionValue.tabulate n fun i ↦
    FractionValue.tabulate n fun j ↦ FractionValue.eval (entry W D i j)
  let (v,s) ← FractionValue.tabulate n fun i ↦ FractionValue.eval (coord B u a i)
  return ((Matrix.of M,v),t+s)

theorem execution : run B W u D a = some ((D * W, u + B *ᵥ a), cost B W u D a) := by
  have hm := FractionValue.tabulate_spec n
    (fun i ↦ FractionValue.tabulate n fun j ↦ FractionValue.eval (entry W D i j))
    (fun i j ↦ (D * W) i j) (fun i ↦ ∑ j, charge (entry W D i j))
    (fun i ↦ FractionValue.tabulate_spec n _ _ _ (fun j ↦ by
      rw [FractionValue.execution, entry_val]; rfl))
  have hv := FractionValue.tabulate_spec n (fun i ↦ FractionValue.eval (coord B u a i))
    (u + B *ᵥ a) (fun i ↦ charge (coord B u a i))
    (fun i ↦ by dsimp only; rw [FractionValue.execution, coord_val]; rfl)
  unfold run
  rw [hm, hv]
  rfl

private theorem dot_size {r v : Fin n → ℚ} {s : ℕ}
    (hr : ∀ j, EncodingSize.rational (r j) ≤ s) (hv : ∀ j, EncodingSize.rational (v j) ≤ s) :
    weight (dot r v) ≤ 4 + n * (2*s + 8) := by
  rw [dot, total_weight, show n * (2*s + 8) = ∑ _j : Fin n, (2*s + 8) by simp]
  refine Nat.add_le_add_left (Finset.sum_le_sum fun j _ ↦ ?_) _
  have := hr j
  have := hv j
  simp only [weight]
  omega

private theorem total_le (f : Fin n → ℕ) (t : ℕ) (hf : ∀ i, f i ≤ t) :
    ∑ i, f i ≤ n * t := by
  rw [show n*t = ∑ _i : Fin n, t by simp]
  exact Finset.sum_le_sum fun i _ ↦ hf i

theorem polynomial (d : ℕ) :
    ∃ p : Polynomial ℕ, ∀ (B W : Shape d) (u : Fin d → ℚ) (D : Shape d) (a : Fin d → ℚ),
      cost B W u D a + (system (D * W) (u + B *ᵥ a)).length ≤
        p.eval (rational_matrix_encoding_size B + rational_matrix_encoding_size W +
          EncodingSize.rationalVector u + rational_linear_system_encoding_size D a) := by
  let w : Polynomial ℕ := X + 8 + C d * (2 * X + 8)
  let t := WordPolynomial.limit w
  refine ⟨C d * (C d * t) + C d * t + (2 * (C d * (C d * (2*w)) + C d * (2*w)) +
    C d * C d + C d + 2 * C d.size + 2 * C d.size + 2), ?_⟩
  intro B W u D a
  let s := rational_matrix_encoding_size B + rational_matrix_encoding_size W +
    EncodingSize.rationalVector u + rational_linear_system_encoding_size D a
  have hv (v : Fin d → ℚ) (h : EncodingSize.rationalVector v ≤ s) (j : Fin d) :
      EncodingSize.rational (v j) ≤ s :=
    (Finset.single_le_sum (f := fun i ↦ EncodingSize.rational (v i))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans h
  have hm (M : Shape d) (h : rational_matrix_encoding_size M ≤ s) (i : Fin d) :=
    hv (M i) ((Finset.single_le_sum (f := fun j ↦ EncodingSize.rationalVector (M j))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h)
  have hW := hm W (by unfold s; omega)
  have hD := hm D (by unfold s rational_linear_system_encoding_size; omega)
  have hB := hm B (by unfold s; omega)
  have ha := hv a (by unfold s rational_linear_system_encoding_size; omega)
  have hu := hv u (by unfold s; omega)
  have ew : w.eval s = s + 8 + d * (2*s + 8) := by simp [w]
  have he (i j : Fin d) : weight (entry W D i j) ≤ w.eval s := by
    rw [ew]
    exact (dot_size (v := fun k ↦ W k j) (hD i) (fun k ↦ hW k j)).trans (by omega)
  have hc (i : Fin d) : weight (coord B u a i) ≤ w.eval s := by
    rw [ew, coord, weight, weight]
    have := dot_size (hB i) ha
    have := hu i
    omega
  have hcost : cost B W u D a ≤ d * (d * t.eval s) + d * t.eval s := by
    rw [show t.eval s = FractionCost.limit (w.eval s) from WordPolynomial.limit_eval _ _]
    exact Nat.add_le_add
      (total_le _ _ fun i ↦ total_le _ _ fun j ↦
        (FractionValue.bound _).trans (FractionCost.mono (he i j)))
      (total_le _ _ fun i ↦ (FractionValue.bound _).trans (FractionCost.mono (hc i)))
  have hsize : rational_linear_system_encoding_size (D * W) (u + B *ᵥ a) ≤
      d * (d * (2 * w.eval s)) + d * (2 * w.eval s) := by
    unfold rational_linear_system_encoding_size rational_matrix_encoding_size EncodingSize.rationalVector
    refine Nat.add_le_add (total_le _ _ fun i ↦ total_le _ _ fun j ↦ ?_)
      (total_le _ _ fun i ↦ ?_)
    · rw [← entry_val]
      exact (VertexLength.reduced_size _).trans (Nat.mul_le_mul_left _ (he i j))
    · rw [← coord_val]
      exact (VertexLength.reduced_size _).trans (Nat.mul_le_mul_left _ (hc i))
  rw [system_length]
  simp only [eval_add, eval_mul, eval_C, eval_ofNat]
  refine Nat.add_le_add hcost ?_
  iterate 5 apply Nat.add_le_add_right
  exact Nat.mul_le_mul_left 2 hsize

end FlatnessBits.WordBackMap
