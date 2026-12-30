/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FractionValue
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordPolynomial

/-! Form the rational system after x = B y + u. The polynomial covers the
arithmetic subcalls and the encoding of the resulting system. -/
open scoped Matrix
namespace FlatnessBits.WordAffineSystem
open FractionExpr FractionRows Columns Polynomial

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
  (B : Shape n) (u : Fin n → ℚ)

def entry (i : Fin m) (j : Fin n) := dot (A i) (fun k ↦ B k j)

theorem entry_val (i : Fin m) (j : Fin n) : val (entry A B i j) = (A * B) i j := by
  rw [entry, dot_val]
  rfl

def ticks (e : Expr) := FractionEval.charge (weight e) e

def cost := (∑ i, ∑ j, ticks (entry A B i j)) + ∑ i, ticks (slack A b u i)

def run : Option ((Matrix (Fin m) (Fin n) ℚ × (Fin m → ℚ)) × ℕ) := do
  let (M,t) ← FractionValue.tabulate m fun i ↦
    FractionValue.tabulate n fun j ↦ FractionValue.eval (entry A B i j)
  let (v,s) ← FractionValue.tabulate m fun i ↦ FractionValue.eval (slack A b u i)
  return ((Matrix.of M,v),t+s)

theorem execution : run A b B u = some ((A * B, b - A *ᵥ u),cost A b B u) := by
  have hr (i : Fin m) := FractionValue.tabulate_spec n
    (fun j ↦ FractionValue.eval (entry A B i j)) ((A * B) i) (fun j ↦ ticks (entry A B i j))
    (fun j ↦ by simp only [FractionValue.execution, entry_val, ticks])
  unfold run
  rw [FractionValue.tabulate_spec m _ (fun i ↦ (A * B) i)
    (fun i ↦ ∑ j, ticks (entry A B i j)) hr]
  have hs := FractionValue.tabulate_spec m
    (fun i ↦ FractionValue.eval (slack A b u i)) (b - A *ᵥ u) (fun i ↦ ticks (slack A b u i))
    (fun i ↦ by simp only [FractionValue.execution, slack_val, ticks])
  simp only [Option.bind_eq_bind, Option.bind_some, hs]
  rfl

private theorem sum_bound {d s t : ℕ} {f : Fin d → ℕ} (hd : d ≤ s) (h : ∀ i, f i ≤ t) :
    ∑ i, f i ≤ s*t := by
  have h' := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ h i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h'
  exact h'.trans (Nat.mul_le_mul_right _ hd)

theorem polynomial : ∃ p : Polynomial ℕ, ∀ {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (B : Shape n) (u : Fin n → ℚ),
    cost A b B u + rational_linear_system_encoding_size (A * B) (b - A *ᵥ u) ≤
      p.eval (n + rational_linear_system_encoding_size A b + rational_matrix_encoding_size B +
        EncodingSize.rationalVector u) := by
  let W : Polynomial ℕ := 9*X+8
  let T := WordPolynomial.limit W
  let L := 2*W
  refine ⟨X*(X*T)+X*T+(X*(X*L)+X*L),?_⟩
  intro m n A b B u
  let s := n + rational_linear_system_encoding_size A b + rational_matrix_encoding_size B +
    EncodingSize.rationalVector u
  let k := 9*s + 8
  have hm : m ≤ s := by
    have := vector_size_ge b
    unfold s rational_linear_system_encoding_size
    omega
  have hn : n ≤ s := by unfold s; omega
  have he (i j) : weight (entry A B i j) ≤ k := by
    have ha : EncodingSize.rationalVector (A i) ≤ rational_matrix_encoding_size A :=
      Finset.single_le_sum (f := fun k ↦ EncodingSize.rationalVector (A k))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hb := WordInner.col_size B j
    rw [entry,dot_weight]
    unfold k s rational_linear_system_encoding_size
    omega
  have hr (i) : weight (slack A b u i) ≤ k := by
    apply (slack_weight _ _ _ _).trans
    unfold k s
    omega
  simp only [T,L,W,eval_add,eval_mul,eval_X,WordPolynomial.limit_eval,eval_ofNat]
  change _ ≤ s*(s*FractionCost.limit k)+s*FractionCost.limit k+(s*(s*(2*k))+s*(2*k))
  simp only [cost,rational_linear_system_encoding_size, rational_matrix_encoding_size,
    EncodingSize.rationalVector_eq_sum]
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) (Nat.add_le_add ?_ ?_)
  · exact sum_bound hm fun i ↦ sum_bound hn fun j ↦
      (FractionValue.bound _).trans (FractionCost.mono (he i j))
  · exact sum_bound hm fun i ↦ (FractionValue.bound _).trans (FractionCost.mono (hr i))
  · refine sum_bound hm fun i ↦ sum_bound hn fun j ↦ ?_
    rw [← entry_val]
    exact (VertexLength.reduced_size _).trans (Nat.mul_le_mul_left 2 (he i j))
  · refine sum_bound hm fun i ↦ ?_
    rw [← slack_val]
    exact (VertexLength.reduced_size _).trans (Nat.mul_le_mul_left 2 (hr i))

end FlatnessBits.WordAffineSystem
