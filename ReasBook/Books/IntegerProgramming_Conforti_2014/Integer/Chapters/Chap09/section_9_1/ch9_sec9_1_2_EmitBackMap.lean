/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordBackMap
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_EmitNatural

/-! Evaluate and emit the entries and center in row-major order.
Instruction counts cover the two header emissions and the supplied expression
subprograms. List traversal and concatenation remain external. -/
open scoped Matrix
namespace FlatnessBits.EmitBackMap
open Columns FractionExpr WordBackMap Polynomial

def collect : (n : ℕ) → (Fin n → Option (Bits × ℕ)) → Option (Bits × ℕ)
  | 0, _ => some ([],0)
  | n+1, f => do
    let (x,t) ← f 0
    let (xs,u) ← collect n (fun i ↦ f i.succ)
    return (x ++ xs,t+u)

theorem collect_spec {α : Type} {n : ℕ} (f : Fin n → Option (Bits × ℕ))
    (v : Fin n → α) (enc : α → Bits) (b : ℕ)
    (h : ∀ i, ∃ t, f i = some (enc (v i), t) ∧ t ≤ b) :
    ∃ t, collect n f = some ((List.ofFn v).flatMap enc, t) ∧ t ≤ n * b := by
  induction n with
  | zero => exact ⟨0, by simp [collect], by simp⟩
  | succ n ih =>
    obtain ⟨t,ht,bt⟩ := h 0
    obtain ⟨u,hu,bu⟩ := ih (fun i ↦ f i.succ) (fun i ↦ v i.succ) (fun i ↦ h i.succ)
    refine ⟨t+u, ?_, by rw [Nat.succ_mul]; omega⟩
    rw [collect, ht, hu, List.ofFn_succ, List.flatMap_cons]
    rfl

variable {n : ℕ}
def run (get : Expr → Option (Bits × ℕ)) (B W : Shape n) (u : Fin n → ℚ)
    (D : Shape n) (a : Fin n → ℚ) : Option (Bits × ℕ) := do
  let (m,s) ← EmitNatural.emit (Binary.word n.size n)
  let (k,t) ← EmitNatural.emit (Binary.word n.size n)
  let (M,r) ← collect n fun i ↦ collect n fun j ↦ get (entry W D i j)
  let (v,l) ← collect n fun i ↦ get (coord B u a i)
  return (m ++ k ++ M ++ v, s+t+r+l)

private theorem dot_size {r v : Fin n → ℚ} {s : ℕ}
    (hr : ∀ j, EncodingSize.rational (r j) ≤ s) (hv : ∀ j, EncodingSize.rational (v j) ≤ s) :
    weight (dot r v) ≤ 4 + n * (2*s + 8) := by
  rw [dot, FractionRows.total_weight, show n * (2*s + 8) = ∑ _j : Fin n, (2*s + 8) by simp]
  refine Nat.add_le_add_left (Finset.sum_le_sum fun j _ ↦ ?_) _
  have := hr j
  have := hv j
  simp only [weight]
  omega

theorem polynomial (get : Expr → Option (Bits × ℕ)) (p : Polynomial ℕ)
    (h : ∀ e, ∃ t, get e = some (rational (val e), t) ∧ t ≤ p.eval (weight e))
    (d : ℕ) :
    ∃ q : Polynomial ℕ, ∀ (B W : Shape d) (u : Fin d → ℚ) (D : Shape d) (a : Fin d → ℚ),
      ∃ t, run get B W u D a = some (system (D * W) (u + B *ᵥ a),t) ∧
        t ≤ q.eval (rational_matrix_encoding_size B + rational_matrix_encoding_size W +
          EncodingSize.rationalVector u + rational_linear_system_encoding_size D a) := by
  let w : Polynomial ℕ := X + 8 + C d * (2 * X + 8)
  let header := EmitNatural.cost d.size d
  refine ⟨C (header + header) + C d * (C d * p.comp w) + C d * p.comp w, ?_⟩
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
  let b := p.eval (w.eval s)
  have hm' := collect_spec (fun i ↦ collect d fun j ↦ get (entry W D i j))
    (fun i ↦ (D*W) i) rationals (d*b) (by
      intro i
      apply collect_spec (fun j ↦ get (entry W D i j)) ((D*W) i) rational b
      intro j
      obtain ⟨t,ht,bt⟩ := h (entry W D i j)
      rw [entry_val] at ht
      exact ⟨t,ht,bt.trans (evalMono p (he i j))⟩)
  have hv' := collect_spec (fun i ↦ get (coord B u a i)) (u + B *ᵥ a) rational b (by
    intro i
    obtain ⟨t,ht,bt⟩ := h (coord B u a i)
    rw [coord_val] at ht
    exact ⟨t,ht,bt.trans (evalMono p (hc i))⟩)
  obtain ⟨r,hr,br⟩ := hm'
  obtain ⟨l,hl,bl⟩ := hv'
  refine ⟨header+header+r+l, ?_, ?_⟩
  · rw [run, EmitNatural.execution _ _ le_rfl, hr, hl]
    rfl
  · simp only [eval_add, eval_C, eval_mul, eval_comp]
    exact Nat.add_le_add (Nat.add_le_add_left br _) bl

end FlatnessBits.EmitBackMap
