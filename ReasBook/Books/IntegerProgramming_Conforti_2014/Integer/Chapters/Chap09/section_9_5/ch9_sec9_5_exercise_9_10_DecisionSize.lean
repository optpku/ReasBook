/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_BitSearch

/-! Lengths of the actual point, direction and layer numbers selected by
the recursive search. These include the non-full-dimensional row case. -/
namespace FlatnessBits.Binary
open BranchSearch Polynomial Projection
variable {n m : ℕ}

def payload : Decision n → ℕ
  | .infeasible => 0
  | .point z => EncodingSize.integerVector z
  | .split d _ _ => EncodingSize.integerVector d

def outputSize {k : ℕ} (z : Sum (Fin k → ℤ) (Fin k → ℤ)) : ℕ :=
  z.elim EncodingSize.integerVector EncodingSize.integerVector

def OutputBound (s : FullStep) (p : Polynomial ℕ) : Prop :=
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ),
    (interior (rational_matrix_polyhedron A b)).Nonempty →
    IsCompact (rational_matrix_polyhedron A b) →
    outputSize (s A b) ≤ p.eval (rational_linear_system_encoding_size A b)

theorem full_length (s : Pipeline) (ts : Terms) (ht : ∀ x, fuel ts x = s.bound.eval x)
    (hp : ∀ n, PolytopeCorrect s n) :
    ∃ p, OutputBound (full s ts) p := by
  obtain ⟨p,h⟩ := decoded_cost s ts ht hp
  refine ⟨p,?_⟩
  intro l k A b hi hc
  obtain ⟨c,steps,hr,hz,hs⟩ := h A b hi hc
  apply le_trans _ hs
  cases c <;>
    simp only [full,hr,outputSize,Sum.map,Function.comp_apply,Sum.elim,encodeCertificate,encodeAnswer,
      List.length_cons,RestoreSize.vector_bits] at hz ⊢ <;> omega

noncomputable def decisionPoly (k : ℕ) (p : Polynomial ℕ) := C k * X + p

theorem decision_length {s : FullStep} {p : Polynomial ℕ} (hs : OutputBound s p)
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
    (hc : IsCompact (rational_matrix_polyhedron A b)) :
    payload (plan s A b) ≤ (decisionPoly (n + 1) p).eval (rational_linear_system_encoding_size A b) := by
  simp only [decisionPoly,eval_add,eval_mul,eval_C,eval_X]
  by_cases hne : (rational_matrix_polyhedron A b).Nonempty
  · obtain ⟨l,u,he⟩ := extrema_nonempty A b 0 hc hne
    simp only [plan, he, Option.isNone_some, Bool.false_eq_true, if_false]
    cases hr : scan A b with
    | some i =>
      obtain ⟨_,t,ht⟩ := scan_spec A b hr
      simp only [ht,payload]
      have hi : EncodingSize.rationalVector (A i) ≤ rational_matrix_encoding_size A :=
        Finset.single_le_sum (f := fun k ↦ EncodingSize.rationalVector (A k))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      apply (common_denominator_scaled_vector_encoding_size_le _).trans
      exact (Nat.mul_le_mul_left _ (hi.trans (Nat.le_add_right _ _))).trans (Nat.le_add_right _ _)
    | none =>
      have h := hs A b (scan_complete A b hc hne hr) hc
      dsimp only at h ⊢
      cases hu : s A b with
      | inl z =>
        rw [hu] at h
        exact h.trans (Nat.le_add_left _ _)
      | inr d =>
        rw [hu] at h
        dsimp only
        cases he' : extrema A b d with
        | none => exact Nat.zero_le _
        | some lu => exact h.trans (Nat.le_add_left _ _)
  · have hem := (extrema_none A b 0 hc).mpr (Set.not_nonempty_iff_eq_empty.mp hne)
    simp [plan,hem,payload]

noncomputable def layerPoly (k : ℕ) (p : Polynomial ℕ) :=
  C 4 * (C (4^k) * (X + decisionPoly k p + C 4)) + 1

theorem layer_length {s : FullStep} {p : Polynomial ℕ} (hs : OutputBound s p) (hf : FullSpec s)
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
    (hc : IsCompact (rational_matrix_polyhedron A b))
    {d : Fin (n + 1) → ℤ} {l u : ℚ} (he : plan s A b = .split d l u)
    {j : ℤ} (hj : j ∈ Levels.levels l u) :
    EncodingSize.integer j ≤ (layerPoly (n + 1) p).eval (rational_linear_system_encoding_size A b) := by
  have ht := plan_narrow hf A b hc
  have hd := decision_length hs A b hc
  rw [he,Narrow] at ht
  rw [he,payload] at hd
  apply (ht.2.2.2 j hj).trans
  simp only [bound,layerPoly,eval_add,eval_mul,eval_C,eval_X,eval_one]
  gcongr

end FlatnessBits.Binary
