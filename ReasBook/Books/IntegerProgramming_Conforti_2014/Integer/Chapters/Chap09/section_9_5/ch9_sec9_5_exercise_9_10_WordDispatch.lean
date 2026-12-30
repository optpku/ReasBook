/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_WordRows
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Metered

/-! Branch selection with a receipt for the projection arithmetic, also
when the system is empty or lower dimensional. Only the selected fixed row
is cleared of denominators. That LCM and external control remain unmetered. -/
namespace FlatnessBits.WordDispatch
open BranchSearch Binary Polynomial Metered
variable {m n : ℕ}

def run (f : Call) (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ) :
    Option (Decision n × ℕ) := do
  let (zero,z) ← WordExtrema.run A b 0
  if zero.isNone then return (.infeasible,z)
  let (idx,r) ← WordRows.scan A b
  let (a,t) ← match idx with
    | some i => some (Sum.inr (common_denominator_scaled_vector (A i)),0)
    | none => f A b
  match a with
  | .inl x => return (.point x,t + z + r)
  | .inr d =>
    let (v,u) ← WordExtrema.run A b d
    match v with
    | none => return (.infeasible,t + z + r + u)
    | some (l,h) => return (.split d l h,t + z + r + u)

variable (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)

def extra : Decision n → ℕ
  | .infeasible => WordExtrema.cost A b 0
  | .point _ => WordExtrema.cost A b 0 + WordRows.cost A b
  | .split d _ _ => WordExtrema.cost A b 0 + WordRows.cost A b + WordExtrema.cost A b d

theorem execution (f : Call) (hc : IsCompact (rational_matrix_polyhedron A b)) :
    run f A b = (dispatch f A b).map (fun z ↦ (z.1,z.2 + extra A b z.1)) := by
  by_cases hne : (rational_matrix_polyhedron A b).Nonempty
  · obtain ⟨l,u,he⟩ := Projection.extrema_nonempty A b 0 hc hne
    have hr := WordRows.scan_spec A b hc hne
    cases h : scan A b with
    | some i =>
      obtain ⟨_,_,hv⟩ := scan_spec A b h
      simp [run,dispatch,WordExtrema.execution,he,hr,h,hv,extra]
    | none =>
      cases hf : f A b with
      | none => simp [run,dispatch,WordExtrema.execution,he,hr,h,hf]
      | some z =>
        rcases z with ⟨x|d,t⟩
        · simp [run,dispatch,WordExtrema.execution,he,hr,h,hf,extra,add_assoc]
        · obtain ⟨_,_,hd⟩ := Projection.extrema_nonempty A b d hc hne
          simp [run,dispatch,WordExtrema.execution,he,hr,h,hf,hd,extra,add_assoc]
  · have he := (Projection.extrema_none A b 0 hc).mpr (Set.not_nonempty_iff_eq_empty.mp hne)
    simp [run,dispatch,WordExtrema.execution,he,extra]

def RowBounds (w : ℕ → Polynomial ℕ) : Prop :=
  ∀ d {r : ℕ} (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    WordRows.cost U v ≤ (w d).eval (rational_linear_system_encoding_size U v)

theorem row_bounds : ∃ w, RowBounds w := by
  choose w hw using WordRows.polynomial
  exact ⟨w,hw⟩

noncomputable def budget (p q : Polynomial ℕ) (w : ℕ → Polynomial ℕ) (n : ℕ) :=
  q + ((ProjectionPolynomial.poly (n + 1)).comp (X + C (EncodingSize.integerVector
    (0 : Fin (n + 1) → ℤ))) + w (n + 1) +
    (ProjectionPolynomial.poly (n + 1)).comp (X + decisionPoly (n + 1) p))

theorem dispatch_spec {f : Call} {s : FullStep} {p q : Polynomial ℕ}
    (hs : OutputBound s p) (hq : Calls f s q) (w : ℕ → Polynomial ℕ) (hw : RowBounds w)
    (U : Matrix (Fin m) (Fin (n + 1)) ℚ) (v : Fin m → ℚ)
    (hc : IsCompact (rational_matrix_polyhedron U v)) :
    ∃ t, run f U v = some (plan s U v,t) ∧
      t ≤ (budget p q w n).eval (rational_linear_system_encoding_size U v) := by
  obtain ⟨t,ht,hb⟩ := Metered.dispatch_spec hq U v hc
  refine ⟨t + extra U v (plan s U v),by rw [execution _ _ _ hc,ht]; rfl,?_⟩
  rw [budget,eval_add]
  refine Nat.add_le_add hb ?_
  have hd := decision_length hs U v hc
  have hz := WordExtrema.bound U v 0
  have hr := hw _ U v
  simp only [eval_add,eval_comp,eval_X,eval_C]
  cases he : plan s U v with
  | infeasible => exact (hz.trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  | point x => exact (Nat.add_le_add hz hr).trans (Nat.le_add_right _ _)
  | split d l u =>
    rw [he,payload] at hd
    exact Nat.add_le_add (Nat.add_le_add hz hr)
      ((WordExtrema.bound U v d).trans (evalMono _ (Nat.add_le_add_left hd _)))

end FlatnessBits.WordDispatch
