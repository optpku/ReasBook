/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_ProjectionSize
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Extrema
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_EqualityRow

/-! Test whether an input row is constant by projecting its rational graph.
The denominator clearing appears only in the correctness statement. -/
open scoped Matrix
namespace FlatnessBits.RowGraph

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (i : Fin m)

def mat : Matrix (Fin (m + 2)) (Fin (n + 1)) ℚ :=
  Matrix.of <| Fin.cons (Fin.cons 1 (fun j ↦ -A i j))
    (Fin.cons (Fin.cons (-1) (A i)) (fun k ↦ Fin.cons 0 (A k)))

def graph : Projection.System (n + 1) := ⟨m + 2, mat A i, Graph.rhs b⟩

def extrema : Option (ℚ × ℚ) :=
  let s := Projection.first (graph A b i)
  Endpoints.bounds s.A s.b

theorem size : (graph A b i).m = m + 2 := rfl

theorem fits : Projection.Fits (graph A b i) (rational_linear_system_encoding_size A b + 3) := by
  let k := rational_linear_system_encoding_size A b + 3
  have h0 : EncodingSize.rational 0 ≤ k :=
    (show EncodingSize.rational 0 ≤ 3 by decide).trans (Nat.le_add_left _ _)
  have h1 : EncodingSize.rational 1 ≤ k :=
    (show EncodingSize.rational 1 ≤ 3 by decide).trans (Nat.le_add_left _ _)
  have he {r : ℕ} (v : Fin r → ℚ) (j : Fin r) :
      EncodingSize.rational (v j) ≤ EncodingSize.rationalVector v :=
    Finset.single_le_sum (f := fun t ↦ EncodingSize.rational (v t))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have hm (r : Fin m) (j : Fin n) : EncodingSize.rational (A r j) ≤ k := by
    have hrow : EncodingSize.rationalVector (A r) ≤ rational_matrix_encoding_size A :=
      Finset.single_le_sum (f := fun t ↦ EncodingSize.rationalVector (A t))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
    unfold k rational_linear_system_encoding_size
    exact (he (A r) j).trans (hrow.trans (by omega))
  change (∀ r j, EncodingSize.rational (mat A i r j) ≤ k) ∧
         (∀ r, EncodingSize.rational (Graph.rhs b r) ≤ k)
  have hneg (q : ℚ) : EncodingSize.rational (-q) = EncodingSize.rational q := by simp
  constructor
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ (n := m)]
    refine ⟨?_, ?_, ?_⟩
    · rw [Fin.forall_fin_succ]
      exact ⟨h1, fun j ↦ (hneg (A i j)).le.trans (hm i j)⟩
    · rw [Fin.forall_fin_succ]
      exact ⟨(hneg 1).le.trans h1, hm i⟩
    · intro r
      rw [Fin.forall_fin_succ]
      exact ⟨h0, hm r⟩
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ]
    refine ⟨h0, h0, ?_⟩
    intro r
    change EncodingSize.rational (b r) ≤ k
    unfold k rational_linear_system_encoding_size
    exact (he b r).trans (by omega)

noncomputable def objective (x : Fin n → ℝ) := (fun j ↦ (A i j : ℝ)) ⬝ᵥ x

theorem mem_cons (t : ℝ) (x : Fin n → ℝ) :
    Fin.cons t x ∈ (graph A b i).set ↔
      t = objective A i x ∧ x ∈ rational_matrix_polyhedron A b := by
  change Fin.cons t x ∈ rational_matrix_polyhedron (mat A i) (Graph.rhs b) ↔ _
  rw [mem_rational_matrix_polyhedron, Pi.le_def, Fin.forall_fin_succ, Fin.forall_fin_succ,
    mem_rational_matrix_polyhedron, Pi.le_def]
  simp only [Matrix.mulVec, dotProduct, objective, Fin.sum_univ_succ (n := n),
    mat, Graph.rhs, Matrix.map_apply, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ,
    Rat.coe_castHom, Rat.cast_neg, Rat.cast_zero, Rat.cast_one, one_mul, neg_mul,
    Finset.sum_neg_distrib, zero_mul, zero_add]
  constructor
  · rintro ⟨hu,hl,hx⟩
    exact ⟨by linarith, hx⟩
  · rintro ⟨rfl,hx⟩
    exact ⟨by linarith, by linarith, hx⟩

theorem image : Projection.values (Projection.first (graph A b i)) =
    objective A i '' rational_matrix_polyhedron A b := by
  rw [Projection.first_values]
  ext t
  constructor
  · rintro ⟨y,hy,rfl⟩
    have hm := (mem_cons A b i (y 0) (Fin.tail y)).mp (by rwa [Fin.cons_self_tail])
    exact ⟨Fin.tail y, hm.2, hm.1.symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_, (mem_cons A b i _ x).mpr ⟨rfl,hx⟩, Fin.cons_zero _ _⟩

private theorem fixed_value (s : Projection.System 1) (P : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) (hv : Projection.values s = f '' P)
    (hf : Continuous f) (hc : IsCompact P) (hne : P.Nonempty) :
    (∃ l, Endpoints.bounds s.A s.b = some (l,l)) ↔ ∀ x ∈ P, ∀ y ∈ P, f x = f y := by
  have hi : IsCompact (Projection.values s) := hv.symm ▸ hc.image hf
  have hs := Endpoints.bounds_spec s.A s.b (Endpoints.compact_of_image s.set hi)
  change (match Endpoints.bounds s.A s.b with
    | none => s.set = ∅
    | some (l,u) => IsLeast (Projection.values s) (l : ℝ) ∧
        IsGreatest (Projection.values s) (u : ℝ)) at hs
  cases h : Endpoints.bounds s.A s.b with
  | none =>
    rw [h] at hs
    have he : Projection.values s = ∅ := by
      unfold Projection.values
      rw [show s.set = ∅ from hs, Set.image_empty]
    rw [hv] at he
    exact ((hne.image f).ne_empty he).elim
  | some p =>
    obtain ⟨l,u⟩ := p
    rw [h, hv] at hs
    constructor
    · rintro ⟨z,hz⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hz
      obtain ⟨hl,hu⟩ := hz
      subst z
      subst u
      intro x hx y hy
      have eq (t) (ht : t ∈ P) : f t = (l : ℝ) :=
        le_antisymm (hs.2.2 (Set.mem_image_of_mem _ ht)) (hs.1.2 (Set.mem_image_of_mem _ ht))
      exact (eq x hx).trans (eq y hy).symm
    · intro hf'
      obtain ⟨x,hx,hx'⟩ := hs.1.1
      obtain ⟨y,hy,hy'⟩ := hs.2.1
      have he : (l : ℝ) = (u : ℝ) := hx'.symm.trans ((hf' x hx y hy).trans hy')
      have e : l = u := by exact_mod_cast he
      exact ⟨l, by rw [e]⟩

theorem zero_iff (v : Fin n → ℚ) : v = 0 ↔ common_denominator_scaled_vector v = 0 := by
  have hd : (rational_vector_common_denominator v : ℚ) ≠ 0 := by
    exact_mod_cast rational_vector_common_denominator_ne_zero v
  have hs := common_denominator_scaled_vector_eq_smul v
  constructor
  · intro h
    ext j
    have ht := congrFun hs j
    simp [h] at ht
    simpa [h] using ht
  · intro h
    apply Or.resolve_left _ hd
    apply smul_eq_zero.mp
    rw [← hs, h]
    ext j
    simp

theorem fixed_iff (hc : IsCompact (rational_matrix_polyhedron A b))
    (hne : (rational_matrix_polyhedron A b).Nonempty) :
    (∃ l, extrema A b i = some (l,l)) ↔
      ∃ l, Projection.extrema A b (common_denominator_scaled_vector (A i)) = some (l,l) := by
  let d := common_denominator_scaled_vector (A i)
  have hd : (rational_vector_common_denominator (A i) : ℝ) ≠ 0 := by
    exact_mod_cast rational_vector_common_denominator_ne_zero (A i)
  have hscale (x : Fin n → ℝ) : integral_direction_linear_form d x =
      (rational_vector_common_denominator (A i) : ℝ) * objective A i x := by
    change (fun j ↦ (common_denominator_scaled_vector (A i) j : ℝ)) ⬝ᵥ x = _
    rw [common_denominator_scaled_vector_eq_smul_real, smul_dotProduct, smul_eq_mul]
    rfl
  have hf : Continuous (objective A i) := by
    unfold objective dotProduct
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)
  unfold extrema Projection.extrema
  dsimp only
  rw [fixed_value _ _ _ (image A b i) hf hc hne,
    fixed_value _ _ _ (Projection.project_spec A b d) (Graph.continuous_objective d) hc hne]
  simp only [hscale, mul_right_inj' hd]

end FlatnessBits.RowGraph
