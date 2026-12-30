/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.Cost
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_5_2.ch3_sec3_5_2_theorem_3_13
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_6.ch3_sec3_6_proposition_3_15
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_definition_7_24
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_remark_7_25

open scoped BigOperators Pointwise

section Theorem726

variable {n : ℕ}

/-- Legacy interface used by other sections. The query programs and proofs
below use CertifiedQueryPlan and never take a runtime field from this type. -/
structure PolynomialTimeQuerySolver
    (Query : Type*) (Answer : Query → Type*) (encodingSize : Query → ℕ) where
  solve : (query : Query) → Answer query
  runtime : Query → ℕ
  time_bound : Polynomial ℕ
  runtime_le (query : Query) :
    runtime query ≤ time_bound.eval (encodingSize query)

namespace PolynomialTimeQuerySolver

variable {Query : Type*} {Answer : Query → Type*} {encodingSize : Query → ℕ}

/-- A polynomial-time query solver is used via its answer map. -/
instance :
    CoeFun (PolynomialTimeQuerySolver Query Answer encodingSize)
      (fun _ ↦ (query : Query) → Answer query) where
  coe solver := solver.solve

/-- Evaluating a polynomial-time query solver via coercion agrees with its underlying answer map.
-/
@[simp] theorem coe_apply
    (solver : PolynomialTimeQuerySolver Query Answer encodingSize)
    (query : Query) :
    solver query = solver.solve query :=
  rfl

/-- The runtime recorded by a polynomial-time query solver is bounded by its polynomial time bound
evaluated on the query encoding size. -/
theorem runtime_le_eval
    (solver : PolynomialTimeQuerySolver Query Answer encodingSize)
    (query : Query) :
    solver.runtime query ≤ solver.time_bound.eval (encodingSize query) :=
  solver.runtime_le query

end PolynomialTimeQuerySolver

/-- A rational separating inequality for the query point `y` against the polyhedron `P`. -/
structure LinearSeparationCertificate (P : Set (Fin n → ℝ)) (y : Fin n → ℚ) where
  normal : Fin n → ℚ
  offset : ℚ
  valid (x : Fin n → ℝ) :
    x ∈ P → (∑ i, (normal i : ℝ) * x i) ≤ (offset : ℝ)
  separates :
    (offset : ℝ) < ∑ i, (normal i : ℝ) * (y i : ℝ)

/-- The answer returned by a separation solver for `P` on the rational query point `y`. -/
inductive LinearSeparationAnswer (P : Set (Fin n → ℝ)) (y : Fin n → ℚ) where
  | inside (hmem : (fun i ↦ (y i : ℝ)) ∈ P)
  | separated (certificate : LinearSeparationCertificate P y)

/-- The answer returned by a linear-optimization solver for the rational objective `c` over `P`.
-/
inductive LinearOptimizationAnswer (P : Set (Fin n → ℝ)) (c : Fin n → ℚ) where
  | infeasible (hP : P = ∅)
  | unbounded
      (hunbounded :
        ∀ M : ℚ, ∃ x : Fin n → ℝ, x ∈ P ∧ (M : ℝ) ≤ ∑ i, (c i : ℝ) * x i)
  | optimum (x : Fin n → ℚ) (value : ℚ)
      (hx : (fun i ↦ (x i : ℝ)) ∈ P)
      (hvalue : (value : ℝ) = ∑ i, (c i : ℝ) * (x i : ℝ))
      (hoptimal :
        ∀ y : Fin n → ℝ, y ∈ P → ∑ i, (c i : ℝ) * y i ≤ (value : ℝ))

variable {P : Set (Fin n → ℝ)} {L : ℕ}

/-- Compatibility lemma for the separate legacy interface in §7.6 only. -/
lemma zeroRuntimeLeZeroPolynomialEval
    {Query : Type*}
    (encodingSize : Query → ℕ) :
    ∀ query : Query, 0 ≤ (0 : Polynomial ℕ).eval (encodingSize query) := by
  intro query
  simp

/-- Helper for Theorem 7.26: every listed ray belongs to the finitely generated cone it spans. -/
lemma listedRay_mem_finitelyGeneratedCone
    {t : ℕ}
    (rays : Fin t → Fin n → ℝ)
    (i : Fin t) :
    rays i ∈ finitely_generated_cone rays := by
  -- Put unit weight on the chosen listed ray and zero weight on every other generator.
  refine mem_finitely_generated_cone_iff.mpr ?_
  refine ⟨fun j ↦ if j = i then 1 else 0, ?_, ?_⟩
  · intro j
    by_cases hji : j = i
    · simp [hji]
    · simp [hji]
  · ext j
    rw [Finset.sum_eq_single i]
    · simp
    · intro b hb hbi
      simp [hbi]
    · intro hi_not_mem
      exact False.elim (hi_not_mem (by simp))

/-- Helper for Theorem 7.26: the zero vector belongs to every finitely generated cone. -/
lemma zero_mem_finitelyGeneratedCone
    {t : ℕ}
    (rays : Fin t → Fin n → ℝ) :
    (0 : Fin n → ℝ) ∈ finitely_generated_cone rays := by
  -- Zero is the conic combination with all coefficients equal to `0`.
  refine mem_finitely_generated_cone_iff.mpr ?_
  refine ⟨fun _ ↦ 0, ?_, ?_⟩
  · intro i
    simp
  · simp

/-- Helper for Theorem 7.26: every listed vertex of a `convexHull + cone` representation is a
feasible point of the represented polyhedron. -/
lemma listedVertex_mem_polyhedron
    {k t : ℕ}
    (vertices : Fin k → Fin n → ℚ)
    (rays : Fin t → Fin n → ℚ)
    (hrepr :
      P =
        convexHull ℝ (Set.range fun i ↦ fun j ↦ (vertices i j : ℝ)) +
          finitely_generated_cone (fun i ↦ fun j ↦ (rays i j : ℝ)))
    (i : Fin k) :
    (fun j ↦ (vertices i j : ℝ)) ∈ P := by
  -- A listed vertex lies in the convex-hull part, and the cone contributes `0`.
  rw [hrepr]
  refine Set.mem_add.mpr ⟨fun j ↦ (vertices i j : ℝ), ?_, 0, ?_, by simp⟩
  · exact
      (show
        Set.range (fun i ↦ fun j ↦ (vertices i j : ℝ)) ⊆
          convexHull ℝ (Set.range fun i ↦ fun j ↦ (vertices i j : ℝ)) from
        subset_convexHull ℝ (s := Set.range fun i ↦ fun j ↦ (vertices i j : ℝ)))
        (Set.mem_range_self i)
  · exact zero_mem_finitelyGeneratedCone (fun j ↦ fun l ↦ (rays j l : ℝ))

/-- Helper for Theorem 7.26: if all listed rays are nonpositive for the objective, then every
feasible point is bounded above by a maximizing listed vertex. -/
lemma objectiveLeMaxVertexOfNonpositiveRays
    {k t : ℕ}
    (vertices : Fin k → Fin n → ℚ)
    (rays : Fin t → Fin n → ℚ)
    (hrepr :
      P =
        convexHull ℝ (Set.range fun i ↦ fun j ↦ (vertices i j : ℝ)) +
          finitely_generated_cone (fun i ↦ fun j ↦ (rays i j : ℝ)))
    (c : Fin n → ℚ)
    (iMax : Fin k)
    (hmax :
      ∀ i : Fin k,
        (fun j ↦ (c j : ℝ)) ⬝ᵥ (fun j ↦ (vertices i j : ℝ)) ≤
          (fun j ↦ (c j : ℝ)) ⬝ᵥ (fun j ↦ (vertices iMax j : ℝ)))
    (hrays_nonpos :
      ∀ i : Fin t,
        (fun j ↦ (c j : ℝ)) ⬝ᵥ (fun j ↦ (rays i j : ℝ)) ≤ 0)
    {x : Fin n → ℝ}
    (hx : x ∈ P) :
    (fun j ↦ (c j : ℝ)) ⬝ᵥ x ≤
      (fun j ↦ (c j : ℝ)) ⬝ᵥ (fun j ↦ (vertices iMax j : ℝ)) := by
  -- Decompose `x` into its convex-hull and cone parts, then bound each contribution separately.
  have hxrepr :
      x ∈
        convexHull ℝ (Set.range fun i ↦ fun j ↦ (vertices i j : ℝ)) +
          finitely_generated_cone (fun i ↦ fun j ↦ (rays i j : ℝ)) := by
    simpa [hrepr] using hx
  rcases Set.mem_add.mp hxrepr with ⟨y, hy, z, hz, rfl⟩
  rcases mem_convexHull_range_iff_exists_barycentric_weights.mp hy with
    ⟨lam, hlam_nonneg, hlam_sum, hyrepr⟩
  rcases mem_finitely_generated_cone_iff.mp hz with ⟨μ, hμ_nonneg, hzrepr⟩
  have hyBound :
      (fun j ↦ (c j : ℝ)) ⬝ᵥ y ≤
        (fun j ↦ (c j : ℝ)) ⬝ᵥ (fun j ↦ (vertices iMax j : ℝ)) := by
    calc
      (fun j ↦ (c j : ℝ)) ⬝ᵥ y
          = ∑ i, lam i * ((fun j ↦ (c j : ℝ)) ⬝ᵥ (fun j ↦ (vertices i j : ℝ))) := by
              rw [hyrepr]
              simp [dotProduct_sum, dotProduct_smul]
      _ ≤ ∑ i, lam i * ((fun j ↦ (c j : ℝ)) ⬝ᵥ (fun j ↦ (vertices iMax j : ℝ))) := by
            refine Finset.sum_le_sum ?_
            intro i hi
            exact mul_le_mul_of_nonneg_left (hmax i) (hlam_nonneg i)
      _ = (∑ i, lam i) *
            ((fun j ↦ (c j : ℝ)) ⬝ᵥ (fun j ↦ (vertices iMax j : ℝ))) := by
            rw [Finset.sum_mul]
      _ = (fun j ↦ (c j : ℝ)) ⬝ᵥ (fun j ↦ (vertices iMax j : ℝ)) := by
            simp [hlam_sum]
  have hzBound :
      (fun j ↦ (c j : ℝ)) ⬝ᵥ z ≤ 0 := by
    calc
      (fun j ↦ (c j : ℝ)) ⬝ᵥ z
          = ∑ i, μ i * ((fun j ↦ (c j : ℝ)) ⬝ᵥ (fun j ↦ (rays i j : ℝ))) := by
              rw [hzrepr]
              simp [dotProduct_sum, dotProduct_smul]
      _ ≤ ∑ i, μ i * 0 := by
            refine Finset.sum_le_sum ?_
            intro i hi
            exact mul_le_mul_of_nonneg_left (hrays_nonpos i) (hμ_nonneg i)
      _ = 0 := by simp
  have hxy :
      (fun j ↦ (c j : ℝ)) ⬝ᵥ (y + z) =
        (fun j ↦ (c j : ℝ)) ⬝ᵥ y + (fun j ↦ (c j : ℝ)) ⬝ᵥ z := by
    simp [dotProduct_add]
  calc
    (fun j ↦ (c j : ℝ)) ⬝ᵥ (y + z)
        = (fun j ↦ (c j : ℝ)) ⬝ᵥ y + (fun j ↦ (c j : ℝ)) ⬝ᵥ z := hxy
    _ ≤ (fun j ↦ (c j : ℝ)) ⬝ᵥ (fun j ↦ (vertices iMax j : ℝ)) + 0 := by
          exact add_le_add hyBound hzBound
    _ = (fun j ↦ (c j : ℝ)) ⬝ᵥ (fun j ↦ (vertices iMax j : ℝ)) := by ring

/-- Helper for Theorem 7.26: any nonempty `convexHull + cone` representation must list at least
one vertex. -/
lemma nonemptyVertexIndexOfRepresentation
    {k t : ℕ}
    (vertices : Fin k → Fin n → ℚ)
    (rays : Fin t → Fin n → ℚ)
    (hrepr :
      P =
        convexHull ℝ (Set.range fun i ↦ fun j ↦ (vertices i j : ℝ)) +
          finitely_generated_cone (fun i ↦ fun j ↦ (rays i j : ℝ)))
    {x : Fin n → ℝ}
    (hx : x ∈ P) :
    Nonempty (Fin k) := by
  -- A feasible point yields barycentric weights summing to `1`, so the vertex index type cannot
  -- be empty.
  by_cases hk : k = 0
  · have hxrepr :
      x ∈
        convexHull ℝ (Set.range fun i ↦ fun j ↦ (vertices i j : ℝ)) +
          finitely_generated_cone (fun i ↦ fun j ↦ (rays i j : ℝ)) := by
      simpa [hrepr] using hx
    rcases Set.mem_add.mp hxrepr with ⟨y, hy, _z, _hz, rfl⟩
    rcases mem_convexHull_range_iff_exists_barycentric_weights.mp hy with
      ⟨lam, _hlam_nonneg, hlam_sum, _hyrepr⟩
    subst hk
    simp at hlam_sum
  · exact ⟨⟨0, Nat.pos_iff_ne_zero.mpr hk⟩⟩

/-- Helper for Theorem 7.26: adding a nonnegative multiple of a listed ray preserves feasibility
for a `convexHull + cone` representation. -/
lemma feasibleAddSmulListedRay
    {k t : ℕ}
    (vertices : Fin k → Fin n → ℚ)
    (rays : Fin t → Fin n → ℚ)
    (hrepr :
      P =
        convexHull ℝ (Set.range fun i ↦ fun j ↦ (vertices i j : ℝ)) +
          finitely_generated_cone (fun i ↦ fun j ↦ (rays i j : ℝ)))
    {x : Fin n → ℝ}
    (hx : x ∈ P)
    (i : Fin t)
    {a : ℝ}
    (ha : 0 ≤ a) :
    x + a • (fun j ↦ (rays i j : ℝ)) ∈ P := by
  -- Keep the convex-hull part fixed and absorb the extra ray inside the finitely generated cone.
  have hxrepr :
      x ∈
        convexHull ℝ (Set.range fun j ↦ fun l ↦ (vertices j l : ℝ)) +
          finitely_generated_cone (fun j ↦ fun l ↦ (rays j l : ℝ)) := by
    simpa [hrepr] using hx
  rcases Set.mem_add.mp hxrepr with ⟨y, hy, z, hz, hsum⟩
  rw [hrepr]
  refine Set.mem_add.mpr ?_
  refine ⟨y, hy, z + a • (fun j ↦ (rays i j : ℝ)), ?_, ?_⟩
  · exact
      finitely_generated_cone_add_smul_mem
        (fun j ↦ fun l ↦ (rays j l : ℝ))
        hz
        (listedRay_mem_finitelyGeneratedCone (fun j ↦ fun l ↦ (rays j l : ℝ)) i)
        ha
  · calc
      y + (z + a • (fun j ↦ (rays i j : ℝ))) = (y + z) + a • (fun j ↦ (rays i j : ℝ)) := by
        simp [add_assoc]
      _ = x + a • (fun j ↦ (rays i j : ℝ)) := by rw [hsum]

/-- Helper for Theorem 7.26: a listed ray with strictly positive objective value certifies that
the represented optimization problem is unbounded. -/
lemma unboundedOfPositiveRay
    {k t : ℕ}
    (vertices : Fin k → Fin n → ℚ)
    (rays : Fin t → Fin n → ℚ)
    (hrepr :
      P =
        convexHull ℝ (Set.range fun j ↦ fun l ↦ (vertices j l : ℝ)) +
          finitely_generated_cone (fun j ↦ fun l ↦ (rays j l : ℝ)))
    (c : Fin n → ℚ)
    {x0 : Fin n → ℝ}
    (hx0 : x0 ∈ P)
    (i : Fin t)
    (hpositive :
      0 < (fun j ↦ (c j : ℝ)) ⬝ᵥ (fun j ↦ (rays i j : ℝ))) :
    (∀ M : ℚ, ∃ x : Fin n → ℝ, x ∈ P ∧ (M : ℝ) ≤ ∑ i, (c i : ℝ) * x i) := by
  -- A strictly improving feasible ray lets the objective exceed any prescribed bound.

  intro M
  let obj : (Fin n → ℝ) → ℝ := fun x ↦ (fun j ↦ (c j : ℝ)) ⬝ᵥ x
  let rayObj : ℝ := obj (fun j ↦ (rays i j : ℝ))
  let a : ℝ := max 0 (((M : ℝ) - obj x0) / rayObj)
  refine ⟨x0 + a • (fun j ↦ (rays i j : ℝ)), ?_, ?_⟩
  · -- Feasibility is preserved because the listed ray stays in the recession cone part.
    exact feasibleAddSmulListedRay vertices rays hrepr hx0 i (le_max_left 0 _)
  · have hrayObj : 0 < rayObj := by
      simpa [rayObj, obj] using hpositive
    have hscale :
        (M : ℝ) - obj x0 ≤ a * rayObj := by
      exact (div_le_iff₀ hrayObj).mp (le_max_right 0 _)
    have hobj :
        obj (x0 + a • (fun j ↦ (rays i j : ℝ))) =
          obj x0 + a * rayObj := by
      simp [obj, rayObj, dotProduct_add, dotProduct_smul, mul_comm]
    have hbound :
        (M : ℝ) ≤ obj x0 + a * rayObj := by
      linarith
    calc
      (M : ℝ) ≤ obj x0 + a * rayObj := hbound
      _ = obj (x0 + a • (fun j ↦ (rays i j : ℝ))) := by rw [hobj]
      _ = ∑ j, (c j : ℝ) * (x0 + a • (fun j ↦ (rays i j : ℝ))) j := by
            simp [obj, dotProduct]

/- Fixed-P query programs. Leaves contain only rational data and tags.
The size of the compiled tree need not be polynomial in the description of P. -/
namespace FixedQuery
abbrev V (n : ℕ) := Fin n → ℚ
inductive Action (n : ℕ)
  | inside
  | cut (a : V n) (b : ℚ)
  | infeasible
  | unbounded
  | vertex (x : V n)

inductive Plan (n : ℕ)
  | emit (out : Action n)
  | test (a : V n) (b : ℚ) (yes no : Plan n)
open Plan

def Plan.eval (q : V n) : Plan n → Action n
  | emit out => out
  | test a b yes no => if b < q ⬝ᵥ a then yes.eval q else no.eval q

def realVec (q : V n) : Fin n → ℝ := fun j => q j
lemma cast_dot (q a : V n) : ((q ⬝ᵥ a : ℚ) : ℝ) = realVec q ⬝ᵥ realVec a := by
  simp [dotProduct,realVec]

def Separates (P : Set (Fin n → ℝ)) (q : V n) : Action n → Prop
  | .inside => realVec q ∈ P
  | .cut a b => (∀ x ∈ P, realVec a ⬝ᵥ x ≤ (b : ℝ)) ∧ (b : ℝ) < realVec a ⬝ᵥ realVec q
  | _ => False

def Optimizes (P : Set (Fin n → ℝ)) (q : V n) : Action n → Prop
  | .infeasible => P = ∅
  | .unbounded => ∀ M : ℚ, ∃ x ∈ P, (M : ℝ) ≤ realVec q ⬝ᵥ x
  | .vertex x => realVec x ∈ P ∧ ∀ z ∈ P, realVec q ⬝ᵥ z ≤ realVec q ⬝ᵥ realVec x
  | _ => False

def rows {m : ℕ} (a : Fin m → V n) (b : Fin m → ℚ) : List (Fin m) → Plan n
  | [] => emit .inside
  | i :: is => test (a i) (b i) (emit (.cut (a i) (b i))) (rows a b is)

lemma rows_correct {m : ℕ} (a : Fin m → V n) (b : Fin m → ℚ)
    (valid : ∀ i, ∀ x ∈ P, realVec (a i) ⬝ᵥ x ≤ (b i : ℝ)) (q : V n)
    (is : List (Fin m))
    (complete : (∀ i ∈ is, realVec (a i) ⬝ᵥ realVec q ≤ (b i : ℝ)) → realVec q ∈ P) :
    Separates P q ((rows a b is).eval q) := by
  induction is with
  | nil => exact complete (by simp)
  | cons i is ih =>
    simp only [rows, Plan.eval]
    split
    · rename_i h
      refine ⟨valid i, ?_⟩
      rw [dotProduct_comm, ← cast_dot]
      exact_mod_cast h
    · rename_i h
      apply ih
      intro hs
      apply complete
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · rw [dotProduct_comm, ← cast_dot]
        exact_mod_cast le_of_not_gt h
      · exact hs j hj

def separate (p : WellDescribedPolyhedron P L) : Plan n :=
  rows p.matrix p.rhs (List.finRange p.rows)

theorem separate_correct (p : WellDescribedPolyhedron P L) (q : V n) :
    Separates P q ((separate p).eval q) := by
  apply rows_correct
  · intro i x hx
    exact ((WellDescribedPolyhedron.mem_iff p x).mp hx) i
  · intro h
    apply (WellDescribedPolyhedron.mem_iff p _).mpr
    exact fun i => h i (by simp)

def tournament {k : ℕ} (v : Fin k → V n) : List (Fin k) → Fin k → Plan n
  | [], i => emit (.vertex (v i))
  | j :: js, i => test (v j - v i) 0 (tournament v js j) (tournament v js i)

lemma tournament_correct {k : ℕ} (v : Fin k → V n) (q : V n)
    (js : List (Fin k)) (i : Fin k) :
    ∃ m, (tournament v js i).eval q = .vertex (v m) ∧
      ∀ j ∈ i :: js, q ⬝ᵥ v j ≤ q ⬝ᵥ v m := by
  induction js generalizing i with
  | nil => exact ⟨i,rfl,by simp⟩
  | cons j js ih =>
    simp only [tournament, Plan.eval, dotProduct_sub, sub_pos]
    split
    · rename_i h
      obtain ⟨m,hm,hbest⟩ := ih j
      refine ⟨m,hm,fun l hl => ?_⟩
      rcases List.mem_cons.mp hl with rfl | hl
      · exact h.le.trans (hbest j (by simp))
      · exact hbest l hl
    · rename_i h
      obtain ⟨m,hm,hbest⟩ := ih i
      refine ⟨m,hm,fun l hl => ?_⟩
      rcases List.mem_cons.mp hl with rfl | hl
      · exact hbest _ (by simp)
      rcases List.mem_cons.mp hl with rfl | hl
      · exact (le_of_not_gt h).trans (hbest i (by simp))
      · exact hbest l (by simp [hl])

def scanRays {t : ℕ} (r : Fin t → V n) (tail : Plan n) : List (Fin t) → Plan n
  | [] => tail
  | i :: is => test (r i) 0 (emit .unbounded) (scanRays r tail is)

lemma scan_correct {t : ℕ} (r : Fin t → V n) (tail : Plan n) (q : V n) (is : List (Fin t)) :
    ((scanRays r tail is).eval q = .unbounded ∧ ∃ i, 0 < q ⬝ᵥ r i) ∨
    ((scanRays r tail is).eval q = tail.eval q ∧ ∀ i ∈ is, q ⬝ᵥ r i ≤ 0) := by
  induction is with
  | nil => exact Or.inr ⟨rfl,by simp⟩
  | cons i is ih =>
    simp only [scanRays,Plan.eval]
    split
    · rename_i h
      exact Or.inl ⟨rfl,i,h⟩
    · rename_i h
      refine ih.imp_right fun ⟨e,hs⟩ => ⟨e,?_⟩
      simpa using And.intro (le_of_not_gt h) hs

def optimize {k t : ℕ} (v : Fin k → V n) (r : Fin t → V n) : Plan n :=
  if hk : 0 < k then scanRays r (tournament v (List.finRange k) ⟨0,hk⟩) (List.finRange t)
  else emit .infeasible

theorem optimize_correct {k t : ℕ} (v : Fin k → V n) (r : Fin t → V n)
    (reprP : P = convexHull ℝ (Set.range fun i => realVec (v i)) +
      finitely_generated_cone (fun i => realVec (r i))) (q : V n) :
    Optimizes P q ((optimize v r).eval q) := by
  unfold optimize
  split
  · rename_i hk
    let i : Fin k := ⟨0,hk⟩
    rcases scan_correct r (tournament v (List.finRange k) i) q (List.finRange t) with
      ⟨e,j,pos⟩ | ⟨e,hn⟩
    · rw [e]
      apply unboundedOfPositiveRay v r reprP q (listedVertex_mem_polyhedron v r reprP i) j
      change 0 < realVec q ⬝ᵥ realVec (r j)
      rw [← cast_dot]
      exact_mod_cast pos
    · obtain ⟨m,em,hmax⟩ := tournament_correct v q (List.finRange k) i
      rw [e,em]
      refine ⟨listedVertex_mem_polyhedron v r reprP m, ?_⟩
      apply objectiveLeMaxVertexOfNonpositiveRays v r reprP q m
      · intro j
        change realVec q ⬝ᵥ realVec (v j) ≤ realVec q ⬝ᵥ realVec (v m)
        rw [← cast_dot, ← cast_dot]
        exact_mod_cast hmax j (by simp)
      · intro j
        change realVec q ⬝ᵥ realVec (r j) ≤ 0
        rw [← cast_dot]
        exact_mod_cast hn j (by simp)
  · rename_i hk
    change P = ∅
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨j⟩ := nonemptyVertexIndexOfRepresentation v r reprP hx
    exact hk (Nat.zero_lt_of_lt j.isLt)

open EncodingSize Polynomial

def Action.write (q : V n) (a : Action n) : (Action n × ℚ) × ℕ :=
  match a with
  | .cut x b => ((a,0), 1 + rationalVector x + rational b)
  | .vertex x =>
      let d := QueryBits.dot q x
      ((a,d.1), 1 + rationalVector x + d.2 + rational d.1)
  | _ => ((a,0),1)

/-- Only evaluate the branch selected by the exact rational comparison. -/
def Plan.run (q : V n) : Plan n → (Action n × ℚ) × ℕ
  | emit a => a.write q
  | test a b yes no =>
    let d := QueryBits.dot q a
    let c := QueryBits.lt b d.1
    let rest := if c.1 then yes.run q else no.run q
    (rest.1, d.2 + c.2 + 1 + rest.2)

theorem Plan.run_eq (p : Plan n) (q : V n) :
    (p.run q).1 = ((p.eval q).write q).1 := by
  induction p with
  | emit => rfl
  | test a b yes no ih jh =>
    simp only [Plan.run, Plan.eval, QueryBits.lt_iff, QueryBits.dot_eq, dotProduct]
    split <;> assumption

def answerValue (q : V n) : Action n → ℚ
  | .vertex x => q ⬝ᵥ x
  | _ => 0

theorem Plan.run_correct (p : Plan n) (q : V n) :
    (p.run q).1 = (p.eval q, answerValue q (p.eval q)) := by
  rw [Plan.run_eq]
  cases p.eval q <;> simp [Action.write, answerValue, QueryBits.dot_eq, dotProduct]

noncomputable def dotBound (a : V n) : Polynomial ℕ :=
  100 * (X + C (rationalVector a) + 3)^4

noncomputable def lengthBound (a : V n) : Polynomial ℕ :=
  2 * (X + C (rationalVector a)) + 3

lemma dot_le (q a : V n) :
    (QueryBits.dot q a).2 ≤ (dotBound a).eval (rationalVector q) := by
  simpa only [dotBound, QueryBits.bound, eval_mul, eval_pow, eval_add, eval_X, eval_C, eval_ofNat] using QueryBits.dot_cost_le q a

lemma len_le (q a : V n) :
    rational (QueryBits.dot q a).1 ≤ (lengthBound a).eval (rationalVector q) := by
  simpa only [lengthBound, eval_mul, eval_add, eval_X, eval_C, eval_ofNat] using QueryBits.dot_size_le q a

noncomputable def cmpBound (a : V n) (b : ℚ) : Polynomial ℕ :=
  100 * (C (rational b) + lengthBound a + 3)^4

lemma cmp_le (q a : V n) (b : ℚ) :
    (QueryBits.lt b (QueryBits.dot q a).1).2 ≤ (cmpBound a b).eval (rationalVector q) := by
  refine (QueryBits.lt_cost_le _ _).trans ?_
  have h := QueryBits.bound_mono (Nat.add_le_add_left (len_le q a) (rational b))
  simpa only [cmpBound,QueryBits.bound, eval_mul, eval_pow, eval_add, eval_C, eval_ofNat] using h

noncomputable def Action.budget : Action n → Polynomial ℕ
  | .cut a b => C (1 + rationalVector a + rational b)
  | .vertex a => C (1 + rationalVector a) + dotBound a + lengthBound a
  | _ => 1

theorem Action.write_le (a : Action n) (q : V n) :
    (a.write q).2 ≤ a.budget.eval (rationalVector q) := by
  cases a with
  | vertex x =>
    simp only [Action.write, Action.budget, eval_add, eval_C]
    exact Nat.add_le_add (Nat.add_le_add_left (dot_le q x) _) (len_le q x)
  | _ => simp only [Action.write,Action.budget,eval_C,eval_one,le_refl]

noncomputable def Plan.budget : Plan n → Polynomial ℕ
  | emit a => a.budget
  | test a b yes no => dotBound a + cmpBound a b + 1 + (yes.budget + no.budget)

theorem Plan.cost_le (p : Plan n) (q : V n) :
    (p.run q).2 ≤ p.budget.eval (rationalVector q) := by
  induction p with
  | emit a => exact a.write_le q
  | test a b yes no ih jh =>
    simp only [Plan.run,Plan.budget,eval_add,eval_one]
    apply Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (dot_le q a) (cmp_le q a b)) 1)
    split
    · exact ih.trans (Nat.le_add_right _ _)
    · exact jh.trans (Nat.le_add_left _ _)

end FixedQuery

/-- The code determines the cost, with no user-supplied time field. -/
structure CertifiedQueryPlan (spec : FixedQuery.V n → FixedQuery.Action n → Prop) where
  program : FixedQuery.Plan n
  correct : ∀ q, spec q (program.eval q)

theorem CertifiedQueryPlan.execution {spec : FixedQuery.V n → FixedQuery.Action n → Prop}
    (s : CertifiedQueryPlan spec) (q : FixedQuery.V n) :
    spec q (s.program.run q).1.1 ∧
    (s.program.run q).1.2 = FixedQuery.answerValue q (s.program.run q).1.1 ∧
    (s.program.run q).2 ≤ s.program.budget.eval (EncodingSize.rationalVector q) := by
  rw [FixedQuery.Plan.run_correct]
  exact ⟨s.correct q, rfl, s.program.cost_le q⟩

abbrev LinearSeparationSolver (P : Set (Fin n → ℝ)) :=
  CertifiedQueryPlan (FixedQuery.Separates P)
abbrev LinearOptimizationSolver (P : Set (Fin n → ℝ)) :=
  CertifiedQueryPlan (FixedQuery.Optimizes P)
abbrev HasPolynomialTimeSeparationProblem (P : Set (Fin n → ℝ)) : Prop :=
  Nonempty (LinearSeparationSolver P)
abbrev HasPolynomialTimeOptimizationProblem (P : Set (Fin n → ℝ)) : Prop :=
  Nonempty (LinearOptimizationSolver P)

theorem fixed_separation (hP : WellDescribedPolyhedron P L) :
    HasPolynomialTimeSeparationProblem P :=
  ⟨⟨FixedQuery.separate hP, FixedQuery.separate_correct hP⟩⟩

theorem fixed_optimization (hP : WellDescribedPolyhedron P L) :
    HasPolynomialTimeOptimizationProblem P := by
  obtain ⟨_, _, k, t, v, r, reprP, _, _⟩ := hP.exists_bounded_rational_vrepresentation
  exact ⟨⟨FixedQuery.optimize v r, FixedQuery.optimize_correct v r reprP⟩⟩

/-- Fixed-input specialization only. The tree size and the polynomial can
depend on P. This does not supply a uniform oracle reduction for a family. -/
theorem fixed_query_equivalence (hP : WellDescribedPolyhedron P L) :
    HasPolynomialTimeOptimizationProblem P ↔ HasPolynomialTimeSeparationProblem P :=
  iff_of_true (fixed_optimization hP) (fixed_separation hP)

theorem hasPolynomialTimeSeparationProblem_iff (P : Set (Fin n → ℝ)) :
    HasPolynomialTimeSeparationProblem P ↔ Nonempty (LinearSeparationSolver P) := Iff.rfl

theorem hasPolynomialTimeOptimizationProblem_iff (P : Set (Fin n → ℝ)) :
    HasPolynomialTimeOptimizationProblem P ↔ Nonempty (LinearOptimizationSolver P) := Iff.rfl

/-- These compatibility names all concern the fixed-P query model above. -/
theorem hasPolynomialTimeOptimizationProblem_iff_hasPolynomialTimeSeparationProblem
    (hP : WellDescribedPolyhedron P L) :
    HasPolynomialTimeOptimizationProblem P ↔ HasPolynomialTimeSeparationProblem P :=
  fixed_query_equivalence hP

theorem polynomial_time_optimization_of_polynomial_time_separation
    (hP : WellDescribedPolyhedron P L) :
    HasPolynomialTimeSeparationProblem P → HasPolynomialTimeOptimizationProblem P :=
  (fixed_query_equivalence hP).mpr

theorem polynomial_time_separation_of_polynomial_time_optimization
    (hP : WellDescribedPolyhedron P L) :
    HasPolynomialTimeOptimizationProblem P → HasPolynomialTimeSeparationProblem P :=
  (fixed_query_equivalence hP).mp


namespace FixedQuery

/-- Separation for the additional objective row in the sliding-objective
step. The halfspace is supplied in the same orientation as the stored rows.
When it cuts off the query, no call to the old separator is needed. -/
def addRow (a : V n) (b : ℚ) (p : Plan n) : Plan n :=
  .test a b (.emit (.cut a b)) p

def clipped (P : Set (Fin n → ℝ)) (a : V n) (b : ℚ) :=
  {x ∈ P | realVec a ⬝ᵥ x ≤ (b : ℝ)}

theorem addRow_correct (s : LinearSeparationSolver P) (a : V n) (b : ℚ) (q : V n) :
    Separates (clipped P a b) q ((addRow a b s.program).eval q) := by
  simp only [addRow, Plan.eval]
  split
  · rename_i h
    refine ⟨fun x hx => hx.2, ?_⟩
    rw [dotProduct_comm, ← cast_dot]
    exact_mod_cast h
  · rename_i h
    have c := s.correct q
    cases e : s.program.eval q <;> rw [e] at c
    case inside =>
      refine ⟨c, ?_⟩
      rw [dotProduct_comm, ← cast_dot]
      exact_mod_cast le_of_not_gt h
    case cut x d =>
      simp only [Separates] at c
      exact ⟨fun z hz => c.1 z hz.1, c.2⟩
    all_goals contradiction

open EncodingSize

def rowOverhead (S : ℕ) : ℕ :=
  QueryBits.bound S + QueryBits.bound (S + (2 * S + 3)) + 1 + (1 + S)

/-- A uniform polynomial overhead in the combined row and query lengths.
Only one branch is charged. No size parameter for P enters the overhead. -/
theorem addRow_cost (p : Plan n) (a : V n) (b : ℚ) (q : V n) :
    ((addRow a b p).run q).2 ≤
      rowOverhead (rationalVector q + rationalVector a + rational b) + (p.run q).2 := by
  let S := rationalVector q + rationalVector a + rational b
  have h : rationalVector q + rationalVector a ≤ S := Nat.le_add_right _ _
  have d := (QueryBits.dot_cost_le q a).trans (QueryBits.bound_mono h)
  have l := QueryBits.dot_size_le q a
  have hb : rational b ≤ S := Nat.le_add_left _ _
  have c := (QueryBits.lt_cost_le b (QueryBits.dot q a).1).trans
    (QueryBits.bound_mono (show rational b + rational (QueryBits.dot q a).1 ≤
      S + (2 * S + 3) by omega))
  unfold S at d c
  simp only [addRow, Plan.run, Action.write, rowOverhead]
  split <;> omega

def clipSolver (s : LinearSeparationSolver P) (a : V n) (b : ℚ) :
    LinearSeparationSolver (clipped P a b) :=
  ⟨addRow a b s.program, addRow_correct s a b⟩

end FixedQuery

end Theorem726
