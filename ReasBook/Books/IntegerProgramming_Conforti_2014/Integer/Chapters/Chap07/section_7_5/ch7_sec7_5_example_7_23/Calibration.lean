/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_example_7_23.Cramer
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_example_7_23.LiftOracle

namespace Subtour723.PhaseI
open EncodingSize FixedQuery EllipsoidCut EllipsoidCut.Grid
open scoped Matrix
variable {n m : ℕ}

/-- The row bound is four and the vertex bound is 256(d+1)^3.
These numerical constants work for all graph sizes. -/
def settings : Parameters := ⟨3,0,255,3⟩

lemma vertices (E : Edges n m) :
    ∃ k, ∃ v : Fin k → Vec (m+1), body E = convexHull ℝ (Set.range fun j => realVec (v j)) ∧
      (∀ j, rationalVector (v j) ≤ major 255 3 (m+1)) ∧
      k ≤ 2^countBits (m+1) (major 255 3 (m+1)) := by
  obtain ⟨k,A,b,e,hA,hb⟩ := presentation E
  have hB := bounded E
  rw [e] at hB ⊢
  apply vertex_list (convex_polyhedron_le_set_local _ _) (compact_matrix A b hB)
  intro x hx
  have hm := (mem_extremePoints_iff_left.mp hx).1
  obtain ⟨I,hi,hl⟩ := (mem_extremePoints_iff_exists_active_linearlyIndependent_rows
    (A.map (Rat.castHom ℝ)) (fun j => (b j:ℝ)) hm).mp hx
  let B : Matrix (Fin (m+1)) (Fin (m+1)) ℚ := fun i j => A (I i) j
  let u : Vec (m+1) := fun i => b (I i)
  exact small_solution B u (fun i => hA (I i)) (fun i => hb (I i))
    (Matrix.linearIndependent_rows_iff_isUnit.mp hl) x (funext hi)

lemma major_mono {a b : ℕ} (h : a ≤ b) : major 255 3 a ≤ major 255 3 b :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) _)

lemma radius (E : Edges n m) {k : ℕ} {v : Fin k → Vec (m+1)}
    (e : body E = convexHull ℝ (Set.range fun j => realVec (v j)))
    (hw : ∀ j, rationalVector (v j) ≤ major 255 3 (m+1))
    (hk : k ≤ 2^countBits (m+1) (major 255 3 (m+1))) (L : ℕ) :
    (body E ⊆ ball 0 (2^(m+1+settings.vertex (m+1) L))) ∧
    (∃ z, ball z ((2^settings.radius (m+1) L)⁻¹) ⊆ body E) ∧
    ∀ j, rationalVector (v j) ≤ settings.vertex (m+1) L := by
  have h : major 255 3 (m+1) ≤ settings.vertex (m+1) L :=
    major_mono (Nat.le_add_right _ _)
  have hv := fun j => (hw j).trans h
  have hc : k ≤ 2^countBits (m+1) (settings.vertex (m+1) L) := by
    apply hk.trans
    exact Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.add_le_add le_rfl h) h))
  refine ⟨outer e hv,?_,hv⟩
  have hi := full E
  obtain ⟨s,A,b,hb,hA,hr⟩ := presentation E
  rw [hb] at hi e ⊢
  have hl : settings.rows L = 4 := by simp [settings,Parameters.rows,major]
  unfold Parameters.radius
  rw [hl]
  exact Grid.inner hA hr e hv hc hi

/-- Specialization of Callback.coded_optimization with concrete radii.
The bit cost is the one computed by the callback driver itself. -/
theorem ellipsoid :
    ∃ σ : Polynomial ℕ, ∀ {n m : ℕ} (E : Edges n m), 0 < m → ∀ c : Vec (m+1),
      ∃ x : Vec (m+1), let z := Callback.convertPlan settings (graphBits n m+1) (callback E) c
        z.1 = some (x,c ⬝ᵥ x) ∧ Optimizes (body E) c (.vertex x) ∧
        z.2 ≤ σ.eval (graphBits n m+1+rationalVector c) := by
  obtain ⟨π,hπ⟩ := uniform
  let I := ℕ × ℕ × ℕ
  obtain ⟨σ,hσ⟩ := full_polynomial (ι:=I) settings π
    (dim:=fun i => i.2.1+1) (len:=fun i => graphBits i.1 i.2.1+1)
    (bits:=fun i => i.2.2) (by intro i; dsimp only [graphBits]; omega)
  refine ⟨σ,?_⟩
  intro n m E hm c
  let d := m+1
  let L := graphBits n m+1
  let H := settings.vertex d L
  let B := d+H
  let b := settings.radius d L
  let Q := queryLimit d B b H (rationalVector c)
  have hd : 1 < d := Nat.succ_lt_succ hm
  obtain ⟨k,v,e,hw,hk⟩ := vertices E
  obtain ⟨hout,⟨z,hz⟩,hv⟩ := radius E e hw hk L
  obtain ⟨he,hc⟩ := Callback.batch_spec hd B b H (callback E) c (U:=π.eval (L+Q))
    (fun q hq => (hπ E q).trans (poly_mono π (Nat.add_le_add_left hq _)))
  obtain ⟨x,hx,ho⟩ := Grid.optimize_spec hd hout hz e hv (oracle:=Callback.oracle (callback E))
    (fun q => (run_spec E q).1) c
  exact ⟨x,he.trans hx,ho,(Nat.add_le_add_left hc (settings.setup d L)).trans
    (hσ (n,m,rationalVector c))⟩

end Subtour723.PhaseI
