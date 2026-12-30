/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.FreeAxis

/-! The direction supplied by any successful coordinate query is an
equation of the polar when the recession cone is a line. After deleting
its pivot, the origin is interior to the resulting polar. -/
namespace EllipsoidCut.Grid.FreeAxis
open EncodingSize FixedQuery Homogeneous Support Eliminate
open Opaque (sectionP)
open scoped Matrix
variable {n m k : ℕ}

def chart (w : Found n) : Chart n := ⟨w.i.succ,Replay.rayRow w.d,0⟩

lemma pivot {w : Found n} {P : Set (V n)} (hw : w.good P) :
    (chart w).a (chart w).i ≠ 0 := by
  have hp : 0 < w.d w.i := by exact_mod_cast (show (0:ℝ) < w.d w.i from hw.2)
  simpa [chart,Replay.rayRow] using hp.ne'

lemma valid {P : Set (V n)} (hne : P.Nonempty) (h : LineCone P)
    {w : Found n} (hw : w.good P) : (chart w).Valid (polar P) := by
  refine ⟨pivot hw,fun u hu => ?_⟩
  simp only [chart,Replay.ray_pair,Rat.cast_zero]
  exact annihilate hne h hu hw.1

lemma equation {w : Found n} {P : Set (V n)} (hw : w.good P) (y : V n) :
    rest (embed (chart w) y) ⬝ᵥ realVec w.d = 0 := by
  let g := chart w
  have hp : (g.a g.i:ℝ) ≠ 0 := by exact_mod_cast pivot hw
  rw [← Replay.ray_pair]
  change realVec g.a ⬝ᵥ embed g y = 0
  rw [split_dot _ _ g.i,unembed]
  have he : embed g y g.i = ((g.b:ℝ)-realVec (drop g.i g.a) ⬝ᵥ y)/(g.a g.i:ℝ) := by
    simp [embed]
  rw [he]
  change (g.a g.i:ℝ)*_+realVec (drop g.i g.a) ⬝ᵥ y = _
  rw [mul_div_cancel₀ _ hp,sub_add_cancel]
  exact Rat.cast_zero

lemma continuous_embed (w : Found n) : Continuous (embed (chart w)) := by
  apply continuous_pi
  intro i
  cases i using Fin.succAboveCases (chart w).i with
  | x => simp only [embed,Fin.insertNth_apply_same,dotProduct]; fun_prop
  | p j => simp [embed]; fun_prop

lemma origin (w : Found n) : embed (chart w) 0 = 0 := by
  ext i
  cases i using Fin.succAboveCases (chart w).i with
  | x => simp [embed,chart]
  | p j => simp [embed]

theorem interior_reduced {P : Set (V n)} {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    (eq : P = rational_matrix_polyhedron A b) (hne : P.Nonempty) (h : LineCone P)
    {v : Fin k → Vec (n+1)}
    (e : sectionP P = convexHull ℝ (Set.range fun i => realVec (v i)))
    {w : Found n} (hw : w.good P) :
    (interior (reduced (chart w) (polar P))).Nonempty := by
  let g := fun i => realVec (v i)
  let W := ⋂ i, {u : V (n+1) | |u i| < 2}
  let T := ⋂ i, {u : V (n+1) | g i 0 = 0 ∨ g i ⬝ᵥ u < g i 0}
  have ho : IsOpen W := isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) continuous_const
  have ht : IsOpen T := by
    apply isOpen_iInter_of_finite
    intro i
    by_cases he : g i 0 = 0
    · simp [he]
    · simp only [he,false_or]
      exact isOpen_lt (by unfold dotProduct; fun_prop) continuous_const
  have hm (i) : g i ∈ sectionP P := by
    rw [e]
    exact subset_convexHull ℝ _ ⟨i,rfl⟩
  have hz : embed (chart w) 0 ∈ W ∩ T := by
    rw [origin]
    refine ⟨Set.mem_iInter.mpr (fun i => by simp),Set.mem_iInter.mpr (fun i => ?_)⟩
    simp only [Set.mem_setOf_eq,dotProduct_zero]
    exact or_iff_not_imp_left.mpr fun hi => lt_of_le_of_ne (hm i).1.1 (Ne.symm hi)
  refine ⟨0,interior_maximal ?_
    ((ho.inter ht).preimage (continuous_embed w)) hz⟩
  rintro y ⟨hW,hT⟩
  change embed (chart w) y ∈ polar P
  rw [Replay.polar_region,support_eq eq hne e]
  refine ⟨(mem_rational_matrix_polyhedron _ _ _).mpr ?_,fun i => ?_⟩
  · intro i
    change g i ⬝ᵥ embed (chart w) y ≤ g i 0
    rcases Set.mem_iInter.mp hT i with hh|hh
    · have h0 : realVec w.d ≠ 0 := by
        intro he
        have hp := hw.2
        simp [he] at hp
      obtain ⟨t,he⟩ := h.2 _ hw.1 h0 _ ((hm i).1.2.1 hh)
      rw [Support.dot,hh,zero_mul,zero_add,he,dotProduct_smul,equation hw,smul_zero]
    · exact hh.le
  · rw [Nat.zero_add,pow_one]
    exact le_of_lt (Set.mem_iInter.mp hW i)

end EllipsoidCut.Grid.FreeAxis
