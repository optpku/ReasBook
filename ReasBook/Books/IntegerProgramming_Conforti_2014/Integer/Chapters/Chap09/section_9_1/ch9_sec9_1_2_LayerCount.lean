/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerSlices

namespace FlatnessBits.LayerSlices
open BranchSearch BranchTape LayerImages LiftPath LayerFeed
open FrontierFinish (region)
variable {m n : ℕ}
variable (c : Cut n) (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)

def fee (g : ℕ) (j : ℤ) :=
  (LayerGuard.prepare g j).2 +
    (LayerGuard.ticks g j + DividesWord.cost (PairPadding.width g j) g)

def cost (g : ℕ) (js : List ℤ) := (js.map (fee g)).sum

theorem lower (g : ℕ) (js : List ℤ) :
    5*(js.map (PairPadding.width g)).sum + 11*js.length ≤ cost g js := by
  induction js with
  | nil => simp [cost]
  | cons j js ih =>
    simp only [cost,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    unfold fee DividesWord.cost WordMagnitude.cost WordMagnitude.negCost at ih ⊢
    omega

theorem swept (hc : c.Valid A b) (hp : IsCompact (rational_matrix_polyhedron A b))
    (js : List ℤ) (hn : js.Nodup) :
    let g := (coefficientGcd c.d).natAbs
    ∃ rs t, LayerFeed.scan c A b g js = some (rs,t) ∧ ready rs ∧ distinct rs ∧
      region rs = part c A b js ∧ rs.length ≤ (allowed c js).length ∧ cost g js ≤ t := by
  let g := (coefficientGcd c.d).natAbs
  induction js with
  | nil =>
    exact ⟨[],0,rfl,by simp [ready],by simp [distinct],by simp [region,part,allowed],
      by simp,by simp [cost]⟩
  | cons j js ih =>
    obtain ⟨hj,hn⟩ := List.nodup_cons.mp hn
    obtain ⟨rs,t,hr,hs,hd,he,hl,ht⟩ := ih hn
    change LayerFeed.scan c A b g js = some (rs,t) at hr
    have hu : LayerGuard.test g j = some (decide (coefficientGcd c.d ∣ j),fee g j) := by
      have h := LayerGuard.tested g j
      have hx : (g : ℤ) = coefficientGcd c.d := OriginWords.sign _
      change _ = some (decide ((g : ℤ) ∣ j),fee g j) at h
      rw [hx] at h
      exact h
    have hx : cost g (j::js) = fee g j + cost g js := rfl
    by_cases h : coefficientGcd c.d ∣ j
    · obtain ⟨a,u,ha,hready,hreg⟩ := single c A b hc hp j h
      have hy : allowed c (j::js) = j::allowed c js := by simp [allowed,h]
      have hz : Disjoint (region (prepend a [])) (region rs) := by
        rw [hreg,he,show region ([] : Queue (n+1)) = ∅ by simp [region],Set.union_empty]
        exact disjoint c A b hc h hj
      refine ⟨prepend a rs,fee g j+(u+t),?_,hready _ hs,separate a rs hd hz,?_,?_,?_⟩
      · change LayerFeed.scan _ _ _ g _ = _
        simp only [LayerFeed.scan,hu,feed,Option.bind_some,decide_eq_true_eq,if_pos h,ha,image,hr,
          pay,Option.map_some]
      · rw [hreg,he,part,part,hy]
        simp only [List.mem_cons,Set.iUnion_iUnion_eq_or_left]
      · rw [hy,List.length_cons]
        cases a <;> simp only [prepend,List.length_cons] <;> omega
      · change cost g _ ≤ _
        rw [hx]
        exact Nat.add_le_add_left (ht.trans (Nat.le_add_left _ _)) _
    · have hy : allowed c (j::js) = allowed c js := by simp [allowed,h]
      refine ⟨rs,fee g j+t,?_,hs,hd,?_,?_,?_⟩
      · change LayerFeed.scan _ _ _ g _ = _
        simp only [LayerFeed.scan,hu,feed,Option.bind_some,decide_eq_true_eq,if_neg h,hr,pay,Option.map_some]
      · rw [he,part,part,hy]
      · rw [hy]; exact hl
      · exact Nat.add_le_add_left ht _

end FlatnessBits.LayerSlices
