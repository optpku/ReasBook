/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_EndRows

namespace FlatnessBits.EndCriterion
open IntegerRows IntegerElim Interval EndRows
variable {s : Projection.System 1} {v : Fin s.m → Row 1}

def pairs (xs : List (Row 1)) := highs xs ×ˢ lows xs
def gaps (xs : List (Row 1)) := (pairs xs).map (fun p => combine p.1 p.2)
def zeros (xs : List (Row 1)) :=
  (xs.filter fun r => decide (pivot r = 0)).map (fun r => lower r)

theorem signs {xs : List (Row 1)} {a b : Row 1} (ha : a ∈ highs xs) (hb : b ∈ lows xs) :
    0 < pivot a ∧ pivot b < 0 := by
  unfold highs pad at ha
  unfold lows pad at hb
  constructor
  · split at ha
    · rw [List.mem_singleton.mp ha]; decide
    · exact of_decide_eq_true (List.mem_filter.mp ha).2
  · split at hb
    · rw [List.mem_singleton.mp hb]; decide
    · exact of_decide_eq_true (List.mem_filter.mp hb).2

theorem compare {xs : List (Row 1)} {a b : Row 1} (ha : a ∈ highs xs) (hb : b ∈ lows xs) :
    (0 ≤ combine a b 0 ↔ ratio b ≤ ratio a) ∧
    (combine a b 0 = 0 ↔ ratio b = ratio a) := by
  obtain ⟨hu,hl⟩ := signs ha hb
  have hp : 0 < (pivot a : ℚ) := by exact_mod_cast hu
  have hn : (pivot b : ℚ) < 0 := by exact_mod_cast hl
  change (0 ≤ pivot a * b 0 - pivot b * a 0 ↔ _) ∧
    (pivot a * b 0 - pivot b * a 0 = 0 ↔ _)
  rw [ratio,ratio,div_le_iff_of_neg hn,div_eq_iff hn.ne,div_mul_eq_mul_div,
    div_le_iff₀ hp,eq_div_iff hp.ne',sub_nonneg,sub_eq_zero,mul_comm (pivot a),mul_comm (pivot b)]
  norm_cast

theorem criterion (h : Represents s v) :
    SingletonEnds.same (Endpoints.bounds s.A s.b) = true ↔
      (∀ r ∈ gaps (plain v) ++ zeros (plain v), 0 ≤ r 0) ∧
      (∃ r ∈ gaps (plain v), r 0 = 0) := by
  have gap : (∀ r ∈ gaps (plain v), 0 ≤ r 0) ↔ lo s.A s.b ≤ hi s.A s.b := by
    obtain ⟨⟨a,ha,ea⟩,hu⟩ := top h
    obtain ⟨⟨b,hb,eb⟩,hl⟩ := bottom h
    constructor
    · intro hp
      rw [← ea,← eb,← (compare ha hb).1]
      exact hp _ (List.mem_map.mpr ⟨(a,b),List.mem_product.mpr ⟨ha,hb⟩,rfl⟩)
    · intro he r hr
      obtain ⟨⟨i,j⟩,hij,rfl⟩ := List.mem_map.mp hr
      obtain ⟨h₁,h₂⟩ := List.mem_product.mp hij
      exact (compare h₁ h₂).1.mpr ((hl j h₂).trans (he.trans (hu i h₁)))
  have hit : (∃ r ∈ gaps (plain v), r 0 = 0) → hi s.A s.b ≤ lo s.A s.b := by
    rintro ⟨r,hr,he⟩
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := List.mem_map.mp hr
    obtain ⟨ha,hb⟩ := List.mem_product.mp hab
    exact ((top h).2 a ha).trans (((compare ha hb).2.mp he).ge.trans ((bottom h).2 b hb))
  have zz : (∀ r ∈ zeros (plain v), 0 ≤ r 0) ↔ ∀ i, s.A i 0 = 0 → 0 ≤ s.b i := by
    simp only [zeros,plain,List.forall_mem_map,List.mem_filter,decide_eq_true_eq,
      and_imp,List.mem_finRange,true_implies]
    constructor
    · intro hp i he
      obtain ⟨c,hc,ec⟩ := h i
      have e : (v i 0 : ℚ) = c*s.b i := ec 0
      rw [← mul_nonneg_iff_of_pos_left hc,← e]
      exact_mod_cast (show 0 ≤ v i 0 from hp i ((sign h i).2.2.mpr he))
    · intro hp i he
      obtain ⟨c,hc,ec⟩ := h i
      have e : (v i 0 : ℚ) = c*s.b i := ec 0
      change 0 ≤ v i 0
      have hpq : (0 : ℚ) ≤ v i 0 := by
        rw [e]
        exact mul_nonneg hc.le (hp i ((sign h i).2.2.mp he))
      exact_mod_cast hpq
  rw [List.forall_mem_append,gap,zz]
  simp only [Endpoints.bounds]
  split
  · rename_i ok
    rw [SingletonEnds.same,decide_eq_true_eq]
    constructor
    · intro he
      obtain ⟨a,ha,ea⟩ := (top h).1
      obtain ⟨b,hb,eb⟩ := (bottom h).1
      exact ⟨⟨he.le,fun i e => by simpa [e] using ok i⟩,combine a b,
        List.mem_map.mpr ⟨(a,b),List.mem_product.mpr ⟨ha,hb⟩,rfl⟩,
        (compare ha hb).2.mpr (eb.trans (he.trans ea.symm))⟩
    · exact fun he => le_antisymm he.1.1 (hit he.2)
  · rename_i bad
    refine iff_of_false (by decide) ?_
    rintro ⟨⟨hle,hz⟩,_⟩
    apply bad
    intro i
    rcases lt_trichotomy (s.A i 0) 0 with hl | he | hu
    · rw [← div_le_iff_of_neg hl]
      obtain ⟨r,hr,er⟩ := (low_mem h _).mpr
        (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩,rfl⟩)
      have hm : r ∈ lows (plain v) := by
        unfold lows pad
        rw [if_neg (by simpa using List.ne_nil_of_mem hr)]
        exact hr
      exact er ▸ (bottom h).2 r hm
    · simpa [he] using hz i he
    · rw [← le_div_iff₀ hu]
      obtain ⟨r,hr,er⟩ := (high_mem h _).mpr
        (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩,rfl⟩)
      have hm : r ∈ highs (plain v) := by
        unfold highs pad
        rw [if_neg (by simpa using List.ne_nil_of_mem hr)]
        exact hr
      exact hle.trans (er ▸ (top h).2 r hm)

end FlatnessBits.EndCriterion
