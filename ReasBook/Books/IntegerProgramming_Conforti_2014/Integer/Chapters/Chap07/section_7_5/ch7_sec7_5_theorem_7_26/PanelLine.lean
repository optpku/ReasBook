/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.PanelCallback

/-! One-dimensional base case from the preserved hull bound, including
points and the empty hull. The vertices occur solely in the proof. -/
namespace EllipsoidCut.Grid.ShapePanel
open EncodingSize FixedQuery Axis Opaque
open scoped Matrix
variable {n H T U : ℕ}

inductive Answer (n : ℕ)
  | yes (x : Vec n)
  | no
  | stuck

def Sound (P : Set (V n)) (T : ℕ) : Answer n → Prop
  | .yes x => realVec x ∈ P ∧ Height T x 0
  | .no => P = ∅
  | .stuck => False

lemma Sound.mono {P : Set (V n)} {z : Answer n} (h : Sound P T z) (hu : T ≤ U) :
    Sound P U z := by
  cases z with
  | yes x => exact ⟨h.1,h.2.mono hu⟩
  | no => exact h
  | stuck => exact h

lemma endpoint {P : Set (V 1)} (hh : Reduce.Hull P H) (hp : P.Nonempty) :
    ∃ x, Axis.Target P (Axis.direction 0) H x := by
  obtain ⟨k,v,he,hv⟩ := hh
  have hk : 0 < k := by
    by_contra! hz
    have hem : Set.range (fun j => realVec (v j)) = ∅ := by
      ext y
      simp only [Set.mem_range,Set.notMem_empty,iff_false]
      rintro ⟨i,_⟩
      exact (Nat.not_lt_of_ge (hz.trans (Nat.zero_le i.val))) i.isLt
    rw [he,hem,convexHull_empty] at hp
    exact Set.not_nonempty_empty hp
  letI : NeZero k := ⟨hk.ne'⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => v j 0) Finset.univ_nonempty
  let x := v i 0
  have hm : ∀ z ∈ P, z 0 ≤ (x:ℝ) := by
    rw [he]
    intro z hz
    change z ∈ {y : V 1 | y 0 ≤ (x:ℝ)}
    refine convexHull_min ?_ ?_ hz
    · rintro _ ⟨j,rfl⟩
      exact (show (v j 0:ℝ) ≤ (x:ℝ) by exact_mod_cast hi j (Finset.mem_univ _))
    intro y hy z hz a b ha hb hab
    exact (add_le_add (mul_le_mul_of_nonneg_left hy ha) (mul_le_mul_of_nonneg_left hz hb)).trans_eq
      (by rw [← add_mul,hab,one_mul])
  have hx := (coord_bits (v i) 0).trans (hv i)
  have hl : |x| < Axis.radius H := by
    unfold Axis.radius
    have ha : |x| ≤ (2:ℚ)^H := by exact_mod_cast abs_le_pow hx
    exact ha.trans_lt (pow_lt_pow_right₀ (by norm_num) (by omega))
  have ht : x.den ≤ 2^H := by
    rw [rational_eq] at hx
    exact (Nat.size_le.mp (show (v i 0).den.size ≤ H by omega)).le
  rw [show Axis.direction 0 = 1 by simp [Axis.direction]]
  refine ⟨x,?_,(abs_le.mp hl.le),ht,?_,?_,fun h => ((abs_lt.mp hl).2.ne h).elim⟩
  · rw [he]
    exact subset_convexHull ℝ _ ⟨i,by
      funext j
      rw [Subsingleton.elim j 0]
      simp [realVec,Axis.point,x]⟩
  · intro y hy _
    have h := hm _ hy
    simpa [realVec,Axis.point] using h
  · intro _ z hz
    simpa using hm z hz

def lineLimit (H : ℕ) := pointBits (Axis.register H (steps H)) + pointBits (resultBits H)
noncomputable def lineCost (H U : ℕ) := oneCost Polynomial.X U (rationalVector (n:=1) 0) H

def line (H : ℕ) (p : Source 1) : Answer 1 × ℕ :=
  let v := LineQuery.one p 0 H
  (match v.1 with
   | .empty => .no
   | .finite x _ => .yes x
   | .ray _ _ => .stuck, v.2+2)

lemma line_ok {P : Set (V 1)} (hh : Reduce.Hull P H) (p : Source 1)
    (ho : ∀ q, Separates P q (p.ask q).1)
    (hu : ∀ q, rationalVector q ≤ lineLimit H → (p.ask q).2 ≤ U) :
    Sound P (lineCost H U) (line H p).1 ∧ (line H p).2 ≤ lineCost H U+2 := by
  let s : LineQuery.Verified P := ⟨p,ho⟩
  obtain ⟨hr,hw,hc⟩ := LineQuery.locate_spec p (oriented 0) H (U:=Polynomial.X.eval
    (U+pointBits (Axis.register H (steps H)))) (fun q hq => by
      rw [Polynomial.eval_X]
      exact (hu q (hq.trans (Nat.le_add_right _ _))).trans (Nat.le_add_right _ _))
  have hb : (LineQuery.one p 0 H).2 ≤ lineCost H U := by
    refine Nat.add_le_add (Nat.add_le_add_left hc _) (LineQuery.check_cost p 0 H hw ?_)
    intro q hq
    rw [Polynomial.eval_X]
    exact (hu q (hq.trans (Nat.le_add_left _ _))).trans (Nat.le_add_right _ _)
  have ha : Axis.Correct P 0 (LineQuery.one p 0 H).1 := by
    by_cases he : P.Nonempty
    · obtain ⟨x,hx⟩ := endpoint hh he
      have ez := hr.trans (LineQuery.near hx s)
      simp only [LineQuery.one,ez]
      exact LineQuery.check_ok s _ hx
    have h0 := Set.not_nonempty_iff_eq_empty.mp he
    change Axis.Correct P 0 (LineQuery.one s.program 0 H).1
    simp only [LineQuery.one]
    cases (LineQuery.locate s.program (Axis.direction 0) H).1 with
    | none => exact h0
    | some x =>
      have hn : ¬ inside (s.program.ask (Axis.point (Axis.direction 0) x)).1 = true :=
        fun h => he ⟨_,(LineQuery.inside_iff s _).mp h⟩
      simp only [LineQuery.check,if_neg hn]
      exact h0
  refine ⟨?_,Nat.add_le_add_right hb _⟩
  simp only [line]
  cases e : (LineQuery.one p 0 H).1 <;> rw [e] at ha
  case empty => exact ha
  case finite x v => exact ⟨ha.1.1,vec_height ((LineQuery.writes _ _ _ e).trans hb)⟩
  case «ray» x d =>
    have hz := ha.2.1
    simp [realVec,dotProduct] at hz

end EllipsoidCut.Grid.ShapePanel
