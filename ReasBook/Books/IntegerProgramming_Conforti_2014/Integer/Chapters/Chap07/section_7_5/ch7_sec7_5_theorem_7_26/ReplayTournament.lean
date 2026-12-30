/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.ReplayRows

/-! The full vertex list is read along just one actual path, including
the starting vertex, whose comparison with itself is present in finRange. -/
namespace EllipsoidCut.Grid.Replay
open EncodingSize FixedQuery Homogeneous
open scoped Matrix
variable {n m k t : ℕ}

def Good (S : Set (V (n+1))) (p : Plan n) (U : ℕ) :=
  Description S (decode p).plan (p.run 0).2 (width n U) ∧
    (decode p).work ≤ (p.run 0).2 * unitCost n U

def tests (v : Fin k → Vec n) (l : List (Fin k)) :=
  {u : V (n+1) | ∀ i ∈ l, realVec (lift (v i)) ⬝ᵥ u ≤ ((1:ℚ):ℝ)}

lemma noRay (v : Fin k → Vec n) (l : List (Fin k)) (i : Fin k) :
    isRay (tournament v l i) = false := by cases l <;> rfl

lemma tournament_path (v : Fin k → Vec n) (i : Fin k) (l : List (Fin k)) {U : ℕ}
    (h : ((tournament v l i).run 0).2 ≤ U) :
    Good (tests v l) (tournament v l i) U ∧
    (decode (tournament v l i)).base = v i ∧ rationalVector (v i) ≤ U := by
  induction l with
  | nil =>
    have he : tests v [] = Set.univ := by ext; simp [tests]
    simp only [tournament,Plan.run,Action.write] at h
    have hx : rationalVector (v i) ≤ U := by omega
    refine ⟨⟨he.symm ▸ nil _ _,?_⟩,rfl,hx⟩
    have hm : 1 ≤ ((tournament v [] i).run 0).2 := by
      simp only [tournament,Plan.run,Action.write]
      omega
    apply le_trans _ (Nat.le_mul_of_pos_left _ hm)
    simp only [tournament,decode,unitCost]
    omega
  | cons j l ih =>
    let q := tournament v l i
    let y := tournament v l j
    let a := v j - v i
    change ((Plan.test a 0 y q).run 0).2 ≤ U at h
    obtain ⟨hd,ha⟩ := reads a y q
    obtain ⟨⟨hs,hc⟩,hb,hv⟩ := ih (hd.le.trans h)
    have he : tests v (j::l) =
        {u ∈ tests v l | realVec (lift (v j)) ⬝ᵥ u ≤ ((1:ℚ):ℝ)} := by
      ext; simp [tests,and_comm]
    have hn : rationalVector (-(v i)) ≤ U := by rw [neg_length]; exact hv
    obtain ⟨hl,hm⟩ := Frame.move_le (ha.trans h) hn
    have hx : (Frame.move a (-(v i))).1 = v j := by
      rw [Frame.move_val,sub_neg_eq_add]; exact sub_add_cancel _ _
    have hx' : rationalVector (lift (v j)) ≤ width n U := by
      rw [lift_bits,show rational 1 = 3 by decide]
      rw [hx] at hl
      unfold width
      omega
    have h1 : rational 1 ≤ width n U :=
      (show rational 1 ≤ 6 by decide).trans (Nat.le_add_left _ _)
    have hw : 3*(rationalVector a+rationalVector (v i)+6)+3*(Frame.move a (-(v i))).2 ≤
        unitCost n U := by unfold unitCost; omega
    change Good _ (.test a 0 y q) U ∧ (decode (.test a 0 y q)).base = v i ∧ _
    have hy : isRay y = false := noRay _ _ _
    change (decode q).base = v i at hb
    simp only [Good,decode,hy,Bool.false_eq_true,if_false,hb,hx,he]
    exact ⟨⟨prepend hs hx' h1 hd,(Nat.add_le_add hc hw).trans (pay hd)⟩,trivial,hv⟩

def coneTests (v : Fin k → Vec n) (r : Fin t → Vec n) (l : List (Fin t)) :=
  {u ∈ tests v (List.finRange k) | ∀ j ∈ l, realVec (rayRow (r j)) ⬝ᵥ u ≤ ((0:ℚ):ℝ)}

lemma rays_path (v : Fin k → Vec n) (i : Fin k) (r : Fin t → Vec n) (l : List (Fin t)) {U : ℕ}
    (h : ((scanRays r (tournament v (List.finRange k) i) l).run 0).2 ≤ U) :
    Good (coneTests v r l) (scanRays r (tournament v (List.finRange k) i) l) U := by
  induction l with
  | nil =>
    have he : coneTests v r [] = tests v (List.finRange k) := by ext; simp [coneTests]
    rw [he]
    exact (tournament_path v i _ h).1
  | cons j l ih =>
    let q := scanRays r (tournament v (List.finRange k) i) l
    let y : Plan n := .emit .unbounded
    change ((Plan.test (r j) 0 y q).run 0).2 ≤ U at h
    obtain ⟨hd,ha⟩ := reads (r j) y q
    obtain ⟨hs,hc⟩ := ih (hd.le.trans h)
    have he : coneTests v r (j::l) =
        {u ∈ coneTests v r l | realVec (rayRow (r j)) ⬝ᵥ u ≤ ((0:ℚ):ℝ)} := by
      ext; simp [coneTests,and_assoc,and_comm]
    have hx : rationalVector (rayRow (r j)) ≤ width n U := by
      rw [split_bits,show tail (rayRow (r j)) = r j by ext; simp [tail,rayRow]]
      simp only [rayRow,Fin.cons_zero,show rational 0 = 2 by decide,width]
      omega
    have h0 : rational 0 ≤ width n U :=
      (show rational 0 ≤ 6 by decide).trans (Nat.le_add_left _ _)
    have hw : 3*(rationalVector (r j)+6) ≤ unitCost n U := by unfold unitCost; omega
    rw [he]
    exact ⟨prepend hs hx h0 hd,(Nat.add_le_add hc hw).trans (pay hd)⟩

end EllipsoidCut.Grid.Replay
