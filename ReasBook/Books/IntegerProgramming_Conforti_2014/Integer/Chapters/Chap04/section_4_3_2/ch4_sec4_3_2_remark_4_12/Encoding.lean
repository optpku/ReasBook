/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap04.section_4_3_2.ch4_sec4_3_2_remark_4_12.Extract

/-! Bound (4.7), including negative copies for equations, lower bounds
and fixed-zero rows, by the binary endpoint and length encoding. -/
namespace Path412
open LPCalls ChapterOneCheck ChapterOneCheck.LP EncodingSize Matrix
variable (d : Net)

lemma arc_bound : d.m ≤ bits d := by
  have := dimension d.len
  unfold bits; omega

def side (b : ℕ) := 2*(b+3)
def width (b : ℕ) := (4*side b+2)^3 + b + 2

lemma diff (a b : Prop) [Decidable a] [Decidable b] :
    rational ((if a then 1 else 0)-(if b then 1 else 0)) ≤ 3 := by
  split <;> split <;> simp only [sub_self,sub_zero,zero_sub] <;> decide

lemma fits (u : Mask d) : Fits (query d u).sys (4*side (bits d)) := by
  let t := side (bits d)
  have hm := arc_bound d
  have he : d.m ≤ t := by unfold t side; omega
  have ht : 3 ≤ t := by unfold t side; omega
  have h : Fits (balance d) t := by
    refine ⟨?_,he,fun i j => (diff _ _).trans ht,fun i => (diff _ _).trans ht⟩
    change 2+(d.m+d.m) ≤ t
    unfold t side; omega
  have b : Fits (nonneg d.m) t := by
    refine ⟨he,he,?_,fun _ => (by decide : rational 0 ≤ 3).trans ht⟩
    intro i j
    change rational (-((1 : Matrix (Fin d.m) (Fin d.m) ℚ) (show Fin d.m from i) j)) ≤ t
    rw [Matrix.one_apply]
    split <;> apply le_trans _ ht <;> decide
  have k : Fits (lock d u) t := by
    refine ⟨he,he,?_,fun _ => (by decide : rational 0 ≤ 3).trans ht⟩
    intro i j
    change rational ((diagonal fun a => if u.get a then (1:ℚ) else 0) (show Fin d.m from i) j) ≤ t
    rw [diagonal_apply]
    split
    · split <;> apply le_trans _ ht <;> decide
    · exact (by decide : rational 0 ≤ 3).trans ht
  exact (h.eq.stack (b.stack k)).mono (by unfold t; omega)

lemma query_bits (u : Mask d) : (query d u).bits ≤ width (bits d) := by
  have h := Fits.extent_le (s := ⟨d.m,(query d u).sys⟩) (fits d u)
  change d.m + (query d u).sys.bitsOf + 1 ≤ _ at h
  have e : rationalVector (query d u).c = rationalVector d.len := by
    change rationalVector (-d.len) = _
    simp
  have l : rationalVector d.len ≤ bits d := Nat.le_add_left ..
  have t : (query d u).n.size ≤ d.m := ChapterOneCheck.size_le _
  rw [Query.bits,e,width]
  omega

def build (b : ℕ) := (4*side b+1)*(b+1)*Equal324.move b

lemma build_cost (u : Mask d) : assemble d u ≤ build (bits d) := by
  have := (fits d u).rows
  have := arc_bound d
  unfold assemble build
  gcongr

lemma subroutine (u : Mask d) {solve : Solver} {p : Polynomial ℕ} (ht : Timed solve p) :
    (solve (query d u)).2 + (solve (query d u)).1.bits ≤ p.eval (width (bits d)) :=
  (ht _).trans (LP.poly_mono p (query_bits d u))

end Path412
