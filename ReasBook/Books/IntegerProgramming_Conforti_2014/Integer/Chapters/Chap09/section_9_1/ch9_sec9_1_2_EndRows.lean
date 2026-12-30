/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_IntegerProject

namespace FlatnessBits.EndRows
open IntegerRows IntegerElim Interval
variable {s : Projection.System 1} {v : Fin s.m → Row 1}

def plain {m : ℕ} (w : Fin m → Row 1) := (List.finRange m).map w
def low (xs : List (Row 1)) := xs.filter fun r => decide (pivot r < 0)
def high (xs : List (Row 1)) := xs.filter fun r => decide (0 < pivot r)
def pad (z : Row 1) (xs : List (Row 1)) := if xs.isEmpty then [z] else xs
def lows (xs : List (Row 1)) := pad ![0,-1] (low xs)
def highs (xs : List (Row 1)) := pad ![0,1] (high xs)
def ratio (r : Row 1) : ℚ := (r 0 : ℚ) / pivot r

theorem fraction (h : Represents s v) (i : Fin s.m) :
    ratio (v i) = s.b i / s.A i 0 := by
  obtain ⟨a,ha,e⟩ := h i
  have h₀ : ((v i 0 : ℤ) : ℚ) = a * s.b i := e 0
  have h₁ : (pivot (v i) : ℚ) = a * s.A i 0 := e 1
  rw [ratio,h₀,h₁,mul_div_mul_left _ _ ha.ne']

theorem low_mem (h : Represents s v) (x : ℚ) :
    (∃ r ∈ low (plain v), ratio r = x) ↔ x ∈ lowers s.A s.b := by
  simp only [low,plain,List.mem_filter,List.mem_map,List.mem_finRange,true_and,
    decide_eq_true_eq,lowers,Finset.mem_image,Finset.mem_filter,Finset.mem_univ]
  constructor
  · rintro ⟨_,⟨⟨i,rfl⟩,hp⟩,rfl⟩
    exact ⟨i,(sign h i).2.1.mp hp,(fraction h i).symm⟩
  · rintro ⟨i,hp,rfl⟩
    exact ⟨_,⟨⟨i,rfl⟩,(sign h i).2.1.mpr hp⟩,fraction h i⟩

theorem high_mem (h : Represents s v) (x : ℚ) :
    (∃ r ∈ high (plain v), ratio r = x) ↔ x ∈ uppers s.A s.b := by
  simp only [high,plain,List.mem_filter,List.mem_map,List.mem_finRange,true_and,
    decide_eq_true_eq,uppers,Finset.mem_image,Finset.mem_filter,Finset.mem_univ]
  constructor
  · rintro ⟨_,⟨⟨i,rfl⟩,hp⟩,rfl⟩
    exact ⟨i,(sign h i).1.mp hp,(fraction h i).symm⟩
  · rintro ⟨i,hp,rfl⟩
    exact ⟨_,⟨⟨i,rfl⟩,(sign h i).1.mpr hp⟩,fraction h i⟩

theorem padded (xs : List (Row 1)) (z : Row 1) (hz : ratio z = 0)
    (ys : Finset ℚ) (hr : ∀ x, (∃ r ∈ xs, ratio r = x) ↔ x ∈ ys)
    (x : ℚ) (le : ℚ → ℚ → Prop) (refl : le 0 0)
    (hm : ∀ _ : ys.Nonempty, x ∈ ys ∧ ∀ y ∈ ys, le y x)
    (he : ¬ ys.Nonempty → x = 0) :
    (∃ r ∈ pad z xs, ratio r = x) ∧ ∀ r ∈ pad z xs, le (ratio r) x := by
  cases xs with
  | nil =>
    have hn : ¬ ys.Nonempty := by
      rintro ⟨y,hy⟩
      simpa using (hr y).mpr hy
    simp [pad,he hn,hz,refl]
  | cons r rs =>
    obtain ⟨hx,hl⟩ := hm ⟨_,(hr _).mp ⟨r,by simp,rfl⟩⟩
    exact ⟨(hr _).mpr hx,fun u hu => hl _ ((hr _).mp ⟨u,hu,rfl⟩)⟩

theorem bottom (h : Represents s v) :
    (∃ r ∈ lows (plain v), ratio r = lo s.A s.b) ∧
      ∀ r ∈ lows (plain v), ratio r ≤ lo s.A s.b := by
  apply padded _ _ (by simp [ratio]) _ (low_mem h) _ (· ≤ ·) le_rfl
  · intro hne
    rw [lo,dif_pos hne]
    exact ⟨Finset.max'_mem _ _,fun y hy => Finset.le_max' _ _ hy⟩
  · exact fun hn => dif_neg hn

theorem top (h : Represents s v) :
    (∃ r ∈ highs (plain v), ratio r = hi s.A s.b) ∧
      ∀ r ∈ highs (plain v), hi s.A s.b ≤ ratio r := by
  apply padded _ _ (by simp [ratio]) _ (high_mem h) _ (fun y x => x ≤ y) le_rfl
  · intro hne
    rw [hi,dif_pos hne]
    exact ⟨Finset.min'_mem _ _,fun y hy => Finset.min'_le _ _ hy⟩
  · exact fun hn => dif_neg hn

end FlatnessBits.EndRows
