/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FrameDet
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RationalGrid
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_VertexSpan

/-! Selection of a maximum-volume simplex with prescribed first vertex.
The arithmetic charge includes the comparison of both squared determinants
at each iteration. Enumeration and index lookups are not in this subtotal. -/
namespace FlatnessBits.FramePick
open FrameDet Polynomial
variable {n : ℕ} (u : Point n)

def scan (v : Frame n) : List (Frame n) → Option (Frame n × ℕ)
  | [] => some (v,0)
  | w :: ws => do
    let (keep,t) ← FractionEval.test (compareVol u v w)
    let (z,r) ← scan (if keep then v else w) ws
    return (z,t+r)

theorem scan_spec (xs : List (Point n)) (c : ℕ)
    (hc : ∀ v w : Frame n, From xs v → From xs w →
      FractionEval.steps (compareVol u v w) ≤ c)
    (ws : List (Frame n)) (hw : ∀ w ∈ ws, From xs w) (v : Frame n) (hv : From xs v) :
    ∃ z t, scan u v ws = some (z,t) ∧ From xs z ∧
      |(matrix u v).det| ≤ |(matrix u z).det| ∧
      (∀ w ∈ ws, |(matrix u w).det| ≤ |(matrix u z).det|) ∧ t ≤ ws.length*c := by
  induction ws generalizing v with
  | nil => exact ⟨v,0,rfl,hv,le_rfl,by simp, Nat.zero_le _⟩
  | cons w ws ih =>
    have hm := hw w List.mem_cons_self
    let y := if |(matrix u w).det| ≤ |(matrix u v).det| then v else w
    have hy : From xs y ∧ |(matrix u v).det| ≤ |(matrix u y).det| ∧
        |(matrix u w).det| ≤ |(matrix u y).det| := by
      unfold y
      split
      · exact ⟨hv,le_rfl,by assumption⟩
      · exact ⟨hm,le_of_not_ge (by assumption),le_rfl⟩
    obtain ⟨z,t,he,hz,hmax,hall,ht⟩ :=
      ih (fun x hx ↦ hw x (List.mem_cons_of_mem _ hx)) y hy.1
    refine ⟨z,FractionEval.steps (compareVol u v w)+t,?_,hz,hy.2.1.trans hmax,?_,?_⟩
    · simp only [scan, compare_spec, Option.bind_eq_bind, Option.bind_some, decide_eq_true_eq]
      rw [he]
      rfl
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hy.2.2.trans hmax
      · exact hall x hx
    · rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add ht (hc v w hv hm)

def run (xs : List (Point n)) :=
  scan u (fun _ ↦ u) (RationalGrid.vectors xs n)

def Maximal (xs : List (Point n)) (z : Frame n) : Prop :=
  From xs z ∧ ∀ w, From xs w → |(matrix u w).det| ≤ |(matrix u z).det|

theorem selection (d : ℕ) : ∃ p : Polynomial ℕ, ∀ (xs : List (Point d)) (a : Point d),
    a ∈ xs → ∃ z t, run a xs = some (z,t) ∧ Maximal a xs z ∧
      t ≤ xs.length ^ d * p.eval (PeakSize.peak xs) := by
  obtain ⟨p,hp⟩ := FrameDet.bound d
  refine ⟨p,?_⟩
  intro xs a ha
  obtain ⟨z,t,he,hz,_,hm,ht⟩ := scan_spec a xs _ (fun v w ↦ hp xs a v w ha)
    (RationalGrid.vectors xs d) (fun w h ↦ (RationalGrid.vectors_mem xs w).mp h)
    (fun _ ↦ a) (fun _ ↦ ha)
  rw [RationalGrid.vectors_length] at ht
  exact ⟨z,t,he,⟨hz,fun w h ↦ hm w ((RationalGrid.vectors_mem xs w).mpr h)⟩,ht⟩

theorem nonsingular {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hc : IsCompact (rational_matrix_polyhedron A b))
    {z : Frame n} (hz : Maximal u (VertexList.points A b) z) :
    IsUnit (matrix u z).det := by
  obtain ⟨v,hv,hd⟩ := VertexSpan.basis A b u hi hc
  exact isUnit_iff_ne_zero.mpr (abs_pos.mp ((abs_pos.mpr hd.ne_zero).trans_le (hz.2 v hv)))

open scoped Matrix in
theorem coordinate {xs : List (Point n)} {z : Frame n} (hz : Maximal u xs z)
    (hd : IsUnit (matrix u z).det) (x : Point n) (hx : x ∈ xs) (j : Fin n) :
    |(Checked.shapeInverse (matrix u z) *ᵥ (x - u)) j| ≤ 1 := by
  let w := Function.update z j x
  have hw : From xs w := by
    intro i
    by_cases h : i = j
    · simpa [w,h] using hx
    · simpa [w,h] using hz.1 i
  have he : (matrix u z).updateCol j (x-u) = matrix u w := by
    ext i k
    by_cases h : k = j
    · subst k
      simp [matrix,w]
    · rw [Matrix.updateCol_ne h]
      simp [matrix,w,h]
  apply le_of_mul_le_mul_right _ (abs_pos.mpr hd.ne_zero)
  rw [one_mul, ← abs_mul, CramerIdentity.entry _ _ _ hd, he]
  exact hz.2 w hw

end FlatnessBits.FramePick
