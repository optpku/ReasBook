/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerCount

namespace FlatnessBits.LayerSlices
open BranchSearch BranchTape LayerImages LayerFeed
open FrontierFinish (region)
variable {m n : ℕ}
variable (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)

def range (d : Fin (n + 1) → ℤ) :=
  match Projection.extrema A b d with
  | none => []
  | some (l,u) => Levels.levels l u

theorem count_bound (hc : IsCompact (rational_matrix_polyhedron A b))
    (d : FlatDirectionCertificate (rational_matrix_polyhedron A b)) :
    (range A b d.1).length ≤ ProjectedLayers.cap n := by
  unfold range
  cases he : Projection.extrema A b d.1 with
  | none => exact Nat.zero_le _
  | some a =>
    obtain ⟨l,u⟩ := a
    have h := (Projection.branch_count A b hc d he).trans (Nat.le_ceil _)
    exact_mod_cast h

theorem batch_eq (d : Fin (n + 1) → ℤ) (l u : ℚ) :
    let c := makeCut d l u
    ∃ t, batch A b d l u =
      pay t (LayerFeed.scan c A b (coefficientGcd d).natAbs c.levels) := by
  obtain ⟨_,hr⟩ := RowTransform.certified
  obtain ⟨t,ht,_⟩ := hr d
  have hy : RowTransform.cut d l u = some (makeCut d l u,t) := by
    rw [RowTransform.cut,ht]; rfl
  obtain ⟨_,hg⟩ := RowGcd.certified
  obtain ⟨v,hv,_⟩ := hg d
  obtain ⟨_,hx⟩ := MeasuredLevels.certified
  obtain ⟨w,hw,_⟩ := hx l u
  refine ⟨t+(v+w),?_⟩
  simp only [batch,feed,hy,hv,hw,Option.bind_some,pay_add]
  rfl

theorem starts (d : Fin (n + 1) → ℤ) :
    let s : SystemReader.Input := ⟨m,n + 1,A,b⟩
    ∃ t, project s d = pay ((PlainDirection.write s d).2+t)
      (branch A b d (Projection.extrema A b d)) := by
  obtain ⟨_,hf⟩ := DirectionExtrema.certified n
  obtain ⟨t,ht,_⟩ := hf A b d
  have he : (PlainDirection.write ⟨m,n + 1,A,b⟩ d).1 = DirectionBits.input A b d :=
    (PlainDirection.written _ _).2.1
  refine ⟨t,?_⟩
  simp only [project,expand,consume,he,feed,ht,Option.bind_some,pay_add]

theorem partition (hp : IsCompact (rational_matrix_polyhedron A b))
    (d : Fin (n + 1) → ℤ) (hd : d ≠ 0) :
    let s : SystemReader.Input := ⟨m,n + 1,A,b⟩
    let js := range A b d
    ∃ rs t, project s d = some (rs,t) ∧ ready rs ∧ distinct rs ∧
      region rs = points A b ∧
      rs.length ≤ (js.filter (fun j ↦ decide (coefficientGcd d ∣ j))).length ∧
      (PlainDirection.write s d).2 + cost (coefficientGcd d).natAbs js ≤ t := by
  intro s js
  obtain ⟨w,hw⟩ := starts A b d
  change project s d = _ at hw
  cases he : Projection.extrema A b d with
  | none =>
    have hempty := Projection.extrema_spec A b d hp
    rw [he] at hempty hw
    change rational_matrix_polyhedron A b = ∅ at hempty
    have hj : js = [] := by simp [js,range,he]
    refine ⟨[],(PlainDirection.write s d).2+w+0,?_,by simp [ready],by simp [distinct],?_,
      Nat.zero_le _,?_⟩
    · rw [hw]; rfl
    · ext z; simp [region,points,hempty]
    · simp [hj,cost]
  | some z =>
    obtain ⟨l,u⟩ := z
    let c := makeCut d l u
    have hc : c.Valid A b := (ProjectedLayers.exact A b hp hd he).1
    have hj : js = c.levels := by simp [js,range,he,c,Cut.levels,makeCut]
    obtain ⟨v,hv⟩ := batch_eq A b d l u
    obtain ⟨rs,t,hr,hs,hdis,hrg,hl,ht⟩ := swept c A b hc hp c.levels (nodup c)
    change LayerFeed.scan (makeCut d l u) A b (coefficientGcd d).natAbs
      (makeCut d l u).levels = some (rs,t) at hr
    rw [he,branch,hv,hr] at hw
    rw [hj]
    refine ⟨rs,(PlainDirection.write s d).2+w+(v+t),hw,hs,hdis,
      hrg.trans (LayerPartition.exact c A b hc),hl,?_⟩
    change cost (coefficientGcd d).natAbs c.levels ≤ t at ht
    omega

end FlatnessBits.LayerSlices
