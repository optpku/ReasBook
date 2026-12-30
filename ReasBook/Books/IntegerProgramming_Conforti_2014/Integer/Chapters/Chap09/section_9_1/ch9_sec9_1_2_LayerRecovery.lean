/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerReplay

/-! Exercise 9.10. At the expansion of a nonzero direction, each
integer point has exactly one preimage in the actual queue. For a
flat direction, charge the expansion together with the point replay
on encoded data. Finding a point in a child is a separate task. -/
namespace FlatnessBits.LayerRecovery
open LayerSource LayerReplay BranchTape BranchSearch LayerSlices LayerFeed Polynomial
open FrontierFinish (amount region)
open ProjectionPolynomial (size)
variable {m n : ℕ}

theorem partitioned (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
    (hp : IsCompact (rational_matrix_polyhedron A b)) (d : Fin (n + 1) → ℤ) (hd : d ≠ 0) :
    let s : SystemReader.Input := ⟨m,n+1,A,b⟩
    ∃ rs w, @ReturnControl.expand driver s d = some (rs,w) ∧
      LayerBill.bill A b d rs w ∧ LayerImages.ready rs ∧ distinct rs ∧
      region rs = points A b ∧
      ∀ z, z ∈ points A b ↔ ∃! q, replay rs z q := by
  obtain ⟨rs,w,hw,hr,hd',he,_⟩ := partition A b hp d hd
  have hb := LayerBill.complete A b d hp hd hw
  refine ⟨rs,w,hw,hb,hr,hd',he,fun z ↦ ?_⟩
  rw [← he]
  exact LayerSource.complete rs hd' (LayerBill.injective A b d hb) z

theorem certified (n : ℕ) : ∃ f : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) →
    ∀ d : FlatDirectionCertificate (rational_matrix_polyhedron A b),
    let s : SystemReader.Input := ⟨m,n+1,A,b⟩
    let limit := f.eval (size A b d.1)
    ∃ rs w, @ReturnControl.expand driver s d.1 = some (rs,w) ∧
      LayerBill.bill A b d.1 rs w ∧ LayerImages.ready rs ∧ distinct rs ∧
      rs.length ≤ ProjectedLayers.cap n ∧ w + amount rs + rs.length ≤ limit ∧
      (∀ z q, restored rs w limit z q ↔ emits rs z q) ∧
      ∀ z, z ∈ points A b ↔ ∃! q, restored rs w limit z q := by
  obtain ⟨p,hp⟩ := LayerSlices.certified n
  obtain ⟨f,hge,hf⟩ := from_queue (n+1)
  refine ⟨f.comp p,?_⟩
  intro m A b hc d s limit
  obtain ⟨rs,w,hw,hr,hd,he,hl,hn,_,hb⟩ := hp A b hc d
  have hbill := LayerBill.complete A b d.1 hc d.2.1 hw
  have hk := LayerBill.injective A b d.1 hbill
  have hs : rs.length ≤ ProjectedLayers.cap n :=
    (hl.trans (List.length_filter_le _ _)).trans hn
  have hlim : limit = f.eval (p.eval (size A b d.1)) := by
    simp only [limit,eval_comp]
  have hex (z q) : restored rs w limit z q ↔ emits rs z q := by
    rw [hlim]
    exact hf rs (fun r hr' ↦ (hr r hr').1) w _ ((Nat.le_add_right _ _).trans hb) z q
  refine ⟨rs,w,hw,hbill,hr,hd,hs,?_,hex,fun z ↦ ?_⟩
  · rw [hlim]; exact hb.trans (hge _)
  simp only [hex,← he]
  exact unique rs hd hk z

end FlatnessBits.LayerRecovery
