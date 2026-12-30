/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerPartitionRun

/-! The inputs to the scan are computed from the projection. Bound the
number of retained systems by the actual divisible levels, before using
the dimension-dependent flatness bound. -/
namespace FlatnessBits.LayerSlices
open BranchSearch BranchTape LayerImages LayerFeed Polynomial
open FrontierFinish (region amount)
open ProjectionPolynomial (size)
variable {m n : ℕ}

theorem paid (s : SystemReader.Input) (d : Fin s.n → ℤ) {rs : Queue s.n} {t w : ℕ}
    (ho : PathCarry.children s d = some (rs, t)) (hn : project s d = some (rs, w)) :
    w ≤ 40*EncodingSize.integerVector d + 23*t + 13 := by
  rcases comparison s d with ⟨h,_⟩ | ⟨_,a,b,h,_,hy,hb⟩
  · rw [ho] at h; contradiction
  have ht := (Prod.mk.inj (Option.some.inj (ho.symm.trans h))).2
  have hw := (Prod.mk.inj (Option.some.inj (hn.symm.trans hy))).2
  have hp := PlainFrontier.charge s d
  omega

theorem certified (n : ℕ) : ∃ f : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ),
    IsCompact (rational_matrix_polyhedron A b) →
    ∀ d : FlatDirectionCertificate (rational_matrix_polyhedron A b),
    let s : SystemReader.Input := ⟨m,n + 1,A,b⟩
    let js := range A b d.1
    ∃ rs w, @ReturnControl.expand driver s d.1 = some (rs,w) ∧
      ready rs ∧ distinct rs ∧ region rs = points A b ∧
      rs.length ≤ (js.filter (fun j ↦ decide (coefficientGcd d.1 ∣ j))).length ∧
      js.length ≤ ProjectedLayers.cap n ∧
      (PlainDirection.write s d.1).2 + cost (coefficientGcd d.1).natAbs js ≤ w ∧
      w + amount rs + rs.length ≤ f.eval (size A b d.1) := by
  obtain ⟨p,hp⟩ := ProjectedFrontier.certified n
  refine ⟨40*X+23*p+13,?_⟩
  intro m A b hc d s js
  obtain ⟨rs,w,hw,hs,hd,he,hl,hcst⟩ := partition A b hc d.1 d.2.1
  obtain ⟨us,t,ht,_,_,hb⟩ := hp A b hc d
  change PathCarry.children s d.1 = some (us,t) at ht
  have eq : rs = us := by
    rcases comparison s d.1 with ⟨h,_⟩ | ⟨vs,_,_,h,_,hy,_⟩
    · rw [ht] at h; contradiction
    exact (Prod.mk.inj (Option.some.inj (hw.symm.trans hy))).1.trans
      (Prod.mk.inj (Option.some.inj (h.symm.trans ht))).1
  subst us
  refine ⟨rs,w,hw,hs,hd,he,hl,count_bound A b hc d,hcst,?_⟩
  have h := paid s d.1 ht hw
  have hi : EncodingSize.integerVector d.1 ≤ size A b d.1 := by unfold size; omega
  simp only [eval_add,eval_mul,eval_X,eval_ofNat]
  omega

end FlatnessBits.LayerSlices
