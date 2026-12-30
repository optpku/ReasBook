/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReducedLoop
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReducedDomain
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReducedVertices

/-! Preserve the output and the number of inspected candidates while
accounting for reduction in both domain tests, vertex recovery, all grid
levels and each visited scale operation. -/
namespace FlatnessBits.NormalizedSearch
open RationalGrid RoundingSearch ReductionBudget
open ReducedSearch (replaceCost)
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def search : Option (Data n × ℕ) × ℕ :=
  let g := ReducedDomain.gate A b
  if h : g.1 then
    let hd := (DomainTest.check_iff A b).mp (by simpa only [g,ReducedDomain.gate_spec] using h)
    let (v,t) := ReducedLoop.loop A b hd.1 hd.2 0 (Nat.zero_le _)
    (some v,g.2+t)
  else (none,g.2)

theorem search_spec :
    (search A b).1 = (ScaledSearch.run A b).1 ∧
    Covers (search A b).2 (ScaledSearch.run A b).2 := by
  have hg := ReducedDomain.covers A b
  simp only [search,ScaledSearch.run,ReducedDomain.gate_spec,WordSearch.gate_spec]
  split
  · rename_i h
    obtain ⟨hi,hk⟩ := (DomainTest.check_iff A b).mp h
    obtain ⟨he,ht⟩ := ReducedLoop.simulate A b hi hk 0 (Nat.zero_le _)
    exact ⟨congrArg some he,plus hg ht⟩
  · exact ⟨rfl,hg⟩

def run : Option (Data n × Data n × ℕ × ℕ) := do
  let (xs,t) ← ReducedVertices.run A b
  let u ← xs.head?
  let (z,r) ← FramePick.run u xs
  let (B,w) ← ReducedFrameMatrix.run u z
  let ((U,v),l) ← ReducedAffineSystem.run A b B u
  let (ans,s) := search U v
  let (p,c) ← ans
  return ((B,u),p,c,t+r+w+l+s)

set_option maxHeartbeats 600000 in
theorem simulate (f p : Data n) (c t : ℕ)
    (h : ReducedSearch.run A b = some (f, p, c, t)) :
    ∃ t', run A b = some (f,p,c,t') ∧ Covers t' t := by
  let xs := VertexList.points A b
  have ho : WordVertices.run A b = some (xs,WordVertices.cost A b) :=
    WordVertices.execution A b
  have hn : ReducedVertices.run A b = some (xs,ReducedVertices.cost A b) :=
    ReducedVertices.execution A b
  simp only [ReducedSearch.run,ho,Option.bind_eq_bind,Option.bind_some] at h
  simp only [run,hn,Option.bind_eq_bind,Option.bind_some]
  cases hu : xs.head? with
  | none => simp [hu] at h
  | some u =>
    cases hz : FramePick.run u xs with
    | none => simp [hu,hz] at h
    | some pair =>
      obtain ⟨z,r⟩ := pair
      let B := FrameDet.matrix u z
      have hs := search_spec (A * B) (b - A.mulVec u)
      unfold B at hs
      simp only [hu,hz,Option.bind_some,ReducedFrameMatrix.execution,
        ReducedAffineSystem.execution,hs.1] at h ⊢
      cases ha : (ScaledSearch.run (A * FrameDet.matrix u z) (b - A.mulVec u)).1 with
      | none => simp [ha] at h
      | some a =>
        obtain ⟨q,k⟩ := a
        simp only [ha,Option.bind_some,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨hf,hp,hc,ht⟩ := h
        subst f p c t
        refine ⟨_,?_,plus (plus (plus (plus (ReducedVertices.covers A b) (replaceCost r))
          (replaceCost (ReducedFrameMatrix.cost u z)))
          (replaceCost (ReducedAffineSystem.cost A b (FrameDet.matrix u z) u))) hs.2⟩
        simp

end FlatnessBits.NormalizedSearch
