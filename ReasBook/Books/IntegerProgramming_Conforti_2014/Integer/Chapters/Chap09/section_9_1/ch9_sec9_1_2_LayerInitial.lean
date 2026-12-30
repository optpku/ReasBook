/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerForest
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WireStart

/-! Initial separation for the actual entry point. Boxing is only
used to preserve feasibility, not to enumerate all unbounded points. -/
namespace FlatnessBits.LayerInitial
open LiftPath BranchTape LayerForest Polynomial
variable {m n : ℕ}

theorem safe (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    {a : Answer n} {t : ℕ} (h : GlobalDescent.run A b (system A b) = some (a, t)) :
    LayerPaths.Good a := by
  cases n with
  | zero => exact LayerPaths.run m 0 A b _ a t h
  | succ n =>
    obtain ⟨_,hf⟩ := RowClassification.detailed n
    obtain ⟨c,v,hv,_⟩ := hf A b
    rw [GlobalDescent.run] at h
    by_cases he : c = .unbounded
    · simp only [GlobalDescent.positive,hv,Option.bind_eq_bind,Option.bind_some,if_pos he] at h
      obtain ⟨_,_,z,_,_,hz,_⟩ := GlobalDescent.boxed_trace A b h
      exact LayerPaths.run _ _ _ _ _ a z hz
    · rw [GlobalDescent.same A b hv he] at h
      exact LayerPaths.run m _ A b _ a t h

theorem certified (k : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ), ∃ a t,
    DirectInitial.initial A b (system A b) rfl = some (a,t) ∧ GlobalDescent.Reduced A b a ∧
      Separate a.toList ∧ MarkerHeader.cost ⟨m,k,A,b⟩ + t + storage a.toList ≤
        p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p,hp⟩ := WireStart.descent k
  refine ⟨p,?_⟩
  intro m A b
  obtain ⟨a,t,ht,hr,hb⟩ := hp A b
  obtain ⟨_,hg⟩ := GlobalDescent.certified k
  obtain ⟨x,u,hu,_⟩ := hg A b
  obtain ⟨_,hi,_⟩ := StackDescent.initial_same k A b _ hu
  obtain ⟨_,hj,_⟩ := SwapDescent.initial_same k A b _ hi
  obtain ⟨_,hx,_⟩ := DirectInitial.transfer A b hj
  have e := (Prod.mk.inj (Option.some.inj (hx.symm.trans ht))).1
  subst x
  refine ⟨a,t,ht,hr,⟨by cases a <;> simp,fun r hm ↦ safe A b hu r ?_⟩,hb⟩
  simpa using hm

end FlatnessBits.LayerInitial
