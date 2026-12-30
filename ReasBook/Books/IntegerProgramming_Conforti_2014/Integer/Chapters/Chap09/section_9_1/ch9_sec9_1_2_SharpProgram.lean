/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrintedFuel

namespace FlatnessBits.SharpProgram
open Binary BitRoutine Polynomial Columns Conforti96 SharpState FlatnessGeometry FromReduction
attribute [local irreducible] PrintedFuel.routine SharpFinish.routine
variable {n : ℕ} {p : Polynomial ℕ}

def routine (n : ℕ) (p : Polynomial ℕ) := (PrintedFuel.routine n p).seq (SharpFinish.routine n)

theorem emitted (hp : PrintedFuel.Sized p) (C : Shape n) (a : Fin n → ℚ) (hc : IsUnit C.det) :
    ∃ c : Cert (E C a), (routine n p).Emits (system C a) (encodeSharp c) := by
  let B : RationalBasis n := ⟨C,hc⟩
  obtain ⟨V,s,hv,he,_,hs,hf,_⟩ := PrintedRun.finished B
  have ok : Checked.admissible C V = true :=
    (Checked.admissible_iff _ _).mpr ⟨hc,hv,of_printed B V hv ⟨hs,hf⟩⟩
  obtain ⟨c,hy⟩ := SharpFinish.produced C a V ok
  exact ⟨c,chain (PrintedFuel.emitted hp B a he) hy⟩

theorem correct (n : ℕ) : ∃ q : Solver, EllipsoidCorrect q n := by
  obtain ⟨p,hp⟩ := PrintedFuel.exists_size
  obtain ⟨q,hq⟩ := (routine n p).polynomial
  refine ⟨⟨(routine n p).code,q⟩,?_⟩
  intro C a hc
  obtain ⟨c,he⟩ := emitted hp C a hc
  exact ⟨c,to_solver q hq he⟩

theorem measured : ∃ p : Polynomial ℕ, ∀ d : ℕ, ∃ q : Polynomial ℕ,
    ∀ (C : Shape d) (a : Fin d → ℚ), IsUnit C.det →
    ∃ (c : Cert (E C a)) (t : ℕ),
      IndexedCode.compute (routine d p) (system C a) = some (encodeSharp c,t) ∧
      (encodeSharp c).length < t ∧ t ≤ q.eval (rational_linear_system_encoding_size C a) := by
  obtain ⟨p,hp⟩ := PrintedFuel.exists_size
  refine ⟨p,?_⟩
  intro d
  obtain ⟨q,hq⟩ := (routine d p).textbook d
  refine ⟨q,?_⟩
  intro C a hc
  obtain ⟨c,h⟩ := emitted hp C a hc
  obtain ⟨t,ht,hl,hb⟩ := hq C a _ h
  exact ⟨c,t,by rw [IndexedCode.compute,IndexedCode.exact_run,ht],hl,hb⟩

end FlatnessBits.SharpProgram
