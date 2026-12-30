/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SystemScale

namespace FlatnessBits.AxisCost
open Polynomial FlatnessGeometry Columns
attribute [local irreducible] AxisIdentity.start SystemScale.routine AxisMatrix.matrixBits
  AxisMatrix.rhsBits
variable {m n : ℕ}

def Trace (r : BitRoutine) (x y : Bits) (t : ℕ) :=
  IndexedCode.compute r x = some (y,t) ∧ y.length < t ∧
  ∀ f, IndexedCode.evalCode r.code x f = if t ≤ f then some (y,t) else none

theorem exact_steps {r : BitRoutine} {x y : Bits} (h : r.Emits x y) :
    ∃ t, Trace r x y t ∧ t ≤ r.fuel x.length := by
  obtain ⟨t,ht,hl,hb⟩ := IndexedCode.measured h
  refine ⟨t,⟨ht,hl,?_⟩,hb⟩
  intro f
  rw [IndexedCode.compute,IndexedCode.exact_run] at ht
  rw [IndexedCode.exact_run]
  exact ChapterNineCost.single ht f

theorem shape_length (M : Shape n) (a : Fin n → ℚ) :
    (system M a).length ≤ 7 * rational_linear_system_encoding_size M a + 2 := by
  have hn : n ≤ rational_linear_system_encoding_size M a :=
    (vector_size_ge a).trans (Nat.le_add_left _ _)
  have hs : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have := (size_bounds M a).2
  omega

theorem consecutive (r s : BitRoutine) :
    ∃ p : Polynomial ℕ, ∀ {x y z : Bits} {l : ℕ},
      x.length ≤ 7 * l + 2 → r.Emits x y → s.Emits y z →
      ∃ t u, Trace r x y t ∧ Trace s y z u ∧ t + u ≤ p.eval l := by
  obtain ⟨a,ha⟩ := r.polynomial
  obtain ⟨b,hb⟩ := s.polynomial
  refine ⟨(a + b.comp a).comp (7 * X + 2),?_⟩
  intro x y z l hl hr hs
  obtain ⟨t,ht,bt⟩ := exact_steps hr
  obtain ⟨u,hu,bu⟩ := exact_steps hs
  rw [← ha] at bt
  rw [← hb] at bu
  refine ⟨t,u,ht,hu,?_⟩
  rw [eval_comp]
  simp only [eval_add,eval_mul,eval_X,eval_ofNat,eval_comp]
  have h := bt.trans (evalMono a hl)
  exact Nat.add_le_add h (bu.trans (evalMono b (ht.2.1.le.trans h)))

theorem identity : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (M : Shape d) (a : Fin d → ℚ), ∃ t,
    Trace AxisIdentity.start (system M a) (SharpState.state 1 M a) t ∧
    t ≤ p.eval (rational_linear_system_encoding_size M a) := by
  obtain ⟨p,hp⟩ := AxisIdentity.start.polynomial
  refine ⟨p.comp (7 * X + 2),?_⟩
  intro d M a
  obtain ⟨t,ht,hb⟩ := exact_steps (AxisIdentity.started M a)
  refine ⟨t,ht,hb.trans ?_⟩
  rw [← hp,eval_comp,eval_add,eval_mul,eval_X,eval_ofNat,eval_ofNat]
  exact evalMono p (shape_length M a)

theorem round_trip : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (M : Shape d) (a : Fin d → ℚ), ∃ t u,
    Trace (SystemScale.routine false) (system M a) (system (innerMatrix M) a) t ∧
    Trace (SystemScale.routine true) (system (innerMatrix M) a) (system M a) u ∧
    t + u ≤ p.eval (rational_linear_system_encoding_size M a) := by
  obtain ⟨p,hp⟩ := consecutive (SystemScale.routine false) (SystemScale.routine true)
  exact ⟨p,fun M a => hp (shape_length M a) (SystemScale.inward M a) (SystemScale.outward M a)⟩

theorem ready : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (M : Shape d) (a : Fin d → ℚ), ∃ t u,
    Trace (SystemScale.routine false) (system M a) (system (innerMatrix M) a) t ∧
    Trace AxisIdentity.start (system (innerMatrix M) a) (SharpState.state 1 (innerMatrix M) a) u ∧
    t + u ≤ p.eval (rational_linear_system_encoding_size M a) := by
  obtain ⟨p,hp⟩ := consecutive (SystemScale.routine false) AxisIdentity.start
  exact ⟨p,fun M a => hp (shape_length M a) (SystemScale.inward M a)
    (AxisIdentity.started _ _)⟩

end FlatnessBits.AxisCost
