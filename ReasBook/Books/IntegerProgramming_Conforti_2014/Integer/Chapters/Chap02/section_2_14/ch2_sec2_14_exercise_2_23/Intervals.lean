/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_14.ch2_sec2_14_exercise_2_23
import Mathlib

/-! Finite ordered knots. Adjacent abscissae may coincide. The last
index is a singleton, so a one-knot domain needs no special lower bound
on the number of nontrivial segments. -/
namespace BrokenLine223
open Set
variable {l u : ℝ} {f : ℝ → ℝ}

theorem continuous (H : PiecewiseLinearOnInterval l u f) : ContinuousOn f (Icc l u) := by
  let s (i : Fin H.pieces) := Icc (H.lower i) (H.upper i)
  apply ContinuousOn.mono _ H.cover
  apply (locallyFinite_of_finite s).continuousOn_iUnion (fun _ => isClosed_Icc)
  intro i
  exact (show Continuous (fun x => H.slope i * x + H.intercept i) by fun_prop).continuousOn.congr
    (fun x hx => H.eq_affine i x hx)

theorem extend {a b c d : ℝ} (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (onOpen : EqOn f (fun x => c*x+d) (Ioo a b)) :
    EqOn f (fun x => c*x+d) (Icc a b) :=
  onOpen.of_subset_closure hc (by fun_prop) Ioo_subset_Icc_self
    (by rw [closure_Ioo hab.ne])

structure Knots (l u : ℝ) where
  k : ℕ
  t : Fin (k+1) → ℝ
  sorted : Monotone t
  first : t 0 = l
  last : t (Fin.last k) = u

namespace Knots
variable (D : Knots l u)
abbrev Ix := Fin (D.k+1)
def next (j : D.Ix) : D.Ix := ⟨min (j.val+1) D.k,by omega⟩

lemma le_next (j : D.Ix) : j ≤ D.next j := by
  simp only [next,Fin.le_def]; omega

lemma next_le {i j : D.Ix} (h : i < j) : D.next i ≤ j := by
  exact (min_le_left _ _).trans (show i.val + 1 ≤ j.val from h)

def seg (j : D.Ix) := Icc (D.t j) (D.t (D.next j))

lemma sub (j : D.Ix) : D.seg j ⊆ Icc l u := by
  exact Icc_subset_Icc (D.first.ge.trans (D.sorted (Fin.zero_le _)))
    ((D.sorted (Fin.le_last _)).trans D.last.le)

lemma cover : Icc l u ⊆ ⋃ j, D.seg j := by
  intro x hx
  let S := Finset.univ.filter fun j => D.t j ≤ x
  have ne : S.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,D.first.le.trans hx.1⟩⟩
  let j := S.max' ne
  have hj := (Finset.mem_filter.mp (S.max'_mem ne)).2
  refine mem_iUnion.mpr ⟨j,hj,?_⟩
  by_contra! e
  have h : D.next j ≤ j :=
    S.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.le⟩)
  have he : D.next j = Fin.last D.k := by
    apply Fin.ext
    simp only [next,Fin.le_def,Fin.val_last] at *
    omega
  rw [he,D.last] at e
  exact e.not_ge hx.2

/-- Affinity only on open segments. Values at knots remain unrestricted. -/
def Interiors (f : ℝ → ℝ) :=
  ∀ j, ∃ a b : ℝ, EqOn f (fun x => a*x+b) (Ioo (D.t j) (D.t (D.next j)))

theorem closed_piece (hf : D.Interiors f) (hc : ContinuousOn f (Icc l u)) (j : D.Ix) :
    ∃ a b : ℝ, EqOn f (fun x => a*x+b) (D.seg j) := by
  rcases (D.sorted (D.le_next j)).eq_or_lt with eq|lt
  · refine ⟨0,f (D.t j),?_⟩
    intro x hx
    have : D.t j = x := le_antisymm hx.1 (hx.2.trans eq.ge)
    simp [this]
  obtain ⟨a,b,e⟩ := hf j
  exact ⟨a,b,extend lt (hc.mono (D.sub j)) e⟩

noncomputable def ofContinuous (hf : D.Interiors f) (hc : ContinuousOn f (Icc l u)) :
    PiecewiseLinearOnInterval l u f := by
  choose a b eq using D.closed_piece hf hc
  exact ⟨D.k+1,D.t,fun j => D.t (D.next j),a,b,fun j => D.sorted (D.le_next j),
    D.cover,fun j _ h => eq j h⟩

/-- Among functions affine on open segments of the given partition,
continuity characterizes existence of *any* finite closed affine cover. -/
theorem representable_iff (hf : D.Interiors f) :
    Nonempty (PiecewiseLinearOnInterval l u f) ↔ ContinuousOn f (Icc l u) :=
  ⟨fun ⟨h⟩ => continuous h,fun hc => ⟨D.ofContinuous hf hc⟩⟩

end Knots
end BrokenLine223
