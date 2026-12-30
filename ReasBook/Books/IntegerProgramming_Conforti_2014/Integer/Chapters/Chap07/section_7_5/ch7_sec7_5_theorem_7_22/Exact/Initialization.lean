/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_22.Exact.Iteration

/-! A single choice of radii for all rational systems. On bounded inputs the
initial ball covers the whole polyhedron. In general the proof tracks a bounded
portion retaining interior. No box rows are submitted to the iteration. -/
noncomputable section
namespace Exact722
open EllipsoidCut EllipsoidCut.Grid MeasureTheory EncodingSize
open scoped Matrix

structure Input where
  m : ℕ
  n : ℕ
  A : Matrix (Fin m) (Fin n) ℚ
  b : Fin m → ℚ

namespace Input
def maxSize (i : Input) :=
  max (Finset.univ.sup fun j => Finset.univ.sup fun k => rational (i.A j k))
    (Finset.univ.sup fun j => rational (i.b j))

lemma bounds (i : Input) : (∀ j k, rational (i.A j k) ≤ i.maxSize) ∧
    (∀ j, rational (i.b j) ≤ i.maxSize) ∧ i.maxSize ≤ length i.A i.b := by
  obtain ⟨ha,hb,_⟩ := entries i.A i.b
  unfold maxSize
  refine ⟨fun j k => le_max_of_le_left ?_,fun j => le_max_of_le_right ?_,max_le ?_ ?_⟩
  · exact (Finset.le_sup (f:=fun k => rational (i.A j k)) (Finset.mem_univ k)).trans
      (Finset.le_sup (f:=fun j => Finset.univ.sup fun k => rational (i.A j k)) (Finset.mem_univ j))
  · exact Finset.le_sup (f:=fun j => rational (i.b j)) (Finset.mem_univ j)
  · exact Finset.sup_le fun j _ => Finset.sup_le fun k _ => ha j k
  · exact Finset.sup_le fun j _ => hb j

def size (i : Input) := i.n + i.maxSize
def P (i : Input) := rational_matrix_polyhedron i.A i.b

lemma family : IsWellDescribedFamily size Input.n P := by
  refine (isWellDescribedFamily_iff _ _ _).mpr ⟨Polynomial.X,fun i => ?_⟩
  obtain ⟨ha,hb,_⟩ := i.bounds
  rw [Polynomial.eval_X]
  exact ⟨Nat.le_add_right _ _,i.m,i.A,i.b,rfl,fun j k => (ha j k).trans (Nat.le_add_left _ _),
    fun j => (hb j).trans (Nat.le_add_left _ _)⟩

lemma preserve (i : Input) {H : ℕ} (h : Truncate.Sufficient i.P H)
    (hi : (interior i.P).Nonempty) :
    (interior (Truncate.region i.P (H+1))).Nonempty := by
  obtain ⟨x,hx,hx'⟩ := h.nonempty (hi.mono interior_subset)
  have hc : Convex ℝ i.P := convex_polyhedron_le_set_local _ _
  have hc' : x ∈ closure (interior i.P) := by
    rw [hc.closure_interior_eq_closure_of_nonempty_interior hi]
    exact subset_closure hx
  let O := ⋂ j : Fin i.n, {y : V i.n | |y j| < (2:ℝ)^(H+1+1)}
  have ho : IsOpen O := isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) continuous_const
  have hxo : x ∈ O := Set.mem_iInter.mpr fun j =>
    (hx' j).trans_lt (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self _))
  refine (mem_closure_iff.mp hc' O ho hxo).mono ((ho.inter isOpen_interior).subset_interior_iff.mpr ?_)
  exact fun y hy => ⟨interior_subset hy.2, fun j => le_of_lt (Set.mem_iInter.mp hy.1 j)⟩

structure Parameters where
  a : ℕ
  e : ℕ
  K : ℕ
  d : ℕ

def box (i : Input) (c : Parameters) := major c.a c.e i.size + 1
def bits (i : Input) (c : Parameters) := i.maxSize + i.box c + 25
def height (i : Input) (c : Parameters) := major c.K c.d (i.n + i.bits c)
def B (i : Input) (c : Parameters) := i.n + i.height c
def r (i : Input) (c : Parameters) := insideBits i.n (i.bits c) (i.height c)
def tests (i : Input) (c : Parameters) := budget i.n (i.B c) (i.r c)

structure Prepared (i : Input) (c : Parameters) : Prop where
  bounded : Bornology.IsBounded i.P → IsValidEllipsoidInitialization i.A i.b (start i.n (i.B c)).state
  outerBox : Truncate.region i.P (i.box c) ⊆ ball 0 (2^i.B c)
  innerBox : (interior i.P).Nonempty →
    (interior (Truncate.region i.P (i.box c))).Nonempty ∧
    ∃ z, ball z ((2^i.r c)⁻¹) ⊆ Truncate.region i.P (i.box c)

theorem prepare : ∃ c, ∀ i : Input, Prepared i c := by
  obtain ⟨a,e,hs⟩ := Truncate.family_radius family
  obtain ⟨K,d,hv⟩ := uniform_vertices
  let c : Parameters := ⟨a,e,K,d⟩
  refine ⟨c,fun i => ?_⟩
  obtain ⟨ha,hb,_⟩ := i.bounds
  obtain ⟨ha',hb'⟩ := Truncate.entries ha hb (i.box c)
  have eq := Truncate.region_eq i.A i.b (i.box c)
  have hbd := Truncate.bounded i.P (i.box c)
  unfold P at hbd
  rw [eq] at hbd
  obtain ⟨_,_,hgen,hw,hk⟩ := hv _ _ (i.bits c) ha' hb' hbd
  constructor
  · intro hi
    have hl : i.maxSize ≤ i.bits c := by unfold bits; omega
    obtain ⟨_,_,hg,hg',_⟩ := hv i.A i.b (i.bits c) (fun j k => (ha j k).trans hl)
      (fun j => (hb j).trans hl) hi
    unfold IsValidEllipsoidInitialization Body.state
    simp only [start_eq]
    exact outer hg hg'
  · unfold P
    rw [eq]
    exact outer hgen hw
  · intro hi
    have ht := i.preserve (hs i) hi
    change (interior (Truncate.region i.P (i.box c))).Nonempty at ht
    refine ⟨ht,?_⟩
    unfold P at ht ⊢
    rw [eq] at ht ⊢
    exact Grid.inner ha' hb' hgen hw hk ht

theorem costs (c : Parameters) : Rate size (fun i => i.tests c +
    (upper i.n (i.B c)+3) + (lower i.n (i.r c)+3) + (i.B c+3)) := by
  have hn : Rate size Input.n := Rate.small fun _ => Nat.le_add_right _ _
  have hl : Rate size (fun i => i.maxSize) := Rate.small fun _ => Nat.le_add_left _ _
  have hs : Rate size size := Rate.small fun _ => le_rfl
  have hb : Rate size (fun i => i.bits c) :=
    (hl.add ((hs.maj c.a c.e).add (Rate.const size 1))).add (Rate.const size 25)
  have hh := (hn.add hb).maj c.K c.d
  have hB := hn.add hh
  have hr := hn.inner hb hh
  have hu := (hB.add (Rate.const size 1)).mul hn
  have hd := (hn.add hr).mul hn
  have ht := ((Rate.const size 4).mul (hn.add (Rate.const size 1))).mul
    ((hu.add hd).add (Rate.const size 1))
  exact ((ht.add (hu.add (Rate.const size 3))).add (hd.add (Rate.const size 3))).add
    (hB.add (Rate.const size 3))

end Input
end Exact722
