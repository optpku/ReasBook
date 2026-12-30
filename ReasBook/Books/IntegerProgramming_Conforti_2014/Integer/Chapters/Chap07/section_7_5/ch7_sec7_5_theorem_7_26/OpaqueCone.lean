/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.OpaqueBox

/-! A bounded section of the homogenized system. Its positive heights
use membership of the dehomogenized point, and height zero is recession. -/
namespace EllipsoidCut.Grid.Opaque
open EncodingSize FixedQuery Homogeneous Truncate
open scoped Matrix
variable {n m : ℕ}

def perspective (P : Set (V n)) := {u : V (n+1) | 0 ≤ u 0 ∧
  (u 0 = 0 → rest u ∈ directions P) ∧
  (0 < u 0 → (u 0)⁻¹ • rest u ∈ P)}

lemma cone_eq {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    (hne : (rational_matrix_polyhedron A b).Nonempty) :
    perspective (rational_matrix_polyhedron A b) = rational_matrix_polyhedron (homogenize A b) 0 := by
  ext u
  rw [mem_rational_matrix_polyhedron]
  let f : Fin (m+1) → Vec (n+1) := Fin.cons (Slack.low n) (fun i => Fin.cons (-b i) (A i))
  change (_ : Prop) ↔ ∀ i, realVec (f i) ⬝ᵥ u ≤ ((0:ℚ):ℝ)
  have hl : realVec (Slack.low n) ⬝ᵥ u = -u 0 := by
    simp [Slack.low,realVec,dotProduct,Fin.sum_univ_succ]
  have hf (i : Fin m) :
      realVec (Fin.cons (-b i) (A i) : Vec (n+1)) ⬝ᵥ u ≤ 0 ↔
      realVec (A i) ⬝ᵥ rest u ≤ u 0*(b i:ℝ) := by
    simp [realVec,rest,dotProduct,Fin.sum_univ_succ,mul_comm]
  simp only [perspective,Set.mem_setOf_eq,f,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,hl,
    Rat.cast_zero,neg_nonpos,hf,directions_eq hne,mem_rational_matrix_polyhedron]
  apply and_congr_right
  intro hu
  rcases hu.eq_or_lt with he|hp
  · simp only [← he,zero_mul,lt_self_iff_false,forall_const,IsEmpty.forall_iff,and_true]
    change (∀ i, realVec (A i) ⬝ᵥ rest u ≤ ((0:ℚ):ℝ)) ↔ _
    simp
  · simp only [hp.ne',hp,IsEmpty.forall_iff,forall_const,true_and]
    change (∀ i, realVec (A i) ⬝ᵥ ((u 0)⁻¹ • rest u) ≤ (b i:ℝ)) ↔ _
    simp only [dotProduct_smul,smul_eq_mul,inv_mul_le_iff₀ hp]

lemma cone_family {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P) (hne : ∀ i, (P i).Nonempty) :
    IsWellDescribedFamily (fun i => len i+1) (fun i => dim i+1) (fun i => perspective (P i)) := by
  obtain ⟨π,hπ⟩ := (isWellDescribedFamily_iff _ _ _).mp h
  refine (isWellDescribedFamily_iff _ _ _).mpr ⟨π+3,fun i => ?_⟩
  obtain ⟨hd,m,A,b,eq,ha,hb⟩ := hπ i
  rw [eq]
  have hw := Guard.lift_width ha hb
  rw [Polynomial.eval_add,Polynomial.eval_ofNat]
  exact ⟨Nat.succ_le_succ hd,m+1,homogenize A b,0,cone_eq (eq ▸ hne i),
    fun j k => (hw j k).trans (Nat.add_le_add_right (poly_mono π (Nat.le_succ _)) _),
    fun _ => (show rational 0 ≤ 3 by decide).trans (Nat.le_add_left _ _)⟩

def sectionP (P : Set (V n)) := Truncate.region (perspective P) 0

lemma cone_zero (P : Set (V n)) : (0 : V (n+1)) ∈ sectionP P := by
  exact ⟨⟨le_rfl,fun _ x hx _ _ => by simpa [show rest (0:V (n+1)) = 0 from rfl] using hx,
    fun h => False.elim (lt_irrefl _ h)⟩,fun _ => by simp⟩

lemma section_full {P : Set (V n)} (hi : (interior P).Nonempty) :
    (interior (sectionP P)).Nonempty := by
  obtain ⟨x,hx⟩ := hi
  let t := (1+‖x‖)⁻¹
  let y : V (n+1) := Fin.cons t (t • x)
  have ht : 0 < t := by unfold t; positivity
  have he : y 0 = t := by simp [y]
  have hr : rest y = t • x := by ext; simp [rest,y]
  let D := {z : V (n+1) | 0 < z 0}
  let f := fun z : V (n+1) => (z 0)⁻¹ • rest z
  let B := ⋂ j, {z : V (n+1) | |z j| < 2}
  have hd : IsOpen D := isOpen_lt continuous_const (continuous_apply _)
  have hf : ContinuousOn f D := by
    apply ContinuousOn.smul
    · exact (continuous_apply 0).continuousOn.inv₀ fun z hz => ne_of_gt hz
    · exact (show Continuous (@rest n) by unfold rest; fun_prop).continuousOn
  have hb : IsOpen B := isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) continuous_const
  have ho := (hf.isOpen_inter_preimage hd (isOpen_interior (s:=P))).inter hb
  refine ⟨y,interior_maximal ?_ ho ⟨⟨show 0 < y 0 by rwa [he],?_⟩,Set.mem_iInter.mpr ?_⟩⟩
  · rintro z ⟨⟨hz,hp⟩,hw⟩
    have ht' : 0 < z 0 := hz
    refine ⟨⟨ht'.le,fun e => False.elim (ht'.ne' e),fun _ => interior_subset hp⟩,fun i => ?_⟩
    rw [Nat.zero_add,pow_one]
    exact le_of_lt (Set.mem_iInter.mp hw i)
  · change (y 0)⁻¹ • rest y ∈ interior P
    rwa [he,hr,inv_smul_smul₀ ht.ne']
  · intro j
    change |y j| < 2
    cases j using Fin.cases with
    | zero =>
      rw [he,abs_of_pos ht]
      exact (inv_le_one_of_one_le₀ (by linarith [_root_.norm_nonneg x] : 1 ≤ 1+‖x‖)).trans_lt (by norm_num)
    | succ j =>
      change |rest y j| < 2
      rw [hr,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos ht,← Real.norm_eq_abs]
      unfold t
      rw [inv_mul_lt_iff₀ (by positivity)]
      linarith [norm_le_pi_norm x j,_root_.norm_nonneg x]

end EllipsoidCut.Grid.Opaque
