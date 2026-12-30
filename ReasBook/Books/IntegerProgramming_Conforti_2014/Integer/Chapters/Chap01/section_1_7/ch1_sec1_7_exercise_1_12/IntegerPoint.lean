/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_7.ch1_sec1_7_exercise_1_12.Certificates
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_5.ch1_sec1_5_theorem_1_13
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_3.ch1_sec1_3_1_remark_1_1.CommonDenominator

/-! Exercise 1.12(iv): short integral solutions. Choose a solution with
as many coordinates of bounded size as possible. After pinning those
coordinates there can be no nonzero kernel direction: normalize one
component to 1, replace the direction by a short rational one, clear
denominators, and reduce the corresponding coordinate modulo the pivot. -/
namespace ChapterOneCheck.LP.IntegerSystem
open Matrix Finset EncodingSize Polynomial RationalLinearSystem

variable {n : ℕ}

def Short (p : Polynomial ℕ) : Prop :=
  ∀ {k t : ℕ} (s : System k), Fits s t → (∃ x, rm s.A *ᵥ x = rv s.b) →
    ∃ y, s.A *ᵥ y = s.b ∧ rationalVector y ≤ p.eval t

theorem short : ∃ p, Short p := by
  obtain ⟨p,hp⟩ := small_point
  refine ⟨p.comp ((X+X+2)^3),?_⟩
  intro k t s h
  rintro ⟨x,hx⟩
  let z : Pack := ⟨k,equations s⟩
  obtain ⟨y,hy,hb⟩ := hp z ⟨x,(eq_spec s x).mpr hx⟩
  refine ⟨y,?_,hb.trans ?_⟩
  · have hq := (eq_spec s (rv y)).mp ((qc z.sys y).mp hy)
    funext i
    apply Rat.cast_injective (α := ℝ)
    exact (RingHom.map_mulVec (Rat.castHom ℝ) s.A y i).trans (congrFun hq i)
  · rw [eval_comp]
    apply poly_mono
    simp only [eval_add,eval_X,eval_pow,eval_ofNat]
    exact Fits.extent_le (s := z) h.eq

lemma lift_eq (s : System n) (x : Fin n → ℚ) (h : s.A *ᵥ x = s.b) :
    rm s.A *ᵥ rv x = rv s.b := by
  funext i
  exact (RingHom.map_mulVec (Rat.castHom ℝ) s.A x i).symm.trans (by simp [rv,h])

lemma stack_eq (s t : System n) (x : Fin n → ℚ) :
    (stack s t).A *ᵥ x = (stack s t).b ↔ s.A *ᵥ x = s.b ∧ t.A *ᵥ x = t.b := by
  constructor
  · intro h
    exact ⟨funext fun i => by simpa [stack,mulVec] using congrFun h (Fin.castAdd t.m i),
      funext fun i => by simpa [stack,mulVec] using congrFun h (Fin.natAdd s.m i)⟩
  · rintro ⟨hs,ht⟩
    funext i
    cases i using Fin.addCases with
    | left i => simpa [stack,mulVec] using congrFun hs i
    | right i => simpa [stack,mulVec] using congrFun ht i

def pin (T : Finset (Fin n)) (v : Fin n → ℚ) : System n :=
  ⟨n,fun i => if i ∈ T then Pi.single i 1 else 0,fun i => if i ∈ T then v i else 0⟩

lemma pin_spec (T : Finset (Fin n)) (v x : Fin n → ℚ) :
    (pin T v).A *ᵥ x = (pin T v).b ↔ ∀ i ∈ T, x i = v i := by
  constructor
  · intro h i hi
    simpa [pin,mulVec,hi,single_dotProduct] using congrFun h i
  · intro h
    funext i
    change Fin n at i
    by_cases hi : i ∈ T
    · simp [pin,mulVec,hi,single_dotProduct,h i hi]
    · simp [pin,mulVec,hi]

lemma pinned {p : Polynomial ℕ} (hp : Short p) {t : ℕ} (s : System n) (hs : Fits s t)
    (ht : 3 ≤ t) (T : Finset (Fin n)) (v x : Fin n → ℚ)
    (hsize : ∀ i ∈ T, rational (v i) ≤ t) (hx : s.A *ᵥ x = s.b)
    (hv : ∀ i ∈ T, x i = v i) :
    ∃ y, s.A *ᵥ y = s.b ∧ (∀ i ∈ T, y i = v i) ∧ rationalVector y ≤ p.eval (t+t) := by
  have hf : Fits (pin T v) t := by
    refine ⟨hs.cols,hs.cols,?_,?_⟩
    · intro i j
      simp only [pin]
      split
      · rw [Pi.single_apply]
        split <;> exact le_trans (by decide) ht
      · exact le_trans (by decide : rational 0 ≤ 3) ht
    · intro i
      simp only [pin]
      split
      next h => exact hsize i h
      · exact le_trans (by decide : rational 0 ≤ 3) ht
  obtain ⟨y,hy,he⟩ := hp _ (hs.stack hf)
    ⟨rv x,lift_eq _ x ((stack_eq ..).mpr ⟨hx,(pin_spec ..).mpr hv⟩)⟩
  obtain ⟨ha,hb⟩ := (stack_eq ..).mp hy
  exact ⟨y,ha,(pin_spec ..).mp hb,he⟩

abbrev D (v : Fin n → ℚ) := rational_vector_common_denominator v
abbrev Z (v : Fin n → ℚ) := common_denominator_scaled_vector v

lemma den_pos (v : Fin n → ℚ) : 0 < D v :=
  Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i _ => (v i).den_ne_zero)

lemma scaled (v : Fin n → ℚ) (i) : (Z v i : ℚ) = D v * v i :=
  congrFun (common_denominator_scaled_vector_eq_smul v) i

lemma scale_size (v : Fin n → ℚ) (i) : (Z v i).natAbs.size ≤ n*rationalVector v := by
  have h : integer (Z v i) ≤ integerVector (Z v) :=
    single_le_sum (f := fun j => integer (Z v j)) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact (Nat.le_succ _).trans (h.trans (common_denominator_scaled_vector_encoding_size_le v))

def cast (v : Fin n → ℤ) : Fin n → ℚ := fun i => v i

lemma direction {p : Polynomial ℕ} (hp : Short p) {t : ℕ} (s : System n)
    (hs : Fits s t) (ht : 3 ≤ t) (T : Finset (Fin n)) (x : Fin n → ℚ)
    (hx : s.A *ᵥ x = 0) (hz : ∀ i ∈ T, x i = 0) (j : Fin n) (hj : x j ≠ 0) :
    ∃ z : Fin n → ℤ, s.A *ᵥ cast z = 0 ∧ (∀ i ∈ T, z i = 0) ∧
      0 < z j ∧ (z j).natAbs.size ≤ t*p.eval (t+t) := by
  let v := fun i => if i = j then (1:ℚ) else 0
  let w := (x j)⁻¹ • x
  let a : System n := ⟨s.m,s.A,0⟩
  have ha : Fits a t := ⟨hs.rows,hs.cols,hs.coeff,fun _ => le_trans (by decide : rational 0 ≤ 3) ht⟩
  have hv (i) (_ : i ∈ insert j T) : rational (v i) ≤ t := by
    unfold v; split <;> exact le_trans (by decide) ht
  have hw (i) (hi : i ∈ insert j T) : w i = v i := by
    by_cases h : i = j
    · simp [h,v,w,hj]
    · simp [v,w,h,hz i ((mem_insert.mp hi).resolve_left h)]
  obtain ⟨y,hy,he,hb⟩ := pinned hp a ha ht _ _ w hv
    (by simp [a,w,Matrix.mulVec_smul,hx]) hw
  change s.A *ᵥ y = 0 at hy
  refine ⟨Z y,?_,?_,?_,(scale_size y j).trans (Nat.mul_le_mul hs.cols hb)⟩
  · rw [show cast (Z y) = (D y:ℚ) • y from common_denominator_scaled_vector_eq_smul _,
      Matrix.mulVec_smul,hy,smul_zero]
  · intro i hi
    have h : i ≠ j := by rintro rfl; exact hj (hz _ hi)
    have e := scaled y i
    rw [he i (mem_insert_of_mem hi)] at e
    simpa [v,h] using e
  · have e := scaled y j
    rw [he j (mem_insert_self ..)] at e
    have h : (Z y j : ℚ) = D y := by simpa [v] using e
    have h' : (0:ℚ) < (Z y j : ℚ) := h.symm ▸ (Nat.cast_pos.mpr (den_pos y))
    exact_mod_cast h'

lemma rat_size (z : ℤ) : rational (z:ℚ) = z.natAbs.size + 2 := by
  simp only [rational,Rat.den_intCast,Rat.num_intCast]
  rw [show Nat.size 1 = 1 by decide]

def Solvable (s : Pack) := hasIntegerSolution s.sys.A s.sys.b

theorem small_integer :
    ∃ q : Polynomial ℕ, ∀ s : Pack, Solvable s →
      ∃ x : Fin s.n → ℤ, s.sys.A *ᵥ cast x = s.sys.b ∧
        rationalVector (cast x) ≤ q.eval (extent s) := by
  classical
  obtain ⟨p,hp⟩ := short
  let f : Polynomial ℕ := X+3
  let g := f + f * p.comp (f+f)
  refine ⟨p.comp (g+g),?_⟩
  intro s h
  let t := extent s+3
  let r := t*p.eval (t+t)
  let T (x : Fin s.n → ℤ) := univ.filter fun i => (x i).natAbs.size ≤ r
  let F (k : ℕ) := ∃ x, s.sys.A *ᵥ cast x = s.sys.b ∧ (T x).card = k
  obtain ⟨v,hv⟩ := (hasIntegerSolution_iff ..).mp h
  have hv' : F (T v).card := ⟨v,hv,rfl⟩
  have bd (x) : (T x).card ≤ s.n := by simpa using card_le_univ (T x)
  obtain ⟨x,hx,he⟩ := Nat.findGreatest_spec (P := F) (bd v) hv'
  have ht : 3 ≤ t := by unfold t; omega
  have hs := (own s).mono (show extent s ≤ t by unfold t; omega)
  have bound (i) (hi : i ∈ T x) : rational (cast x i) ≤ t+r := by
    have hh : (x i).natAbs.size ≤ r := (mem_filter.mp hi).2
    unfold cast
    rw [rat_size]; omega
  obtain ⟨y,hy,hfix,hlen⟩ := pinned hp s.sys (hs.mono (Nat.le_add_right t r))
    (by omega) (T x) (cast x) (cast x) bound hx (fun _ _ => rfl)
  have eq : y = cast x := by
    funext j
    by_contra ne
    have hdir : s.sys.A *ᵥ (y - cast x) = 0 := by rw [Matrix.mulVec_sub,hy,hx,sub_self]
    obtain ⟨z,hz,hzero,hpos,hsize⟩ := direction hp s.sys hs ht (T x) _ hdir
      (fun i hi => sub_eq_zero.mpr (hfix i hi)) j (sub_ne_zero.mpr ne)
    let k := x j / z j
    let w := fun i => x i - k * z i
    have hw : s.sys.A *ᵥ cast w = s.sys.b := by
      rw [show cast w = cast x - (k:ℚ) • cast z by funext i; simp [w,cast],
        Matrix.mulVec_sub, Matrix.mulVec_smul,hz,smul_zero,sub_zero,hx]
    have hj : w j = x j % z j := by
      have e := Int.emod_add_mul_ediv (x j) (z j)
      unfold w k
      rw [mul_comm]; omega
    have hsub : T x ⊂ T w := by
      constructor
      · intro i hi
        apply mem_filter.mpr
        have ew : w i = x i := by simp [w,hzero i hi]
        rw [ew]
        exact mem_filter.mp hi
      · intro h
        apply ne
        apply hfix
        apply h
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [hj]
        apply le_trans _ hsize
        apply Nat.size_le_size
        have := Int.emod_nonneg (x j) hpos.ne'
        have := Int.emod_lt_of_pos (x j) hpos
        omega
    have hb := Nat.le_findGreatest (P := F) (bd w) (show F (T w).card from ⟨w,hw,rfl⟩)
    exact (not_lt.mpr (he.symm ▸ hb)) (card_lt_card hsub)
  refine ⟨x,hx,?_⟩
  rw [← eq]
  simpa only [eval_comp,eval_mul,eval_add,eval_X,eval_ofNat,f,g,t,r] using hlen

end ChapterOneCheck.LP.IntegerSystem
