/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_1_theorem_9_6
import Mathlib.Data.Nat.Size

/-! Conforti, Cornuéjols, Zambelli, pp. 354 and 357–358. The printed
condition uses 3/4 on squared lengths. The earlier API uses 1. These
statements are kept separate. This file checks the swap-count argument
for the textbook condition, without treating a swap as one bit operation. -/

namespace Conforti96

open InnerProductSpace Module
open scoped Matrix

variable {n : ℕ}
abbrev Change (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
abbrev Frame (n : ℕ) := Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))

def Violates (C : Frame n) (k j : Fin n) : Prop :=
  4 * ‖gramSchmidtBasis C j + gram_schmidt_coefficient C j k • gramSchmidtBasis C k‖ ^ 2 <
  3 * ‖gramSchmidtBasis C k‖ ^ 2

def Stable (C : Frame n) : Prop :=
  ∀ k j : Fin n, j.val = k.val + 1 → ¬ Violates C k j

theorem condition_ii_stable {C : Frame n} (h : basis_reduction_condition_ii C) : Stable C := by
  intro k j adj
  let q : Fin (n-1) := ⟨k.val, by omega⟩
  have e : (⟨k.val+1,by omega⟩ : Fin n) = j := Fin.ext adj.symm
  have hh := h q
  dsimp only [q] at hh
  rw [e] at hh
  unfold Violates
  exact not_lt.mpr hh

theorem stable_condition_ii {C : Frame n} (h : Stable C) : basis_reduction_condition_ii C := by
  intro i
  exact le_of_not_gt (h ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
    ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩ rfl)

theorem old_implies_printed {C : Frame n} (h : LegacyReduction.conditionII C) : Stable C :=
  condition_ii_stable (LegacyReduction.to_condition_ii h)

noncomputable def phi (B : RationalBasis n) (U : Change n) : ℕ :=
  ∏ k, (B.prefixGramDet U k).natAbs

theorem positive (B : RationalBasis n) (U : Change n) (hu : IsUnit U.det) :
    0 < phi B U := by
  apply Finset.prod_pos
  intro i _
  exact Int.natAbs_pos.mpr (B.prefixGramDet_pos U hu i).ne'

theorem invariant (B : RationalBasis n) (U V : Change n) (hu : IsUnit U.det) (hv : IsUnit V.det)
    (h : gramSchmidtBasis (B.basisAfterUnimodular U hu) =
         gramSchmidtBasis (B.basisAfterUnimodular V hv)) :
    phi B U = phi B V := by
  unfold phi
  apply Finset.prod_congr rfl
  intro k _
  rw [B.prefixGramDet_eq_of_gramSchmidtBasis_eq U V hu hv h k]

theorem critical (B : RationalBasis n) (U : Change n) (hu : IsUnit U.det)
    (k j : Fin n) (adj : j.val = k.val + 1)
    (hs : Violates (B.basisAfterUnimodular U hu) k j) :
    4 * (B.prefixGramDet (U * Matrix.swap ℤ k j) k).natAbs <
    3 * (B.prefixGramDet U k).natAbs := by
  let hS := Matrix.isUnit_det_mul_swap U hu k j
  let C := B.basisAfterUnimodular U hu
  let D := B.basisAfterUnimodular (U * Matrix.swap ℤ k j) hS
  let t : Set.Iic k := ⟨k, le_refl k⟩
  let f (b : Frame n) (i : Set.Iic k) := ‖gramSchmidt ℝ b i.1‖ ^ 2
  have hem : (∏ i ∈ Finset.univ.erase t, f D i) = ∏ i ∈ Finset.univ.erase t, f C i := by
    apply Finset.prod_congr rfl
    intro i hi
    have hlt : i.1 < k := lt_of_le_of_ne i.2 (fun e ↦ Finset.ne_of_mem_erase hi (Subtype.ext e))
    dsimp [f, C, D, hS]
    rw [B.gramSchmidt_mulSwap_of_lt U hu k j i.1 adj hlt]
  have hp : 0 < ∏ i ∈ Finset.univ.erase t, f C i :=
    Finset.prod_pos fun i _ ↦ sq_pos_of_pos
      (norm_pos_iff.mpr (gramSchmidt_ne_zero i.1 C.linearIndependent))
  have ht : 4 * f D t < 3 * f C t := by
    dsimp [t, f, C, D, hS]
    rw [B.gramSchmidt_mulSwap_current U hu k j adj]
    simpa only [Violates, coe_gramSchmidtBasis] using hs
  have hprod : 4 * (∏ i, f D i) < 3 * (∏ i, f C i) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t),
        ← Finset.mul_prod_erase _ (f C) (Finset.mem_univ t), hem,
        ← mul_assoc, ← mul_assoc]
    exact mul_lt_mul_of_pos_right ht hp
  have hden : (0 : ℝ) < B.rationalGramMatrix.den := by
    exact_mod_cast Nat.pos_of_ne_zero B.rationalGramMatrix.den_ne_zero
  have hr : 4 * (B.prefixGramDet (U * Matrix.swap ℤ k j) k : ℝ) <
      3 * (B.prefixGramDet U k : ℝ) := by
    rw [B.prefixGramDet_cast_real _ hS, B.prefixGramDet_cast_real _ hu,
      mul_left_comm (4 : ℝ), mul_left_comm (3 : ℝ)]
    exact mul_lt_mul_of_pos_left hprod (pow_pos hden _)
  have hi : 4 * B.prefixGramDet (U * Matrix.swap ℤ k j) k < 3 * B.prefixGramDet U k := by
    exact_mod_cast hr
  have := B.prefixGramDet_pos _ hS k
  have := B.prefixGramDet_pos U hu k
  omega

theorem contraction (B : RationalBasis n) (U : Change n) (hu : IsUnit U.det)
    (k j : Fin n) (adj : j.val = k.val + 1)
    (hs : Violates (B.basisAfterUnimodular U hu) k j) :
    4 * phi B (U * Matrix.swap ℤ k j) ≤ 3 * phi B U := by
  have hk : k < j := by omega
  have he : (∏ i ∈ Finset.univ.erase k, (B.prefixGramDet (U * Matrix.swap ℤ k j) i).natAbs) =
      ∏ i ∈ Finset.univ.erase k, (B.prefixGramDet U i).natAbs := by
    apply Finset.prod_congr rfl
    intro i hi
    have := Finset.ne_of_mem_erase hi
    by_cases h : i < k
    · rw [B.prefixGramDet_mulSwap_eq_of_lt U k j i hk h]
    · rw [B.prefixGramDet_mulSwap_eq_of_le U k j i hk (by omega)]
  unfold phi
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ (fun i ↦ (B.prefixGramDet U i).natAbs) (Finset.mem_univ k),
      he, ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (critical B U hu k j adj hs).le

end Conforti96

namespace Conforti96
open InnerProductSpace Module
open scoped Matrix
variable {n : ℕ}

/-- One full textbook round before the last size reduction. The relation
records a valid size-reduced representative and the actual adjacent swap.
It makes no claim about the cost of producing the representative. -/
inductive Round (B : RationalBasis n) : Change n → Change n → Prop where
  | swap {U V : Change n} (hu : IsUnit U.det) (hv : IsUnit V.det)
      (eq : gramSchmidtBasis (B.basisAfterUnimodular U hu) =
            gramSchmidtBasis (B.basisAfterUnimodular V hv))
      (small : basis_reduction_condition_i (B.basisAfterUnimodular V hv))
      (k j : Fin n) (adj : j.val = k.val + 1)
      (bad : Violates (B.basisAfterUnimodular V hv) k j) :
      Round B U (V * Matrix.swap ℤ k j)

theorem Round.progress {B : RationalBasis n} {U V : Change n} (r : Round B U V) :
    IsUnit V.det ∧ 4 * phi B V ≤ 3 * phi B U := by
  cases r with
  | swap hu hv eq _ k j adj bad =>
    refine ⟨Matrix.isUnit_det_mul_swap _ hv k j, ?_⟩
    rw [invariant _ _ _ hu hv eq]
    exact contraction B _ hv k j adj bad

inductive Path (B : RationalBasis n) : Change n → Change n → ℕ → Prop where
  | start {U : Change n} (hu : IsUnit U.det) : Path B U U 0
  | next {U V W : Change n} {s : ℕ} (r : Round B U V) (tail : Path B V W s) :
      Path B U W (s+1)

theorem Path.bound {B : RationalBasis n} {U V : Change n} {s : ℕ} (p : Path B U V s) :
    4^s ≤ 3^s * phi B U := by
  induction p with
  | start hu => simpa using (show 1 ≤ phi B _ from positive B _ hu)
  | @next U V W s r _ ih =>
    calc
      4^(s+1) = 4^s * 4 := pow_succ _ _
      _ ≤ (3^s * phi B V) * 4 := Nat.mul_le_mul_right _ ih
      _ = 3^s * (4 * phi B V) := by ring
      _ ≤ 3^s * (3 * phi B U) := Nat.mul_le_mul_left _ r.progress.2
      _ = 3^(s+1) * phi B U := by ring

theorem three_steps {s x a : ℕ} (h : 4^s ≤ 3^s * x) (hx : x < 2^a) : s < 3*a := by
  by_contra! hh
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hh
  subst s
  have ht : 3^(3*a+d) * 2^a ≤ (4:ℕ)^(3*a+d) := by
    rw [pow_add, pow_add, Nat.pow_mul, Nat.pow_mul, mul_right_comm, ← mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
  exact (not_lt_of_ge (ht.trans h)) (Nat.mul_lt_mul_of_pos_left hx (by positivity))

theorem Path.log_bound {B : RationalBasis n} {U V : Change n} {s : ℕ} (p : Path B U V s) :
    s < 3 * (phi B U).size :=
  three_steps p.bound (Nat.lt_size_self _)

def Final (B : RationalBasis n) (U : Change n) : Prop :=
  ∃ (V : Change n) (hu : IsUnit U.det) (hv : IsUnit V.det),
    gramSchmidtBasis (B.basisAfterUnimodular U hu) =
      gramSchmidtBasis (B.basisAfterUnimodular V hv) ∧
    basis_reduction_condition_i (B.basisAfterUnimodular V hv) ∧
    Stable (B.basisAfterUnimodular V hv)

theorem terminating (B : RationalBasis n) (U : Change n) (hu : IsUnit U.det) :
    ∃ V s, Path B U V s ∧ Final B V := by
  classical
  generalize hp : phi B U = a
  induction a using Nat.strong_induction_on generalizing U with
  | h a ih =>
    obtain ⟨V,hv,eq,small⟩ := B.exists_sizeReducedUnimodular U hu
    by_cases ht : Stable (B.basisAfterUnimodular V hv)
    · exact ⟨U,0,.start hu,V,hu,hv,eq,small,ht⟩
    unfold Stable at ht
    push Not at ht
    obtain ⟨k,j,adj,bad⟩ := ht
    have r : Round B U (V * Matrix.swap ℤ k j) := .swap hu hv eq small k j adj bad
    obtain ⟨hw,hr⟩ := r.progress
    have := positive B U hu
    obtain ⟨Z,s,hp',hz⟩ := ih _ (show phi B (V * Matrix.swap ℤ k j) < a by omega) _ hw rfl
    exact ⟨Z,s+1,.next r hp',hz⟩

end Conforti96

namespace Conforti96
open scoped Matrix
variable {n : ℕ}

/-- Clear denominators using a common multiple. This avoids the incorrect
intermediate inequality bounding the product of all prefixes by a power
of the full determinant (a long first column can coexist with det = 1). -/
def common (B : RationalBasis n) : ℕ := ∏ i, ∏ j, (B.basisMatrix i j).den

theorem common_pos (B : RationalBasis n) : 0 < common B :=
  Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ Rat.den_pos _

theorem common_le (B : RationalBasis n) : common B ≤ 2 ^ B.encodingSize := by
  rw [B.encodingSize_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod' (s := Finset.univ)
  intro i _
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod'
  intro j _
  exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (by
    rw [EncodingSize.rational_eq]; omega))

theorem common_dvd (B : RationalBasis n) (i j : Fin n) : (B.basisMatrix i j).den ∣ common B :=
  (Finset.dvd_prod_of_mem (fun k ↦ (B.basisMatrix i k).den) (Finset.mem_univ j)).trans
    (Finset.dvd_prod_of_mem (fun k ↦ ∏ l, (B.basisMatrix k l).den) (Finset.mem_univ i))

theorem sum_den {ι : Type} (s : Finset ι) (v : ι → ℚ) {d : ℕ}
    (hv : ∀ i, (v i).den ∣ d) : (∑ i ∈ s, v i).den ∣ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd (hv i) ih)

theorem gram_den (B : RationalBasis n) : B.rationalGramMatrix.den ≤ (2 ^ B.encodingSize)^2 := by
  have h : B.rationalGramMatrix.den ∣ common B * common B := by
    apply Matrix.den_dvd_iff.mpr
    intro i j
    rw [RationalBasis.rationalGramMatrix,Matrix.mul_apply]
    apply sum_den
    intro k
    exact (Rat.mul_den_dvd _ _).trans (Nat.mul_dvd_mul (common_dvd B k i) (common_dvd B k j))
  rw [sq]
  exact (Nat.le_of_dvd (Nat.mul_pos (common_pos B) (common_pos B)) h).trans
    (Nat.mul_le_mul (common_le B) (common_le B))

theorem coeff_le (B : RationalBasis n) (i j : Fin n) :
    |B.basisMatrix i j| ≤ (2 : ℚ)^B.encodingSize := by
  have hs : EncodingSize.rational (B.basisMatrix i j) ≤ B.encodingSize := by
    rw [B.encodingSize_eq_sum]
    exact (Finset.single_le_sum (f := fun k ↦ EncodingSize.rational (B.basisMatrix i k))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun k ↦ ∑ l, EncodingSize.rational (B.basisMatrix k l))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  let q := B.basisMatrix i j
  have hn : q.num.natAbs ≤ 2^B.encodingSize :=
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide)
      (by change EncodingSize.rational q ≤ _ at hs; rw [EncodingSize.rational_eq] at hs; omega))
  have hn' : |(q.num : ℚ)| ≤ (2 : ℚ)^B.encodingSize := by
    have hz : |q.num| ≤ ((2^B.encodingSize : ℕ) : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hn
    exact_mod_cast hz
  have hd : (1 : ℚ) ≤ q.den := by exact_mod_cast (show 1 ≤ q.den from q.den_pos)
  change |q| ≤ _
  rw [← q.num_div_den, abs_div, abs_of_pos (by positivity : (0:ℚ) < q.den)]
  exact (div_le_self (abs_nonneg _) hd).trans hn'

theorem gram_num (B : RationalBasis n) (i j : Fin n) :
    (B.rationalGramMatrix.num i j).natAbs ≤ 2^(n+4*B.encodingSize) := by
  have h : |B.rationalGramMatrix i j| ≤ (n : ℚ) * ((2:ℚ)^B.encodingSize)^2 := by
    rw [RationalBasis.rationalGramMatrix, Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _k : Fin n, ((2:ℚ)^B.encodingSize)^2 := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul, sq]
        exact mul_le_mul (coeff_le B k i) (coeff_le B k j) (abs_nonneg _) (by positivity)
      _ = _ := by simp
  have hn : (n : ℚ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hd : (B.rationalGramMatrix.den : ℚ) ≤ ((2:ℚ)^B.encodingSize)^2 := by
    exact_mod_cast gram_den B
  have he := (div_eq_iff (by exact_mod_cast B.rationalGramMatrix.den_ne_zero :
    (B.rationalGramMatrix.den : ℚ) ≠ 0)).mp (B.rationalGramMatrix.num_div_den i j)
  have hq : |(B.rationalGramMatrix.num i j : ℚ)| ≤ (2:ℚ)^(n+4*B.encodingSize) := by
    rw [he,abs_mul,abs_of_nonneg (Nat.cast_nonneg B.rationalGramMatrix.den : (0:ℚ) ≤ B.rationalGramMatrix.den)]
    calc
      _ ≤ (2^n * ((2:ℚ)^B.encodingSize)^2) * ((2:ℚ)^B.encodingSize)^2 :=
        mul_le_mul (h.trans (mul_le_mul_of_nonneg_right hn (sq_nonneg _))) hd
          (Nat.cast_nonneg _) (by positivity)
      _ = _ := by rw [pow_add, mul_comm 4, pow_mul]; ring
  have hz : |B.rationalGramMatrix.num i j| ≤ ((2^(n+4*B.encodingSize) : ℕ) : ℤ) := by exact_mod_cast hq
  rw [← Int.natCast_natAbs] at hz
  exact_mod_cast hz

theorem det_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (d : ℕ) (ha : ∀ i j, (A i j).natAbs ≤ 2^d) :
    A.det.natAbs ≤ 2^((Fintype.card ι+d)*Fintype.card ι) := by
  let k := Fintype.card ι
  rw [Matrix.det_apply]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm ι, (2^d)^k := by
      apply Finset.sum_le_sum
      intro σ _
      have hp : (∏ i, A (σ i) i).natAbs ≤ (2^d)^k := by
        rw [← Int.natAbsHom_apply, map_prod]
        simpa only [Finset.prod_const,Finset.card_univ,k] using
          (Finset.prod_le_prod' (s := Finset.univ)
            (f := fun i ↦ Int.natAbsHom (A (σ i) i))
            (g := fun _ ↦ (2:ℕ)^d) (fun i _ ↦ ha (σ i) i))
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simpa [e] using hp
    _ = k.factorial * (2^d)^k := by simp [Fintype.card_perm,k]
    _ ≤ (2^k)^k * (2^d)^k := Nat.mul_le_mul_right _ ((Nat.factorial_le_pow k).trans
        (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
    _ = _ := by rw [← mul_pow, ← pow_add, ← pow_mul]

end Conforti96

namespace Conforti96
variable {n : ℕ}

theorem prefix_bound (B : RationalBasis n) (k : Fin n) :
    (B.prefixGramDet 1 k).natAbs ≤ 2^((n+(n+4*B.encodingSize))*n) := by
  have hc : Fintype.card (Set.Iic k) ≤ n := by
    simp
  unfold RationalBasis.prefixGramDet
  refine (det_bound _ (n+4*B.encodingSize) ?_).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (Nat.add_le_add_right hc _) hc))
  intro i j
  simpa only [RationalBasis.integralGramMatrix,Matrix.submatrix_apply,Matrix.transpose_one,
    Matrix.one_mul,Matrix.mul_one] using gram_num B i.val j.val

theorem initial (B : RationalBasis n) :
    phi B 1 ≤ 2^(((n+(n+4*B.encodingSize))*n)*n) := by
  unfold phi
  rw [pow_mul]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (Finset.prod_le_prod' (s:=Finset.univ) (f:=fun i ↦ (B.prefixGramDet 1 i).natAbs)
      (g:=fun _ ↦ (2:ℕ)^((n+(n+4*B.encodingSize))*n)) (fun i _ ↦ prefix_bound B i))

theorem Path.input_bound {B : RationalBasis n} {V : Change n} {s : ℕ} (p : Path B 1 V s) :
    s < 3*(((n+(n+4*B.encodingSize))*n)*n+1) := by
  apply three_steps p.bound
  refine (initial B).trans_lt ?_
  rw [pow_succ]
  exact lt_mul_of_one_lt_right (by positivity) (by decide)

/-- Bound on the number of adjacent interchanges, including the case n = 0.
The cost of arithmetic and of finding each size-reduced representative is separate. -/
theorem bounded_reduction (B : RationalBasis n) :
    ∃ U s V, ∃ (hu : IsUnit (Matrix.det (U : Change n))) (hv : IsUnit (Matrix.det (V : Change n))),
      Path B 1 U s ∧ s < 3*(((n+(n+4*B.encodingSize))*n)*n+1) ∧
      InnerProductSpace.gramSchmidtBasis (B.basisAfterUnimodular U hu) =
        InnerProductSpace.gramSchmidtBasis (B.basisAfterUnimodular V hv) ∧
      basis_reduction_condition_i (B.basisAfterUnimodular V hv) ∧
      Stable (B.basisAfterUnimodular V hv) ∧
      (EuclideanSpace.equiv (Fin n) ℝ).symm ''
        matrix_generated_lattice (B.basisMatrix.map (Rat.castHom ℝ)) =
        Submodule.span ℤ (Set.range (B.basisAfterUnimodular V hv)) := by
  obtain ⟨U,s,p,V,hu,hv,eq,small,stable⟩ := terminating B 1 (by simp)
  exact ⟨U,s,V,hu,hv,p,p.input_bound,eq,small,stable,B.basisAfterUnimodular_span V hv⟩
end Conforti96
