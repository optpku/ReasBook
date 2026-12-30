/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SingleUniform

/-! One polynomial for all dimensions and all unimodular starting
matrices. Each column has at most n updates. Unused positions in this
bound enlarge the width estimate only, never the machine's charge. -/
namespace FlatnessBits.SweepUniform
open Conforti96 RationalOrthogonal RationalSweep RestoreSize Polynomial SweepWidth
variable {n : ℕ} {B : RationalBasis n} {V : Change n} {a w t u : ℕ}

theorem magnitude (q : ℚ) (h : EncodingSize.rational q ≤ a) :
    |(q : ℝ)| ≤ (2:ℝ)^a := by
  have hn : q.num.natAbs ≤ 2^a := (Nat.lt_size_self _).le.trans
    (Nat.pow_le_pow_right (by decide) (by rw [EncodingSize.rational_eq] at h; omega))
  have hz : |q.num| ≤ ((2^a : ℕ) : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hn
  have he : |(q.num : ℝ)| ≤ (2 : ℝ)^a := by exact_mod_cast hz
  have hd : (1 : ℝ) ≤ q.den := by exact_mod_cast (show 1 ≤ q.den from q.den_pos)
  rw [← q.num_div_den, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, abs_div,
    abs_of_pos (by positivity : (0:ℝ) < q.den)]
  exact (div_le_self (abs_nonneg _) hd).trans he

def Control (B : RationalBasis n) (V : Change n) (a w t : ℕ) :=
  Bound B V (a+t) ∧ Width V (w + t * (a + n*n + 4))

theorem mono (h : Control B V a w t) (htu : t ≤ u) : Control B V a w u := by
  refine ⟨fun j k hk ↦ (h.1 j k hk).trans ?_, fun i j ↦ (h.2 i j).trans ?_⟩
  · exact pow_le_pow_right₀ (by norm_num) (by omega)
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ htu) _

theorem advance (hu : IsUnit V.det) {j k : Fin n} (hk : k < j) (hr : Ready B V j)
    (h : Control B V a w t) (ht : t ≤ n*n) : Control B (shear B V j k) a w (t+1) := by
  refine ⟨by rw [← Nat.add_assoc]; exact increase hu hk h.1 hr, ?_⟩
  intro i l
  have hw := width_step hk h.2 h.1 i l
  rw [Nat.succ_mul]
  omega

def maximumSize (n a w : ℕ) := n * (n * (w + n*n * (a+n*n+4)))

theorem matrix (h : Control B V a w t) (ht : t ≤ n*n) :
    matrixSize V ≤ maximumSize n a w :=
  SweepWidth.size (mono h ht).2

def Charges (B : RationalBasis n) (a w z : ℕ) :=
  ∀ (U : Change n), matrixSize U ≤ maximumSize n a w →
    ∀ j k, WordSweep.shearCost B U j k ≤ z

variable {z : ℕ}

theorem column_run (hu : IsUnit V.det) (j : Fin n) (hr : Ready B V j)
    (hc : Control B V a w t) (hz : Charges B a w z) (m : ℕ) (hm : m ≤ j.val)
    (ht : t + m ≤ n*n) :
    Control B (column B V j m) a w (t+m) ∧ WordSweep.columnCost B V j m ≤ m*z := by
  induction m with
  | zero => exact ⟨hc, by simp [WordSweep.columnCost]⟩
  | succ m ih =>
    obtain ⟨h,he⟩ := ih (by omega) (by omega)
    obtain ⟨hv,hg,ho,_⟩ := column_spec B V hu j m (by omega)
    have hv' : Ready B (column B V j m) j := by
      intro i hi k hk
      rw [coeff_real B _ hv, GramSchmidtUpdate.coefficient_eq_of_apply_eq_of_gramSchmidtBasis_eq
        _ _ i k (ho i hi.ne) hg, ← coeff_real B V hu]
      exact hr i hi k hk
    have hlt : m < j.val := hm
    simp only [column, WordSweep.columnCost, dif_pos hlt, Nat.succ_mul]
    rw [← Nat.add_assoc]
    refine ⟨advance hv (by exact Fin.mk_lt_mk.mpr (by omega)) hv' h (by omega),
      Nat.add_le_add he (hz _ (matrix h (by omega)) _ _)⟩

theorem sweep_run (hu : IsUnit V.det) (hc : Control B V a w 0) (hz : Charges B a w z)
    (m : ℕ) (hm : m ≤ n) :
    Control B (sweep B V m) a w (m*n) ∧ WordSweep.cost B V m ≤ m*n*z := by
  induction m with
  | zero => simpa only [Nat.zero_mul, sweep, WordSweep.cost, le_refl, and_true] using hc
  | succ m ih =>
    have hlt : m < n := hm
    let j : Fin n := ⟨m,hlt⟩
    obtain ⟨h,he⟩ := ih hlt.le
    obtain ⟨hv,_,hs⟩ := sweep_spec B V hu m hlt.le
    have hr : Ready B (sweep B V m) j := by
      intro i hi k hk
      rw [coeff_real B _ hv]
      exact hs i hi k hk
    have ht : m*n + m ≤ (m+1)*n := by rw [Nat.succ_mul]; omega
    obtain ⟨h',he'⟩ := column_run hv j hr h hz m le_rfl
      (ht.trans (Nat.mul_le_mul_right _ hm))
    simp only [sweep, WordSweep.cost, dif_pos hlt]
    refine ⟨mono h' ht, (Nat.add_le_add he he').trans ?_⟩
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ ht

theorem certified : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (B : RationalBasis n) (V : Change n),
    IsUnit V.det → WordSweep.cost B V n + matrixSize (sweep B V n) ≤
      p.eval (B.encodingSize + matrixSize V) := by
  obtain ⟨p,hp⟩ := SingleUniform.shear_bound
  let u : Polynomial ℕ := X * (X * (X + X*X*(p+X*X+4)))
  refine ⟨X*X*p.comp (X+u)+u,?_⟩
  intro n B V hu
  let s := B.encodingSize + matrixSize V
  have hn : n ≤ s := (PrintedLength.dimension B).trans (Nat.le_add_right _ _)
  have hc : Control B V (p.eval s) s 0 := by
    simp only [Control,Nat.add_zero,Nat.zero_mul]
    exact ⟨fun j k _ ↦ magnitude _ ((Nat.le_add_left _ _).trans (hp B V j k)),
      fun i j ↦ ((entry_size (V i) j).trans (row_size V i)).trans (Nat.le_add_left _ _)⟩
  have hmax : maximumSize n (p.eval s) s ≤ u.eval s := by
    simp only [maximumSize,u,eval_mul,eval_add,eval_X,eval_ofNat]
    gcongr
  have hz : Charges B (p.eval s) s (p.eval (s + u.eval s)) := by
    intro U hU j k
    have he := (hp B U j k).trans (evalMono p (show B.encodingSize + matrixSize U ≤
      s + u.eval s from Nat.add_le_add (Nat.le_add_right _ _) (hU.trans hmax)))
    omega
  obtain ⟨h,he⟩ := sweep_run hu hc hz n le_rfl
  rw [eval_add,eval_mul,eval_mul,eval_X,eval_comp,eval_add,eval_X]
  exact Nat.add_le_add (he.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hn hn)))
    ((matrix h le_rfl).trans hmax)

end FlatnessBits.SweepUniform
