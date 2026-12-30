/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_7.ch1_sec1_7_exercise_1_12.IntegerPoint

/-! Bound the integer row product of a separating multiplier before
applying the small-solution theorem. Each multiplier is reduced modulo
the common denominator of its entire augmented row. -/
namespace ChapterOneCheck.LP.IntegerSystem
open Matrix Finset EncodingSize Polynomial RationalLinearSystem

def aug (s : Pack) (i : Fin s.sys.m) : Fin (s.n+1) → ℚ :=
  Fin.cases (s.sys.b i) (s.sys.A i)

def cap (s : Pack) := (extent s+1)*(extent s+extent s)

lemma aug_size (s : Pack) (i j) : (Z (aug s i) j).natAbs.size ≤ cap s := by
  have ha : rationalVector (aug s i) = rational (s.sys.b i) + rationalVector (s.sys.A i) := by
    rw [rationalVector,Fin.sum_univ_succ]; simp [aug]
  have hr : rationalVector (s.sys.A i) ≤ extent s :=
    (row s.sys.A i).trans (by unfold extent System.bitsOf; omega)
  apply (scale_size _ _).trans
  rw [ha]
  exact Nat.mul_le_mul (Nat.add_le_add (size_cols s) le_rfl) (Nat.add_le_add (size_rhs s i) hr)

lemma sum_size {m t : ℕ} (v : Fin m → ℝ) (c : Fin m → ℤ) (z : ℤ)
    (hv : ∀ i, |v i| ≤ 1) (hc : ∀ i, (c i).natAbs.size ≤ t)
    (he : (z:ℝ) = ∑ i, v i * c i) : z.natAbs.size ≤ m+t := by
  have h : |(z:ℝ)| ≤ (m:ℝ) * 2^t := by
    rw [he]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : Fin m, (2:ℝ)^t := by
        apply sum_le_sum
        intro i _
        rw [abs_mul]
        have ht : |(c i:ℝ)| ≤ 2^t := by
          have := (Nat.size_le.mp (hc i)).le
          rw [← Int.cast_abs,← Nat.cast_natAbs]
          exact_mod_cast this
        exact (mul_le_mul (hv i) ht (abs_nonneg _) zero_le_one).trans (by simp)
      _ = _ := by simp
  have hz : z.natAbs ≤ m*2^t := by rw [← Int.cast_abs,← Nat.cast_natAbs] at h; exact_mod_cast h
  rw [Nat.size_le,pow_add]
  exact hz.trans_lt (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity))

theorem reduce (s : Pack) (h : ¬ Solvable s) :
    ∃ (x : Fin s.sys.m → ℝ) (z : Fin s.n → ℤ),
      rm s.sys.Aᵀ *ᵥ x = rv (cast z) ∧
      rv s.sys.b ⬝ᵥ x ∉ Set.range (Int.cast : ℤ → ℝ) ∧
      ∀ j, (z j).natAbs.size ≤ s.sys.m + cap s := by
  obtain ⟨u,hu,hb⟩ := (integerFarkasLemma s.sys.A s.sys.b).mp h
  obtain ⟨a,ha⟩ := mem_integerVectors_iff.mp hu
  let q := fun i => u i / (D (aug s i) : ℝ)
  let v := fun i => Int.fract (q i)
  let x := fun i => v i * D (aug s i)
  let c := fun j i => Z (aug s i) j
  let k := fun j => ∑ i, ⌊q i⌋ * c j i
  let z := fun j : Fin s.n => a j - k j.succ
  have eq (i j) : (c j i : ℝ) = (D (aug s i):ℝ) * (aug s i j : ℝ) := by
    exact_mod_cast scaled (aug s i) j
  have split (j) :
      (∑ i, (aug s i j : ℝ) * x i) + (k j : ℝ) = ∑ i, u i * (aug s i j : ℝ) := by
    simp only [k,Int.cast_sum,Int.cast_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [eq]
    have hd : (D (aug s i) : ℝ) ≠ 0 := by exact_mod_cast (den_pos (aug s i)).ne'
    have hq : v i + ⌊q i⌋ = q i := Int.fract_add_floor _
    have hm : q i * (D (aug s i) : ℝ) = u i := div_mul_cancel₀ _ hd
    unfold x
    linear_combination (D (aug s i):ℝ) * (aug s i j : ℝ) * hq + (aug s i j : ℝ) * hm
  have hz (j : Fin s.n) : (∑ i, (s.sys.A i j:ℝ) * x i) = (z j:ℝ) := by
    have h := split j.succ
    simp only [aug,Fin.cases_succ] at h
    have huj : (∑ i, u i * (s.sys.A i j : ℝ)) = (a j:ℝ) := congrFun ha j
    rw [huj] at h
    simp only [z,Int.cast_sub]
    exact eq_sub_of_add_eq h
  refine ⟨x,z,?_,?_,?_⟩
  · funext j
    simpa [rm,rv,cast,mulVec,dotProduct] using hz j
  · rintro ⟨b,hb'⟩
    apply hb
    refine ⟨b + k 0,?_⟩
    rw [Int.cast_add,hb']
    simpa [aug,rv,dotProduct] using split 0
  · intro j
    apply sum_size v (c j.succ)
    · intro i
      rw [abs_of_nonneg (Int.fract_nonneg _)]
      exact (Int.fract_lt_one _).le
    · exact fun i => aug_size s i j.succ
    · rw [← hz]
      apply sum_congr rfl
      intro i _
      rw [eq]
      simp only [aug,Fin.cases_succ,x]
      ring

lemma integral (q : ℚ) : q.den = 1 ↔ (q:ℝ) ∈ Set.range (Int.cast : ℤ → ℝ) := by
  constructor
  · intro h
    exact ⟨q.num,by exact_mod_cast (Rat.den_eq_one_iff q).mp h⟩
  · rintro ⟨z,hz⟩
    have e : (z:ℚ) = q := by exact_mod_cast hz
    rw [← e,Rat.den_intCast]

lemma lift_dot {n : ℕ} (x y : Fin n → ℚ) : ((x ⬝ᵥ y : ℚ) : ℝ) = rv x ⬝ᵥ rv y :=
  RingHom.map_dotProduct (Rat.castHom ℝ) x y

def Separates (s : Pack) (y : Fin s.sys.m → ℚ) : Prop :=
  (∀ j, (s.sys.Aᵀ j ⬝ᵥ y).den = 1) ∧ (s.sys.b ⬝ᵥ y).den ≠ 1

theorem sound (s : Pack) (y : Fin s.sys.m → ℚ) (hy : Separates s y) : ¬ Solvable s := by
  apply (integerFarkasLemma _ _).mpr
  refine ⟨rv y,mem_integerVectors_iff_forall.mpr ?_,?_⟩
  · intro j
    have h := (integral _).mp (hy.1 j)
    rw [lift_dot,dotProduct_comm] at h
    exact h
  · rw [dotProduct_comm]
    exact mt (by rw [integral,lift_dot]; exact id) hy.2

/-- A short rational solution may accidentally have integral value on b.
In that case the discrepancy supplies a kernel direction whose value on
b can be set to exactly 1/2, independently of the original discrepancy. -/
theorem small_separator :
    ∃ q : Polynomial ℕ, ∀ s : Pack, ¬ Solvable s →
      ∃ y, Separates s y ∧ rationalVector y ≤ q.eval (extent s) := by
  obtain ⟨p,hp⟩ := short
  refine ⟨p.comp (X + (X+1)*(X+X) + 5),?_⟩
  intro s h
  obtain ⟨x,z,hx,hb,hz⟩ := reduce s h
  let t := extent s + cap s + 5
  have ht : 5 ≤ t := by unfold t; omega
  have hn : s.n+1 ≤ t := by have := size_cols s; unfold t; omega
  have hm : s.sys.m ≤ t := (size_rows s).trans (by unfold t; omega)
  have ca (i j) : rational (s.sys.A i j) ≤ t := (size_entry s i j).trans (by unfold t; omega)
  let a : System s.sys.m := ⟨s.n,s.sys.Aᵀ,cast z⟩
  have fit : Fits a t := by
    refine ⟨by change s.n ≤ t; omega,hm,fun i j => ca j i,?_⟩
    intro i
    change rational (z i : ℚ) ≤ t
    rw [rat_size]
    have := hz i
    have := size_rows s
    unfold t
    omega
  simp only [eval_comp,eval_add,eval_mul,eval_X,eval_one,eval_ofNat]
  obtain ⟨y,hy,hs⟩ := hp a fit ⟨x,hx⟩
  by_cases hden : (s.sys.b ⬝ᵥ y).den = 1
  · have hv := (integral _).mp hden
    rw [lift_dot] at hv
    have ne : rv s.sys.b ⬝ᵥ (x - rv y) ≠ 0 := by
      rw [dotProduct_sub,sub_ne_zero]
      exact fun eq => hb (eq.symm ▸ hv)
    let factor := (1:ℝ)/2 / (rv s.sys.b ⬝ᵥ (x - rv y))
    let w := factor • (x - rv y)
    have hw : rm s.sys.Aᵀ *ᵥ w = 0 := by
      unfold w; rw [Matrix.mulVec_smul,Matrix.mulVec_sub,hx,
        show rm s.sys.Aᵀ *ᵥ rv y = rv (cast z) from lift_eq a y hy,sub_self,smul_zero]
    have he : rv s.sys.b ⬝ᵥ w = 1/2 := by
      unfold w; rw [dotProduct_smul,smul_eq_mul]
      exact div_mul_cancel₀ _ ne
    let d : System s.sys.m := ⟨s.n+1,fun i => Fin.cases s.sys.b s.sys.Aᵀ i,
      Fin.cases (1/2) (fun _ => 0)⟩
    have fd : Fits d t := by
      refine ⟨hn,hm,?_,?_⟩
      · intro i j
        change Fin (s.n+1) at i
        cases i using Fin.cases with
        | zero => exact (size_rhs s j).trans (by unfold t; omega)
        | succ k => exact ca j k
      · intro i
        change Fin (s.n+1) at i
        cases i using Fin.cases
        · exact le_trans (by decide +kernel : rational (1/2) ≤ 5) ht
        · exact le_trans (by decide : rational 0 ≤ 5) ht
    have wd : rm d.A *ᵥ w = rv d.b := by
      funext i
      change Fin (s.n+1) at i
      cases i using Fin.cases with
      | zero => simpa [d,rm,rv,mulVec,dotProduct] using he
      | succ k => simpa [d,rm,rv,mulVec,dotProduct] using congrFun hw k
    obtain ⟨v,ve,vs⟩ := hp d fd ⟨w,wd⟩
    refine ⟨v,⟨?_,?_⟩,vs⟩
    · intro j
      have e : s.sys.Aᵀ j ⬝ᵥ v = 0 := congrFun ve j.succ
      rw [e]; decide
    · have e : s.sys.b ⬝ᵥ v = 1/2 := congrFun ve 0
      rw [e]; decide +kernel
  · refine ⟨y,⟨?_,hden⟩,hs⟩
    intro j
    have e : s.sys.Aᵀ j ⬝ᵥ y = (z j:ℚ) := congrFun hy j
    rw [e,Rat.den_intCast]

end ChapterOneCheck.LP.IntegerSystem
