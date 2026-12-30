/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_7.ch1_sec1_7_exercise_1_11
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_7.ch1_sec1_7_exercise_1_9.LinearSystem
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_8.ch3_sec3_8_theorem_3_22

/-! Small witnesses for rational inequalities. At a point maximizing
the number of tight rows, solving just those equations suffices. Otherwise
the segment toward a violating solution would hit another row first.
Use Exercise 1.9 on the resulting rational equations. -/
namespace ChapterOneCheck.LP
open Matrix EncodingSize Finset Polynomial

variable {m n : ℕ}

private lemma active (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (feas : ∃ x, A *ᵥ x ≤ b) :
    ∃ x, A *ᵥ x ≤ b ∧ ∀ y, (∀ i, (A *ᵥ x) i = b i → (A *ᵥ y) i = b i) → A *ᵥ y ≤ b := by
  classical
  let tight (x : Fin n → ℝ) := univ.filter fun i => (A *ᵥ x) i = b i
  let p (k : ℕ) := ∃ x, A *ᵥ x ≤ b ∧ (tight x).card = k
  have hex : ∃ k, p k := by
    obtain ⟨x,hx⟩ := feas
    exact ⟨_,x,hx,rfl⟩
  have hbd : ∀ k, p k → k ≤ m := by
    rintro _ ⟨x,_,rfl⟩
    simpa using (Finset.card_le_univ (tight x))
  obtain ⟨u,hu⟩ := hex
  obtain ⟨x,hx,he⟩ := Nat.findGreatest_spec (P := p) (hbd u hu) hu
  refine ⟨x,hx,?_⟩
  intro y hy
  by_contra! h
  change ¬ (∀ i, (A *ᵥ y) i ≤ b i) at h
  push Not at h
  obtain ⟨j,hj⟩ := h
  let F := univ.filter fun i => b i < (A *ᵥ y) i
  let ratio (i : Fin m) := (b i - (A *ᵥ x) i)/((A *ᵥ y) i - (A *ᵥ x) i)
  obtain ⟨k,hk,hmin⟩ := F.exists_min_image ratio ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have hk' : b k < (A *ᵥ y) k := (mem_filter.mp hk).2
  have hd : 0 < (A *ᵥ y) k - (A *ᵥ x) k := sub_pos.mpr ((hx k).trans_lt hk')
  let t := ratio k
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hx k)) hd.le
  have ht' : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  let z := (1-t) • x + t • y
  have hz (i : Fin m) : (A *ᵥ z) i =
      (1-t)*(A *ᵥ x) i + t*(A *ᵥ y) i := by
    simp [z, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hf : A *ᵥ z ≤ b := by
    intro i
    rw [hz]
    by_cases hi : b i < (A *ᵥ y) i
    · have hd' := sub_pos.mpr ((hx i).trans_lt hi)
      have ht'' : t ≤ ratio i := hmin i (mem_filter.mpr ⟨mem_univ i,hi⟩)
      linarith [(le_div_iff₀ hd').mp ht'']
    · nlinarith [mul_le_mul_of_nonneg_left (hx i) (sub_nonneg.mpr ht'),
        mul_le_mul_of_nonneg_left (le_of_not_gt hi) ht]
  have hsub : tight x ⊂ tight z := by
    constructor
    · intro i hi
      have e := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _,by rw [hz,hy i e,e]; ring⟩
    · intro hs
      have hkz : k ∈ tight z := by
        have et : t*((A *ᵥ y) k - (A *ᵥ x) k) = b k - (A *ᵥ x) k :=
          div_mul_cancel₀ _ hd.ne'
        exact mem_filter.mpr ⟨mem_univ _,by rw [hz]; linarith⟩
      exact hk'.ne (hy k (mem_filter.mp (hs hkz)).2).symm
  have hp : p (tight z).card := ⟨z,hf,rfl⟩
  exact (card_lt_card hsub).not_ge (he.symm ▸ Nat.le_findGreatest (P := p) (hbd _ hp) hp)

structure Pack where
  n : ℕ
  sys : System n

def rv (v : Fin n → ℚ) : Fin n → ℝ := fun i => (v i : ℝ)

noncomputable def rm (A : Matrix (Fin m) (Fin n) ℚ) := A.map (Rat.castHom ℝ)

def Feas (s : Pack) : Prop := ∃ x, rm s.sys.A *ᵥ x ≤ rv s.sys.b

/-- The header below is used internally to bound constructed tables.
External data sizes are measured separately with binary dimensions. -/
def extent (s : Pack) := s.n + s.sys.bitsOf + 1

lemma size_cols (s : Pack) : s.n ≤ extent s := by unfold extent; omega
lemma size_rows (s : Pack) : s.sys.m ≤ extent s := by
  have := dimension s.sys.b
  unfold extent System.bitsOf
  omega

lemma size_entry (s : Pack) (i j) : rational (s.sys.A i j) ≤ extent s :=
  (entry _ _).trans ((row _ _).trans (by unfold extent System.bitsOf; omega))
lemma size_rhs (s : Pack) (i) : rational (s.sys.b i) ≤ extent s :=
  (entry _ _).trans (by unfold extent System.bitsOf; omega)

lemma matrix_bound (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    {t : ℕ} (ha : ∀ i j, rational (A i j) ≤ t) (hb : ∀ i, rational (b i) ≤ t) :
    rational_linear_system_encoding_size A b ≤ m*(n*t)+m*t := by
  apply Nat.add_le_add
  · calc
      _ ≤ ∑ _ : Fin m, ∑ _ : Fin n, t := by
        apply Finset.sum_le_sum
        intro i _
        exact sum_le_sum fun j _ => ha i j
      _ = _ := by simp
  · calc
      _ ≤ ∑ _ : Fin m, t := sum_le_sum fun i _ => hb i
      _ = _ := by simp

lemma qc (s : System n) (x : Fin n → ℚ) :
    s.A *ᵥ x ≤ s.b ↔ rm s.A *ᵥ rv x ≤ rv s.b := by
  have h : rm s.A *ᵥ rv x = rv (s.A *ᵥ x) := by
    funext i
    exact (RingHom.map_mulVec (Rat.castHom ℝ) s.A x i).symm
  rw [h]
  simp only [Pi.le_def,rv,Rat.cast_le]

lemma poly_mono (p : Polynomial ℕ) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q h k =>
    intro u v e
    simpa using add_le_add (h e) (k e)
  | monomial n a =>
    intro u v h
    simp only [eval_monomial]
    gcongr

/-- The polynomial is uniform over all finite rational systems, including
systems with no equations. One dummy zero equation avoids imposing any
hypothesis on the input dimensions. -/
theorem small_point :
    ∃ p : Polynomial ℕ, ∀ s : Pack, Feas s →
      ∃ x, s.sys.A *ᵥ x ≤ s.sys.b ∧ rationalVector x ≤ p.eval (extent s) := by
  obtain ⟨p,hp⟩ := rational_linear_system_has_small_rational_solution
  refine ⟨p.comp ((X+1)*(X*(X+2))+(X+1)*(X+2)),?_⟩
  intro s hf
  classical
  obtain ⟨z,hz,hh⟩ := active (rm s.sys.A) (rv s.sys.b) hf
  let T (i : Fin s.sys.m) := (rm s.sys.A *ᵥ z) i = rv s.sys.b i
  let M : Matrix (Fin (s.sys.m+1)) (Fin s.n) ℚ :=
    fun i => Fin.cases 0 (fun j => if T j then s.sys.A j else 0) i
  let c : Fin (s.sys.m+1) → ℚ :=
    Fin.cases 0 (fun j => if T j then s.sys.b j else 0)
  have eq : rm M *ᵥ z = rv c := by
    funext i
    cases i using Fin.cases with
    | zero => simp [M,c,rm,rv,mulVec,dotProduct]
    | succ j =>
      by_cases h : T j
      · have he := h
        unfold T at he
        simpa [M,c,rm,rv,mulVec,dotProduct,h] using he
      · simp [M,c,rm,rv,mulVec,dotProduct,h]
  obtain ⟨x,hx,hs⟩ := hp _ _ M c (.inr (Nat.succ_pos _)) ⟨z,eq⟩
  refine ⟨x, (qc _ _).mpr (hh _ ?_), hs.trans ?_⟩
  · intro i hi
    have ht : T i := hi
    have e : (rm M *ᵥ rv x) i.succ = rv c i.succ :=
      (RingHom.map_mulVec (Rat.castHom ℝ) M x i.succ).symm.trans
        (by simp [hx,rv])
    simpa [M,c,rm,rv,mulVec,dotProduct,ht] using e
  · rw [eval_comp]
    apply poly_mono
    simp only [eval_add,eval_mul,eval_X,eval_one,eval_ofNat]
    refine (matrix_bound M c (t := extent s+2) ?_ ?_).trans ?_
    · intro i j
      cases i using Fin.cases with
      | zero => norm_num [M, rational]
      | succ i =>
        by_cases h : T i
        · simpa [M,h] using (size_entry s i j).trans (Nat.le_add_right _ 2)
        · norm_num [M,h,rational]
    · intro i
      cases i using Fin.cases with
      | zero => norm_num [c,rational]
      | succ i =>
        by_cases h : T i
        · simpa [c,h] using (size_rhs s i).trans (Nat.le_add_right _ 2)
        · norm_num [c,h,rational]
    · have := size_cols s
      have := size_rows s
      gcongr

end ChapterOneCheck.LP
