/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_5.ch1_sec1_5_2_remark_1_13.Many.Steps

namespace ColumnProgram
variable {m n : ℕ} {A : Tab m n} {b t w : ℕ}

lemma quotient (x d : ℤ) (hd : 0 < d) : |-(x/d)| ≤ |x|+1 := by
  rw [abs_neg]
  have e := Int.emod_add_mul_ediv x d
  have u := Int.emod_lt_of_pos x hd
  have l := Int.emod_nonneg x hd.ne'
  have hd' : 1 ≤ d := hd
  rcases le_total 0 (x/d) with h|h
  · rw [abs_of_nonneg h]
    nlinarith [le_abs_self x]
  · rw [abs_of_nonpos h]
    by_cases he : x/d = 0
    · rw [he]; linarith [abs_nonneg x]
    have he₁ : x/d + 1 ≤ 0 := by omega
    nlinarith [neg_le_abs x, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hd') he₁]

lemma bump {x y z : ℤ} (hx : |x| ≤ 2^t) (hy : |y| ≤ 2^b) (hz : |z| ≤ 2^t+1) :
    |x + z*y| ≤ 2^(t+(b+2)) := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,pow_add,pow_add (2:ℤ) b]
  have he : (1:ℤ) ≤ 2^b := one_le_pow₀ (by decide)
  have hf : (1:ℤ) ≤ 2^t := one_le_pow₀ (by decide)
  have hm := mul_le_mul hz hy (abs_nonneg _) (by positivity)
  nlinarith

def trim (A : Tab m n) (r : Fin m) (i j : Fin n) :=
  one A (.add i j (-(A r j / A r i)))

@[simp] lemma trim_at (A : Tab m n) (r i j) :
    (trim A r i j).out r j = A r j % A r i := by
  simp only [trim,one_out,add_at,if_true,neg_mul]
  rw [mul_comm]
  linarith [Int.emod_add_mul_ediv (A r j) (A r i)]

lemma trim_keep (A : Tab m n) (r i j s c) (h : c ≠ j) :
    (trim A r i j).out s c = A s c := by simp [trim,one_out,h]

lemma trim_small (h : Small A t) (r : Fin m) (i j : Fin n) (hd : 0 < A r i)
    (hc : (∀ s, |A s i| ≤ 2^b) ∨ |A r j| ≤ 2^b) :
    Small (trim A r i j).out (t+(b+2)) := by
  intro s c
  by_cases e : c = j
  · subst c
    simp only [trim,one_out,add_at,if_true]
    rcases hc with hc|hc
    · exact bump (h s j) (hc s) ((quotient _ _ hd).trans (by gcongr; apply h))
    · have hq := (quotient (A r j) _ hd).trans (add_le_add_left hc 1)
      rw [mul_comm]
      apply (abs_add_le _ _).trans
      rw [abs_mul,pow_add,pow_add (2:ℤ) b]
      have he : (1:ℤ) ≤ 2^b := one_le_pow₀ (by decide)
      have hf : (1:ℤ) ≤ 2^t := one_le_pow₀ (by decide)
      have hm := mul_le_mul (h s i) hq (abs_nonneg _) (by positivity)
      nlinarith [h s j]
  · rw [trim_keep _ _ _ _ _ _ e]
    exact h.mono (Nat.le_add_right _ _) s c

lemma trim_cost (h : Small A t) (hw : t ≤ w) (r : Fin m) (i j : Fin n) (hd : 0 < A r i) :
    (trim A r i j).cost ≤ charge m n (2*w+4) := by
  apply one_le h hw
  have he : (1:ℤ) ≤ 2^w := one_le_pow₀ (by decide)
  exact mag (b := w+1) ((quotient _ _ hd).trans (by rw [pow_succ]; linarith [h.mono hw r j]))

lemma swap_small (h : Small A t) (i j : Fin n) : Small (step A (.swap i j)) t :=
  fun r c => by rw [swap_at]; exact h _ _

lemma half {a d : ℤ} (hd : 0 < d) (ha : d ≤ a) :
    (a%d).natAbs.size + 1 ≤ a.natAbs.size := by
  have e := Int.emod_add_mul_ediv a d
  have h := Int.emod_lt_of_pos a hd
  have h' := Int.emod_nonneg a hd.ne'
  have hq : 1 ≤ a/d := by
    by_contra! hh
    nlinarith
  have hs : 2*(a%d) < a := by nlinarith
  have hnat : 2*(a%d).natAbs < a.natAbs := by omega
  have hl := Nat.lt_size_self a.natAbs
  cases he : a.natAbs.size with
  | zero => rw [he,pow_zero] at hl; omega
  | succ k =>
    rw [he,pow_succ] at hl
    exact Nat.succ_le_succ (Nat.size_le.mpr (by omega))

/-- The first quotient may be large. The initial pivot column is still
untouched. All subsequent dividends are at most the first pivot. -/
def pair (r : Fin m) (i j : Fin n) : ℕ → Tab m n → Trace m n
  | 0,A => stop A
  | k+1,A =>
    let p := trim A r i j
    if p.out r j = 0 then p else
      let q := one p.out (.swap i j)
      join p (join q (pair r i j k q.out))

structure Local (i j : Fin n) (A B : Tab m n) : Prop where
  keep : ∀ s c, c ≠ i → c ≠ j → B s c = A s c
  zero : ∀ s, A s i = 0 → A s j = 0 → B s i = 0 ∧ B s j = 0

theorem pair_spec (r : Fin m) (i j : Fin n) (ij : i.val < j.val)
    (f : ℕ) (hd : 0 < A r i) (h : Small A t)
    (hc : |A r i| ≤ 2^b) (hfirst : (∀ s, |A s i| ≤ 2^b) ∨ |A r j| ≤ 2^b)
    (hf : (A r i).natAbs.size + (A r j % A r i).natAbs.size < f)
    (hw : t+f*(b+2) ≤ w) :
    let z := pair r i j f A
    Runs A (j.val+1) z ∧ Local i j A z.out ∧ 0 < z.out r i ∧ z.out r j = 0 ∧
    Small z.out (t+f*(b+2)) ∧ z.cost ≤ f*(2*charge m n (2*w+4)) := by
  induction f generalizing A t with
  | zero => omega
  | succ f ih =>
    have ne : i ≠ j := Fin.ne_of_val_ne ij.ne
    let p := trim A r i j
    have hp : Runs A (j.val+1) p := single _ (o := .add i j _)
      ⟨by omega,by omega,ne⟩
    have hp0 : p.out r i = A r i := trim_keep _ _ _ _ _ _ ne
    have hp1 : p.out r j = A r j % A r i := trim_at ..
    have hpz (s) (hi : A s i = 0) (hj : A s j = 0) : p.out s i = 0 ∧ p.out s j = 0 := by
      simp [p,trim,one_out,ne,hi,hj]
    have hps := trim_small h r i j hd hfirst
    rw [Nat.succ_mul] at hw
    have ht : t+(b+2) ≤ w := by omega
    have hpc := trim_cost h (show t ≤ w by omega) r i j hd
    rw [pair]
    split
    next hz =>
      refine ⟨hp,⟨fun s c _ e => trim_keep _ _ _ _ _ _ e,hpz⟩,by rw [hp0]; exact hd,hz,
        hps.mono (by rw [Nat.succ_mul]; omega),?_⟩
      rw [Nat.succ_mul]; omega
    next hz =>
      let q := one p.out (.swap i j)
      have hq : Runs p.out (j.val+1) q := single _ (o := .swap i j) ⟨by omega,by omega,ne⟩
      have hqc : q.cost ≤ charge m n (2*w+4) := one_le hps ht (o := .swap i j) (Nat.zero_le _)
      have hqi : q.out r i = A r j % A r i := by simp [q,one_out,hp1]
      have hqj : q.out r j = A r i := by simp [q,one_out,hp0]
      have hrem : 0 < A r j % A r i := by
        rw [trim_at] at hz
        have := Int.emod_nonneg (A r j) hd.ne'
        omega
      have hr := Int.emod_lt_of_pos (A r j) hd
      have hi : |q.out r i| ≤ 2^b := by rw [hqi,abs_of_pos hrem]; exact hr.le.trans ((le_abs_self _).trans hc)
      have hj : |q.out r j| ≤ 2^b := by rwa [hqj]
      have hfs : (q.out r i).natAbs.size + (q.out r j % q.out r i).natAbs.size < f := by
        rw [hqi,hqj]
        have := half hrem hr.le
        omega
      obtain ⟨hrec,hl,hpos,hzero,hs,hcost⟩ := ih (A := q.out) (by rwa [hqi])
        (swap_small hps i j) hi (.inr hj) hfs (by omega)
      refine ⟨hp.join (hq.join hrec),⟨?_,?_⟩,hpos,hzero,hs.mono (by rw [Nat.succ_mul]; omega),?_⟩
      · intro s c e g
        exact (hl.keep s c e g).trans (by simp [q,one_out,Equiv.swap_apply_of_ne_of_ne e g,p,trim,g])
      · intro s he hg
        obtain ⟨ei,ej⟩ := hpz s he hg
        exact hl.zero s (by simp [q,one_out,ej]) (by simp [q,one_out,ei])
      · change p.cost + (q.cost + (pair r i j f q.out).cost) ≤ _
        rw [Nat.succ_mul]
        change p.cost ≤ _ at hpc
        omega

end ColumnProgram
