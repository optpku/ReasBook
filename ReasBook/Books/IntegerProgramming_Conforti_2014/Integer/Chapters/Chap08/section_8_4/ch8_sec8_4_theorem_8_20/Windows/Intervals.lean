/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Charges

/-! Invert one dyadic label, including the labels that are empty.
Clip to the physical stock width before constructing an integer system. -/
namespace CuttingStockProblem.Cells820.Windows

def lower (d W : ℕ) (a : Tag) : ℕ :=
  let h := hi d a.1
  if d ≤ a.1.2 ∧ a.1.2 < 2*d ∧ 2^a.2.2 ≤ h+1 then
    min (W+1) (max (lo d a.1 + 2^a.2.1 - 1) (h+2-2^(a.2.2+1)))
  else W+1

def upper (d W : ℕ) (a : Tag) : ℕ :=
  min W (min (lo d a.1 + 2^(a.2.1+1) - 2) (hi d a.1 + 1 - 2^a.2.2))

lemma key_inverse {x d : ℕ} {a : Key} (hd : 0 < d) (hj : d ≤ a.2) (hb : a.2 < 2*d)
    (h₁ : lo d a ≤ x) (h₂ : x ≤ hi d a) : key d x = a := by
  have hp : 0 < span a := by unfold span; positivity
  have hz := hj.trans (Nat.le_mul_of_pos_right a.2 hp)
  unfold hi lo at h₂
  unfold lo at h₁
  have ha : a.2 * span a ≤ x+d := by omega
  have hh : x+d < (a.2+1)*span a := by rw [Nat.succ_mul]; omega
  have hq : 0 < (x+d)/d := Nat.div_pos (by omega) hd
  have hk : ((x+d)/d).log2 = a.1 := by
    rw [Nat.log2_eq_iff hq.ne', Nat.le_div_iff_mul_le hd, Nat.div_lt_iff_lt_mul hd,pow_succ]
    constructor
    · rw [Nat.mul_comm]; exact (Nat.mul_le_mul_right _ hj).trans ha
    · have h := hh.trans_le (Nat.mul_le_mul_right (span a) hb)
      change x+d < span a * 2 * d
      convert h using 1
      ring
  simp only [key,hk]
  exact Prod.ext rfl (Nat.div_eq_of_lt_le ha hh)

/-- Empty ranges have the lower endpoint strictly above the upper one.
No truncation at zero can turn an impossible right distance into a solution. -/
theorem interval_iff {d : ℕ} (hd : 0 < d) (W x : ℕ) (a : Tag) :
    lower d W a ≤ x ∧ x ≤ upper d W a ↔ x ≤ W ∧ tag d x = a := by
  rcases a with ⟨a,l,r⟩
  have h₁ := Nat.two_pow_pos l
  have h₂ := Nat.two_pow_pos r
  have hl := Nat.log2_eq_iff (n := x-lo d a+1) (k := l) (by omega)
  have hr := Nat.log2_eq_iff (n := hi d a-x+1) (k := r) (by omega)
  rw [pow_succ] at hl hr
  simp only [lower,upper,pow_succ]
  constructor
  · rintro ⟨h,h'⟩
    split at h
    · rename_i hh
      have hk := key_inverse (x:=x) hd hh.1 hh.2.1 (by omega) (by omega)
      refine ⟨by omega,?_⟩
      simp only [tag,hk,Prod.mk.injEq]
      exact ⟨trivial,hl.mpr (by omega),hr.mpr (by omega)⟩
    · omega
  · rintro ⟨h,h'⟩
    simp only [tag,Prod.mk.injEq] at h'
    obtain ⟨hk,hl',hr'⟩ := h'
    have hx := range_key hd x
    have hj := indices hd x
    rw [hk] at hx hj hl' hr'
    have ha := hl.mp hl'
    have hb := hr.mp hr'
    split <;> omega

variable {m : ℕ} (p : CuttingStockProblem m)

abbrev Window := Axis m → SmallTag m p.fieldBits
def target (a : Window p) (i : Axis m) := widen p (a i)

lemma coord_bound (s : p.Roll) (i : Axis m) : vec p s i ≤ p.stockWidth := by
  have hh : 0 < rate p i := by
    cases i with
    | none => exact Nat.one_pos
    | some j => exact p.width_pos j
  exact (Nat.le_mul_of_pos_left _ hh).trans
    ((Finset.single_le_sum (f := fun j => rate p j * vec p s j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq (balance p s))

end CuttingStockProblem.Cells820.Windows
