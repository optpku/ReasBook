/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20
import Mathlib.Data.Nat.Log

/-! Group cutting patterns by their entries and unused width. The distance
to both ends of a coordinate interval controls reflection in that box. -/
namespace CuttingStockProblem.Cells820

abbrev Key := ℕ × ℕ
abbrev Tag := Key × ℕ × ℕ

def key (d x : ℕ) : Key :=
  let k := ((x+d)/d).log2
  (k, (x+d)/2^k)

def span (a : Key) := 2^a.1
def lo (d : ℕ) (a : Key) := a.2 * span a - d
def hi (d : ℕ) (a : Key) := lo d a + (span a - 1)
def tag (d x : ℕ) : Tag :=
  let a := key d x
  (a, (x - lo d a + 1).log2, (hi d a - x + 1).log2)

variable {d x y : ℕ}

lemma indices (hd : 0 < d) (x : ℕ) :
    d ≤ (key d x).2 ∧ (key d x).2 < 2*d := by
  let k := ((x+d)/d).log2
  have hp : 0 < (x+d)/d := Nat.div_pos (by omega) hd
  obtain ⟨h₁,h₂⟩ := (Nat.log2_eq_iff hp.ne').mp (rfl : ((x+d)/d).log2 = k)
  rw [Nat.le_div_iff_mul_le hd] at h₁
  rw [Nat.div_lt_iff_lt_mul hd, pow_succ] at h₂
  change d ≤ (x+d)/2^k ∧ (x+d)/2^k < 2*d
  rw [Nat.le_div_iff_mul_le (by positivity), Nat.div_lt_iff_lt_mul (by positivity)]
  constructor
  · rwa [Nat.mul_comm]
  · convert h₂ using 1
    ring

lemma range_key (hd : 0 < d) (x : ℕ) :
    lo d (key d x) ≤ x ∧ x ≤ hi d (key d x) ∧
    d * (span (key d x) - 1) ≤ lo d (key d x) := by
  let a := key d x
  have hp : 0 < span a := by unfold span; positivity
  have hs : d * span a ≤ a.2 * span a := Nat.mul_le_mul_right _ (indices hd x).1
  have hz : d ≤ d * span a := Nat.le_mul_of_pos_right _ hp
  have he : a.2 = (x+d)/span a := rfl
  have ha := (Nat.le_div_iff_mul_le hp).mp he.le
  have hb := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_of_le he.ge)
  rw [Nat.succ_mul] at hb
  change lo d a ≤ x ∧ x ≤ hi d a ∧ d * (span a - 1) ≤ lo d a
  unfold hi lo
  rw [Nat.mul_sub, Nat.mul_one]
  omega

lemma key_of_interval (hd : 0 < d) (hx : lo d (key d x) ≤ y)
    (hy : y ≤ hi d (key d x)) : key d y = key d x := by
  let a := key d x
  have hp : 0 < span a := by unfold span; positivity
  have hj : d ≤ a.2 ∧ a.2 < 2*d := indices hd x
  have hz : d ≤ a.2 * span a := hj.1.trans (Nat.le_mul_of_pos_right _ hp)
  change a.2 * span a - d ≤ y at hx
  change y ≤ a.2 * span a - d + (span a - 1) at hy
  have ha : a.2 * span a ≤ y+d := by omega
  have hb : y+d < (a.2+1)*span a := by rw [Nat.succ_mul]; omega
  have hq : 0 < (y+d)/d := Nat.div_pos (by omega) hd
  have hk : ((y+d)/d).log2 = a.1 := by
    rw [Nat.log2_eq_iff hq.ne', Nat.le_div_iff_mul_le hd, Nat.div_lt_iff_lt_mul hd,
      pow_succ]
    constructor
    · rw [Nat.mul_comm]
      exact (Nat.mul_le_mul_right _ hj.1).trans ha
    · have h := hb.trans_le (Nat.mul_le_mul_right (span a) hj.2)
      change y+d < span a * 2 * d
      convert h using 1
      ring
  unfold key at ⊢
  simp only [hk]
  exact Prod.ext rfl (Nat.div_eq_of_lt_le ha hb)

lemma twice_of_log {a b : ℕ} (h : (a+1).log2 = (b+1).log2) : b ≤ 2*a := by
  have ht := Nat.lt_log2_self (n := b+1)
  rw [← h, pow_succ] at ht
  have := Nat.log2_self_le (n := a+1) (by omega)
  omega

lemma reflect (hd : 0 < d) (he : tag d x = tag d y) :
    y ≤ 2*x ∧ key d (2*x-y) = key d x := by
  simp only [tag, Prod.mk.injEq] at he
  obtain ⟨hk,hl,hu⟩ := he
  have hx := range_key hd x
  have hy := range_key hd y
  rw [← hk] at hl hu hy
  have ha := twice_of_log hl
  have hb := twice_of_log hu
  exact ⟨by omega, key_of_interval hd (by omega) (by omega)⟩

variable {m : ℕ} (p : CuttingStockProblem m)

abbrev Axis (m : ℕ) := Option (Fin m)
def rate : Axis m → ℕ
  | none => 1
  | some i => p.width i

def vec (s : p.Roll) : Axis m → ℕ
  | none => p.stockWidth - ∑ i, p.width i * s.val i
  | some i => s.val i

theorem balance (s : p.Roll) :
    ∑ i, rate p i * vec p s i = p.stockWidth := by
  rw [Fintype.sum_option]
  simp only [rate, vec, one_mul]
  exact Nat.sub_add_cancel ((mem_cutting_patterns_iff _ _ _).mp s.property)

theorem realize (v : Axis m → ℕ) (h : ∑ i, rate p i * v i = p.stockWidth) :
    ∃ s : p.Roll, vec p s = v := by
  rw [Fintype.sum_option] at h
  simp only [rate, one_mul] at h
  have hv : (fun i => v (some i)) ∈ cutting_patterns p.stockWidth p.width := by
    rw [mem_cutting_patterns_iff]
    exact (Nat.le_add_left _ _).trans_eq h
  refine ⟨⟨_,hv⟩, ?_⟩
  funext i
  cases i with
  | some i => rfl
  | none => simp only [vec]; omega

def group (s : p.Roll) (i : Axis m) := key (m+2) (vec p s i)
def label (s : p.Roll) (i : Axis m) := tag (m+2) (vec p s i)

theorem mirror {s t : p.Roll} (h : label p s = label p t) :
    ∃ r : p.Roll, group p t = group p s ∧ group p r = group p s ∧
      ∀ i, vec p t i + vec p r i = 2 * vec p s i := by
  let v := fun i => 2 * vec p s i - vec p t i
  have hh (i : Axis m) := reflect (d := m+2) (by omega)
    (x := vec p s i) (y := vec p t i) (congrFun h i)
  have he (i : Axis m) : vec p t i + v i = 2 * vec p s i :=
    Nat.add_sub_of_le (hh i).1
  have eq : (∑ i, rate p i * vec p t i) + (∑ i, rate p i * v i) =
      2 * ∑ i, rate p i * vec p s i := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Nat.mul_add,he]
    ring
  rw [balance, balance] at eq
  obtain ⟨r,hr⟩ := realize p v (by omega)
  refine ⟨r,funext fun i => congrArg Prod.fst (congrFun h.symm i),?_,?_⟩
  · unfold group
    rw [hr]
    exact funext fun i => (hh i).2
  · rw [hr]
    exact he

/-- One pattern per label. The exhaustive list implements this selection
for verification. The size bound below concerns the selected set. -/
def anchors : Finset p.Roll :=
  p.rolls.toFinset.filter fun s =>
    p.rolls.find? (fun t => decide (label p t = label p s)) = some s

theorem anchor_of_unique (s : p.Roll)
    (h : ∀ t : p.Roll, label p s = label p t → t = s) : s ∈ anchors p := by
  simp only [anchors, Finset.mem_filter, List.mem_toFinset, p.mem_rolls, true_and]
  cases he : p.rolls.find? (fun t => decide (label p t = label p s)) with
  | none =>
    have hn := List.find?_eq_none.mp he s (p.mem_rolls s)
    simp at hn
  | some t =>
    have hh := List.find?_some he
    exact congrArg some (h t (of_decide_eq_true hh).symm)

lemma label_injective : Set.InjOn (label p) (anchors p : Set p.Roll) := by
  intro s hs t ht he
  have a := (Finset.mem_filter.mp hs).2
  have b := (Finset.mem_filter.mp ht).2
  rw [he] at a
  exact Option.some.inj (a.symm.trans b)

lemma log_le {b n : ℕ} (h : n ≤ 2^b) : n.log2 ≤ b := by
  by_cases hn : n = 0
  · simp [hn]
  exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp ((Nat.log2_self_le hn).trans h)

abbrev SmallTag (m L : ℕ) := (Fin (L+1) × Fin (2*(m+2))) × Fin (L+1) × Fin (L+1)

def widen (a : SmallTag m p.fieldBits) : Tag :=
  ((a.1.1.val, a.1.2.val), a.2.1.val, a.2.2.val)

lemma bounded_label (s : p.Roll) (i : Axis m) :
    ∃ a : SmallTag m p.fieldBits, widen p a = label p s i := by
  let z := vec p s i
  let d := m+2
  have hd : 0 < d := by unfold d; omega
  have hz : z ≤ p.largestEntry := by
    cases i with
    | some i => exact p.roll_le s i
    | none => exact (Nat.sub_le _ _).trans (le_max_left _ _)
  have hk : (key d z).1 ≤ p.fieldBits := by
    apply log_le
    change (z+d)/d ≤ 2^p.fieldBits
    rw [Nat.add_div_right _ hd]
    have := Nat.div_le_self z d
    have h := p.field_fits
    omega
  have hu : span (key d z) ≤ 2^p.fieldBits :=
    Nat.pow_le_pow_right (by decide) hk
  obtain ⟨hl,hr,_⟩ := range_key hd z
  have hpos : 0 < 2^p.fieldBits := by positivity
  unfold hi at hr
  refine ⟨((⟨_,Nat.lt_succ_of_le hk⟩,⟨_,(indices hd z).2⟩),
      ⟨_,Nat.lt_succ_of_le (log_le (b := p.fieldBits)
        (n := z - lo d (key d z) + 1) (by omega))⟩,
      ⟨_,Nat.lt_succ_of_le (log_le (b := p.fieldBits)
        (n := hi d (key d z) - z + 1) (by unfold hi; omega))⟩),rfl⟩

theorem anchors_card :
    (anchors p).card ≤ ((p.fieldBits+1) * (2*(m+2)) *
      ((p.fieldBits+1) * (p.fieldBits+1)))^(m+1) := by
  classical
  let T := Axis m → SmallTag m p.fieldBits
  let f : T → Axis m → Tag := fun t i => widen p (t i)
  have h : Set.MapsTo (label p) (anchors p : Set p.Roll)
      (↑(Finset.univ.image f) : Set (Axis m → Tag)) := by
    intro s _
    choose a ha using bounded_label p s
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,funext ha⟩
  have H := (Finset.card_le_card_of_injOn _ h (label_injective p)).trans Finset.card_image_le
  simpa [T, Axis, SmallTag] using H

end CuttingStockProblem.Cells820
