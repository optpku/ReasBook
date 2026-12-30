/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_6.ch7_sec7_6_theorem_7_27.DualCost

namespace Weak727.Bits
open EllipsoidCut EllipsoidCut.Grid EncodingSize Matrix
variable {n : ℕ}

/-- Scan absolute values, paying for the argument and the copied maximum. -/
def peak : {n : ℕ} → Vec n → ℚ × ℕ
  | 0, _ => (0,2)
  | _+1, x =>
    let m := peak (vecTail x)
    let b := QueryBits.lt m.1 |x 0|
    let v := if b.1 then |x 0| else m.1
    (v,m.2 + rational (x 0) + b.2 + rational v)

def scan (n Q : ℕ) := 2 + n*(Q + QueryBits.bound (Q+Q) + Q)

lemma peak_spec {x : Vec n} {Q : ℕ} (hx : rationalVector x ≤ Q) (hQ : 2 ≤ Q) :
    (∀ i, |x i| ≤ (peak x).1) ∧
    (∀ m : ℚ, 0 ≤ m → (∀ i, |x i| ≤ m) → (peak x).1 ≤ m) ∧
    rational (peak x).1 ≤ Q ∧ (peak x).2 ≤ scan n Q := by
  induction n with
  | zero =>
    exact ⟨fun i => Fin.elim0 i,fun _ h _ => h,by rw [peak]; exact hQ,le_of_eq (by simp [scan,peak])⟩
  | succ n ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih ((tail_bits x).trans hx)
    let m := peak (vecTail x)
    have hx0 := (coord_bits x 0).trans hx
    have hxa : rational |x 0| ≤ Q := by
      rcases le_total 0 (x 0) with h|h
      · rw [abs_of_nonneg h]; exact hx0
      · rw [abs_of_nonpos h,Cell.neg_size]; exact hx0
    have hc := (QueryBits.lt_cost_le m.1 |x 0|).trans (QueryBits.bound_mono (Nat.add_le_add h₃ hxa))
    have hpeak : (peak x).1 = max |x 0| m.1 := by
      simp only [peak,QueryBits.lt_iff,m]
      split
      · exact (max_eq_left (by linarith)).symm
      · exact (max_eq_right (by linarith)).symm
    have hs : rational (peak x).1 ≤ Q := by
      rw [hpeak]
      rcases le_total |x 0| m.1 with h|h
      · rw [max_eq_right h]; exact h₃
      · rw [max_eq_left h]; exact hxa
    refine ⟨fun i => ?_,fun u hu h => ?_,hs,?_⟩
    · rw [hpeak]
      cases i using Fin.cases
      · exact le_max_left _ _
      · exact (h₁ _).trans (le_max_right _ _)
    · rw [hpeak]
      exact max_le (h 0) (h₂ u hu (fun i => h i.succ))
    · change m.2 + rational (x 0) + (QueryBits.lt m.1 |x 0|).2 + rational (peak x).1 ≤ _
      change m.2 ≤ scan n Q at h₄
      unfold scan at h₄ ⊢
      rw [Nat.succ_mul]
      omega

lemma peak_eq {x : Vec n} {Q : ℕ} (hn : 0 < n) (hx : rationalVector x ≤ Q) :
    (peak x).1 = maxAbs x := by
  obtain ⟨hub,⟨i,hi⟩⟩ := maxAbs_spec hn x
  obtain ⟨ha,hb,_⟩ := peak_spec (hx.trans (Nat.le_add_right Q 2)) (by omega)
  exact le_antisymm (hb _ ((abs_nonneg _).trans (hub i)) hub) (hi ▸ ha i)

def normalize (x : Vec n) : Vec n × ℕ :=
  let m := peak x
  let test := QueryBits.lt 0 m.1
  if test.1 then
    let v := Vector.ofFn (fun i => Cell.div (Cell.read (x i)) (Cell.read m.1))
    (fun i => (v.get i).val,m.2+test.2+∑ i, put (v.get i))
  else (fun _ => 1,m.2+test.2+n*3)

def scaleBits (Q : ℕ) := 2*(Q+(Q+2)+2)+3

def normalizeCost (n Q : ℕ) :=
  scan n (Q+2) + QueryBits.bound (2+(Q+2)) + n*(Cell.cap (scaleBits Q) + scaleBits Q)

lemma normalize_spec {x : Vec n} {Q : ℕ} (hn : 0 < n) (hx : rationalVector x ≤ Q) :
    (normalize x).1 = scaleNormal x ∧ rationalVector (normalize x).1 ≤ n*scaleBits Q ∧
    (normalize x).2 ≤ normalizeCost n Q := by
  obtain ⟨_,_,hm,hc⟩ := peak_spec (hx.trans (Nat.le_add_right Q 2)) (by omega)
  have ht := (QueryBits.lt_cost_le 0 (peak x).1).trans
    (QueryBits.bound_mono (Nat.add_le_add (show rational 0 ≤ 2 by decide) hm))
  have h (i : Fin n) : Cell.Safe (Cell.div (Cell.read (x i)) (Cell.read (peak x).1)) (scaleBits Q) :=
    (Cell.read_safe ((coord_bits x i).trans hx)).div (Cell.read_safe hm)
  simp only [normalize,scaleNormal,QueryBits.lt_iff,← peak_eq hn hx]
  split
  · refine ⟨?_,vec_le ?_,Nat.add_le_add (Nat.add_le_add hc ht) ?_⟩
    · ext i
      simp [Cell.read]
    · intro i
      simpa only [Vector.get_ofFn] using (h i).1
    · simpa only [Vector.get_ofFn,put,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        smul_eq_mul] using Finset.sum_le_sum (s := Finset.univ)
          (fun i _ => Nat.add_le_add (h i).2 (h i).1)
  · have h3 : 3 ≤ scaleBits Q := by unfold scaleBits; omega
    exact ⟨rfl,vec_le (fun _ => (show rational 1 ≤ 3 by decide).trans h3),
      Nat.add_le_add (Nat.add_le_add hc ht) (Nat.mul_le_mul_left _ (h3.trans (Nat.le_add_left _ _)))⟩

def dualQ (R : ℚ) (q : WeakSeparationQuery n) := querySize (n+1) 0 (dualCalls R q)

theorem dual_queries (hn : 0 < n) (R : ℚ) (o : OptOracle n) (q : WeakSeparationQuery n) :
    ∀ z ∈ (dualRun R o q).queries,
      (objQuery q (vecTail z)).encodingSize ≤ queryBound (dualQ R q) (rational q.delta) := by
  intro z hz
  have h := trace_spec (Nat.succ_lt_succ hn) (dualAction o q) 0 (dualCalls R q) 0 _
    (initial _ 0) (N := dualCalls R q) (by omega)
  exact Nat.add_le_add ((tail_bits z).trans (vec_le (h.2.centers z hz)))
    (tol_bits _ 32 (by decide))

def separateBilled (R : ℚ) (o : OptOracle n) (q : WeakSeparationQuery n) : Answer n :=
  let s := evaluate (dualProbe o q) 0 0 (dualCalls R q)
  let w := rationalVector (0 : Vec (n+1)) + s.2 + 1
  match s.1 with
  | none => (none,w)
  | some z =>
    let r := normalize (vecTail z)
    (some r.1,w+r.2)

def dualBudget (R : ℚ) (q : WeakSeparationQuery n) (p : Polynomial ℕ) :=
  let Q := dualQ R q
  let C := (n+1)*2
  let D := rational q.delta
  let H := p.eval (n + rational R + queryBound Q D)
  let Y := rationalVector q.point
  C + runCost (n+1) 0 (dualCalls R q) C (dualCost n Q D H Y) + 1 + normalizeCost n Q

theorem separate_billed {R : ℚ} (hn : 0 < n)
    {o : OptOracle n} {p : Polynomial ℕ}
    (hp : answerBound R WeakOptimizationQuery.encodingSize o p) (q : WeakSeparationQuery n) :
    (separateBilled R o q).1 = (separate R o q).1 ∧
    outputSize (separateBilled R o q).1 ≤ 1 + n*scaleBits (dualQ R q) ∧
    (separateBilled R o q).2 ≤ dualBudget R q p := by
  let hn' := Nat.succ_lt_succ hn
  let T := dualCalls R q
  let r := evaluate (dualProbe o q) 0 0 T
  have hzero : rationalVector (0 : Vec (n+1)) = (n+1)*2 := by
    simp only [rationalVector,Pi.zero_apply,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul]
    rfl
  obtain ⟨he,hs,hb⟩ := evaluate_spec hn' (dualProbe o q) 0 (B := 0) (T := T)
    hzero.le (dual_within hp q (dualQ R q))
  have ht := trace_spec hn' (dualAction o q) 0 T 0 _ (initial _ 0) (N := T) (by omega)
  simp only [dual_eq] at he
  have ha : r.1 = (dualRun R o q).answer := he.trans ht.1.symm
  have hw := Nat.add_le_add_right (Nat.add_le_add hzero.le hb) 1
  simp only [separateBilled,separate,← ha]
  change (match r.1 with
    | none => (none,rationalVector (0 : Vec (n+1)) + r.2 + 1)
    | some z => (some (normalize (vecTail z)).1,
        rationalVector (0 : Vec (n+1)) + r.2 + 1 + (normalize (vecTail z)).2)).1 =
      r.1.map (fun z => scaleNormal (vecTail z)) ∧ _
  cases e : r.1 with
  | none =>
    simp only [show evaluate (dualProbe o q) 0 0 (dualCalls R q) = r from rfl]
    exact ⟨rfl,Nat.le_add_right _ _,hw.trans (Nat.le_add_right _ _)⟩
  | some z =>
    simp only [show evaluate (dualProbe o q) 0 0 (dualCalls R q) = r from rfl]
    obtain ⟨heq,hsz,hc⟩ := normalize_spec hn ((tail_bits z).trans (hs z e))
    exact ⟨congrArg some heq,Nat.add_le_add_left hsz _,Nat.add_le_add hw hc⟩

end Weak727.Bits
