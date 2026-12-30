/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.Optimizer

/-! Count separator calls on the actual branches of the optimizer. The count
does not charge arithmetic or bound the bit lengths of ellipsoid states. -/
namespace EllipsoidCut
open EncodingSize
variable {n : ℕ}

private def height (q : ℚ) := max q.num.natAbs.size q.den.size

private lemma step_height (q : ℚ) (N : ℕ) (p : Prop) [Decidable p] :
    height ((N:ℚ)*q + if p then 1 else 0) ≤ height q + N.size + 1 := by
  let z : ℤ := N * q.num + if p then (q.den : ℤ) else 0
  have hd : 0 < (q.den : ℤ) := by exact_mod_cast q.den_pos
  have he : (N:ℚ)*q + (if p then 1 else 0) = Rat.divInt z q.den := by
    rw [Rat.divInt_eq_div,Int.cast_natCast,eq_div_iff (by positivity)]
    by_cases hp : p <;> simp [z,hp] <;> rw [← Rat.den_mul_eq_num q] <;> ring
  have hn : (N * q.num.natAbs).size ≤ height q + N.size := by
    rw [Nat.size_le,pow_add,mul_comm N]
    exact Nat.mul_lt_mul_of_lt_of_lt
      (Nat.size_le.mp (le_max_left _ _)) (Nat.lt_size_self _)
  have ht : (if p then (q.den : ℤ) else 0).natAbs.size ≤ height q + N.size := by
    split <;> simp [height]
    omega
  have hz : z.natAbs.size ≤ height q + N.size + 1 := by
    have ha := Int.natAbs_add_le ((N:ℤ) * q.num) (if p then (q.den : ℤ) else 0)
    rw [Int.natAbs_mul,Int.natAbs_natCast] at ha
    rw [Nat.size_le] at hn ht ⊢
    rw [pow_succ]
    unfold z
    omega
  rw [he,height,Rat.num_divInt,Rat.den_divInt,if_neg hd.ne',Int.sign_eq_one_of_pos hd,
    one_mul,Int.natAbs_natCast]
  exact max_le ((Nat.size_le_size (Int.natAbs_ediv_le_natAbs _ _)).trans hz)
    ((Nat.size_le_size (Nat.div_le_self _ _)).trans (by unfold height; omega))

lemma scale_size (c : Vec n) (B H : ℕ) :
    (scale (denom c) B H).size ≤ rationalVector c + H + H + B + 2 := by
  rw [Nat.size_le,show rationalVector c + H + H + B + 2 =
      (rationalVector c + H + H + (B+1))+1 by omega,pow_succ,pow_add,pow_add,pow_add,pow_succ]
  have h : denom c * 2^H * 2^H * (2*2^B) ≤
      2^rationalVector c * 2^H * 2^H * (2^B*2) := by
    rw [mul_comm 2 (2^B)]
    gcongr
    exact denom_le _
  have hp : 1 < 2^rationalVector c * 2^H * 2^H * (2^B*2) := by
    have : 0 < 2^rationalVector c * 2^H * 2^H * 2^B := by positivity
    rw [← mul_assoc]
    omega
  unfold scale
  omega

def weightBits (n C B H : ℕ) := n * (2*(C + n*(C+H+H+B+2+1))+1)

theorem weights_size (c : Vec n) (B H k : ℕ) (hk : k ≤ n) :
    rationalVector (weights c (scale (denom c) B H) k) ≤ weightBits n (rationalVector c) B H := by
  let N := scale (denom c) B H
  have hh (j : Fin n) (t : ℕ) :
      height (weights c N t j) ≤ rationalVector c + t * (N.size+1) := by
    induction t with
    | zero =>
      have hs := Finset.single_le_sum (s := Finset.univ) (f := fun i => rational (c i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      dsimp only at hs
      rw [rational_eq] at hs
      simp only [height,weights,rationalVector_eq_sum]
      omega
    | succ t ih =>
      rw [weights,adjust,Nat.succ_mul]
      exact (step_height _ _ _).trans (by omega)
  unfold weightBits
  rw [rationalVector_eq_sum]
  apply le_trans (Finset.sum_le_sum (s := Finset.univ) (fun j _ => show
    rational (weights c N k j) ≤
      2*(rationalVector c + n*(rationalVector c+H+H+B+2+1))+1 from ?_))
  · simp [rationalVector_eq_sum]
  · have hx := (hh j k).trans (Nat.add_le_add_left
      (Nat.mul_le_mul hk (Nat.add_le_add_right (scale_size c B H) 1)) _)
    unfold height at hx
    rw [rational_eq]
    omega

def slideCounted (oracle : Vec n → FixedQuery.Action n) (c : Vec n) :
    ℕ → State n → Option (Vec n) × ℕ
  | 0, _ => (none,0)
  | k+1, E =>
    match oracle E.c with
    | .inside =>
      if c = 0 then (some E.c,1) else
        let r := slideCounted oracle c k (E.update (-c))
        (best c E.c r.1,r.2+1)
    | .cut a _ =>
      if a = 0 then (none,1) else
        let r := slideCounted oracle c k (E.update a)
        (r.1,r.2+1)
    | _ => (none,1)

theorem slideCounted_spec (oracle : Vec n → FixedQuery.Action n) (c : Vec n) (k : ℕ)
    (E : State n) :
    (slideCounted oracle c k E).1 = slide oracle c k E ∧
      (slideCounted oracle c k E).2 ≤ k := by
  induction k generalizing E with
  | zero => exact ⟨rfl,le_rfl⟩
  | succ k ih =>
    rw [slideCounted,slide]
    cases oracle E.c with
    | inside =>
      by_cases h : c = 0
      · simp [h]
      · simpa only [if_neg h, (ih (E.update (-c))).1, true_and, Nat.add_le_add_iff_right]
          using (ih (E.update (-c))).2
    | cut a d =>
      by_cases h : a = 0
      · simp [h]
      · simp [h,(ih (E.update a)).1,(ih (E.update a)).2]
    | _ => simp

def valueCounted (B b H : ℕ) (oracle : Vec n → FixedQuery.Action n) (c : Vec n) :
    Option ℚ × ℕ :=
  let D := valueBits H c
  let r := slideCounted oracle c (iterations n B (b + digits B D c)) (start n B)
  (r.1.bind (fun y => recover D (c ⬝ᵥ y) ((c ⬝ᵥ y) + margin D)), r.2)

lemma valueCounted_spec (B b H : ℕ) (oracle : Vec n → FixedQuery.Action n) (c : Vec n) :
    (valueCounted B b H oracle c).1 = valueFromSeparation B b H oracle c ∧
      (valueCounted B b H oracle c).2 ≤ iterations n B (b + digits B (valueBits H c) c) := by
  unfold valueCounted valueFromSeparation solveValue maximize
  exact ⟨congrArg (fun o : Option (Vec n) => o.bind _) (slideCounted_spec _ _ _ _).1,
    (slideCounted_spec _ _ _ _).2⟩

def optimizeCounted (B b H : ℕ) (oracle : Vec n → FixedQuery.Action n) (c : Vec n) :
    Option (Vec n × ℚ) × ℕ :=
  let N := scale (denom c) B H
  let scores := Vector.ofFn (fun i : Fin (n+1) =>
    valueCounted B b H oracle (weights c N i.val))
  (readScores N (fun i => (scores.get i).1), ∑ i, (scores.get i).2)

def callBound (n C B b H : ℕ) :=
  let W := weightBits n C B H
  (n+1) * iterations n B (b + (B + (2*(W+W)+3) + 2*(2*(W+H)+3) + 2))

theorem optimizeCounted_spec (B b H : ℕ) (oracle : Vec n → FixedQuery.Action n) (c : Vec n) :
    (optimizeCounted B b H oracle c).1 = optimize B b H oracle c ∧
    (optimizeCounted B b H oracle c).2 ≤ callBound n (rationalVector c) B b H := by
  simp only [optimizeCounted,optimize,Vector.get_ofFn,(valueCounted_spec B b H oracle _).1]
  refine ⟨trivial,?_⟩
  let W := weightBits n (rationalVector c) B H
  let t := iterations n B (b + (B + (2*(W+W)+3) + 2*(2*(W+H)+3) + 2))
  apply le_trans (b := ∑ _ : Fin (n+1), t)
  · apply Finset.sum_le_sum
    intro i _
    apply (valueCounted_spec _ _ _ _ _).2.trans
    unfold t digits valueBits normBits iterations
    have hw := weights_size c B H i.val (Nat.le_of_lt_succ i.isLt)
    unfold W
    gcongr
  · simp [callBound,t,W]

/-- Combine point correctness with the polynomial call count. -/
theorem optimize_with_query_bound (hn : 1 < n) {P : Set (V n)} {B b H : ℕ}
    (hP : P ⊆ ball 0 (2^B)) {z : V n} (hz : ball z ((2^b)⁻¹) ⊆ P)
    {m : ℕ} {v : Fin m → Vec n}
    (reprP : P = convexHull ℝ (Set.range fun i => FixedQuery.realVec (v i)))
    (width : ∀ i, rationalVector (v i) ≤ H)
    {oracle : Vec n → FixedQuery.Action n} (sep : ∀ q, FixedQuery.Separates P q (oracle q))
    (c : Vec n) :
    ∃ x : Vec n, (optimizeCounted B b H oracle c).1 = some (x, c ⬝ᵥ x) ∧
      FixedQuery.Optimizes P c (.vertex x) ∧
      (optimizeCounted B b H oracle c).2 ≤ callBound n (rationalVector c) B b H := by
  obtain ⟨x,hx,ho⟩ := optimize_spec hn hP hz reprP width sep c
  obtain ⟨he,hb⟩ := optimizeCounted_spec B b H oracle c
  exact ⟨x,he.trans hx,ho,hb⟩

end EllipsoidCut
