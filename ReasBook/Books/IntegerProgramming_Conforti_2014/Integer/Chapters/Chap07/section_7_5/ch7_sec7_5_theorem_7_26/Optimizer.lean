/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.ExactValue

/-! Recover a maximizing point using value queries with lexicographically
perturbed objectives. The common denominator of the original objective is
retained throughout, so the scale factor does not depend on earlier scores. -/
namespace EllipsoidCut
open EncodingSize
variable {n : ℕ}

def denom (v : Vec n) := ∏ i, (v i).den

lemma denom_pos (v : Vec n) : 0 < denom v :=
  Finset.prod_pos (fun i _ => (v i).den_pos)

lemma denom_le (v : Vec n) : denom v ≤ 2^(rationalVector v) := by
  rw [rationalVector_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
  intro i _
  apply (Nat.lt_size_self _).le.trans
  rw [rational_eq]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def clears (D : ℕ) (v : Vec n) : Prop := ∀ i, ∃ z : ℤ, (D:ℚ) * v i = z

lemma clears_self (v : Vec n) : clears (denom v) v := by
  intro i
  have h : (v i).den ∣ denom v := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  obtain ⟨m, hm⟩ := h
  refine ⟨m * (v i).num, ?_⟩
  rw [hm]
  push_cast
  rw [mul_comm ((v i).den : ℚ) (m : ℚ), mul_assoc, Rat.den_mul_eq_num]

lemma integral_score {D : ℕ} {c : Vec n} (h : clears D c) (x : Vec n) :
    ∃ z : ℤ, (D:ℚ) * (denom x:ℚ) * (c ⬝ᵥ x) = z := by
  choose u hu using h
  choose v hv using clears_self x
  refine ⟨∑ i, u i * v i, ?_⟩
  rw [dotProduct, Finset.mul_sum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Int.cast_mul,← hu,← hv]
  ring

lemma score_gap {D H : ℕ} {c x y : Vec n}
    (hD : 0 < D) (h : clears D c)
    (hx : rationalVector x ≤ H) (hy : rationalVector y ≤ H)
    (lt : c ⬝ᵥ x < c ⬝ᵥ y) :
    1 ≤ (D:ℚ) * 2^H * 2^H * (c ⬝ᵥ y - c ⬝ᵥ x) := by
  obtain ⟨a,ha⟩ := integral_score h x
  obtain ⟨b,hb⟩ := integral_score h y
  have hdx : 0 < (denom x:ℚ) := by exact_mod_cast denom_pos x
  have hdy : 0 < (denom y:ℚ) := by exact_mod_cast denom_pos y
  have eq : (D:ℚ) * denom x * denom y * (c ⬝ᵥ y - c ⬝ᵥ x) =
      ((b * denom x - a * denom y : ℤ):ℚ) := by
    push_cast
    rw [← ha, ← hb]
    ring
  have pos : 0 < ((b * denom x - a * denom y : ℤ):ℚ) := by
    rw [← eq]
    exact mul_pos (by positivity) (sub_pos.mpr lt)
  have h1 : 1 ≤ (b * denom x - a * denom y : ℤ) := by
    have ht : 0 < (b * denom x - a * denom y : ℤ) := by exact_mod_cast pos
    omega
  apply le_trans (b := ((b * denom x - a * denom y : ℤ):ℚ)) (by exact_mod_cast h1)
  rw [← eq]
  have ux : (denom x:ℚ) ≤ 2^H := by
    exact_mod_cast (denom_le x).trans (Nat.pow_le_pow_right (by decide) hx)
  have uy : (denom y:ℚ) ≤ 2^H := by
    exact_mod_cast (denom_le y).trans (Nat.pow_le_pow_right (by decide) hy)
  have := sub_pos.mpr lt
  gcongr

def scale (D B H : ℕ) := D * 2^H * 2^H * (2*2^B) + 1

def adjust (N i : ℕ) (c : Vec n) : Vec n :=
  fun j => N * c j + if j.val = i then 1 else 0

lemma clears_adjust {D : ℕ} {c : Vec n} (h : clears D c) (N i : ℕ) :
    clears D (adjust N i c) := by
  intro j
  obtain ⟨a,ha⟩ := h j
  refine ⟨N * a + if j.val = i then D else 0, ?_⟩
  by_cases hh : j.val = i <;> simp [adjust,hh,← ha] <;> ring

lemma adjust_score (N : ℕ) (i : Fin n) (c x : Vec n) :
    adjust N i.val c ⬝ᵥ x = N * (c ⬝ᵥ x) + x i := by
  simp [adjust,dotProduct,add_mul,Finset.sum_add_distrib,Finset.mul_sum,
    ite_mul,Fin.ext_iff.symm,mul_assoc]

lemma retains_max {D B H : ℕ} {c x y : Vec n} (i : Fin n)
    (hD : 0 < D) (hc : clears D c) (hx : rationalVector x ≤ H) (hy : rationalVector y ≤ H)
    (xb : x i ≤ 2^B) (yb : -(2^B) ≤ y i)
    (hm : adjust (scale D B H) i.val c ⬝ᵥ y ≤ adjust (scale D B H) i.val c ⬝ᵥ x) :
    c ⬝ᵥ y ≤ c ⬝ᵥ x := by
  by_contra! h
  have hg := score_gap hD hc hx hy h
  rw [adjust_score,adjust_score] at hm
  unfold scale at hm
  push_cast at hm
  have hmul := mul_le_mul_of_nonneg_right hg (show 0 ≤ 2*(2:ℚ)^B by positivity)
  linarith only [hm,h,hmul,xb,yb]

def weights (c : Vec n) (N : ℕ) : ℕ → Vec n
  | 0 => c
  | k+1 => adjust N k (weights c N k)

lemma clears_weights (c : Vec n) (N k : ℕ) :
    clears (denom c) (weights c N k) := by
  induction k with
  | zero => exact clears_self c
  | succ k ih => exact clears_adjust ih _ _

/-- Only the final objective needs a maximizing vertex in the proof.
Every earlier optimum value can be evaluated there. -/
lemma common_max {B H : ℕ} {c : Vec n} {m : ℕ} {v : Fin m → Vec n}
    (width : ∀ i, rationalVector (v i) ≤ H)
    (bound : ∀ i j, |v i j| ≤ (2:ℚ)^B)
    {i : Fin m}
    (hm : ∀ j, weights c (scale (denom c) B H) n ⬝ᵥ v j ≤
      weights c (scale (denom c) B H) n ⬝ᵥ v i)
    (k : ℕ) (hk : k ≤ n) (j : Fin m) :
    weights c (scale (denom c) B H) k ⬝ᵥ v j ≤
      weights c (scale (denom c) B H) k ⬝ᵥ v i := by
  induction hk using Nat.decreasingInduction with
  | self => exact hm j
  | of_succ k hk ih =>
    exact retains_max ⟨k,hk⟩ (denom_pos _) (clears_weights _ _ _) (width i) (width j)
      (abs_le.mp (bound i _)).2 (abs_le.mp (bound j _)).1 ih

lemma coord_bound {B : ℕ} {x : Vec n} (hx : FixedQuery.realVec x ∈ ball 0 (2^B)) (j : Fin n) :
    |x j| ≤ (2:ℚ)^B := by
  have h : FixedQuery.realVec x ⬝ᵥ FixedQuery.realVec x ≤ ((2:ℝ)^B)^2 := by
    simpa [ball] using hx
  have hm : ((x j:ℚ):ℝ)^2 ≤ ((2:ℝ)^B)^2 := by
    simp only [dotProduct,FixedQuery.realVec,← pow_two] at h
    exact (Finset.single_le_sum (f := fun i => ((x i:ℚ):ℝ)^2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)).trans h
  have hb : |((x j:ℚ):ℝ)| ≤ (2:ℝ)^B := le_of_sq_le_sq (by rwa [sq_abs]) (by positivity)
  exact_mod_cast hb

def readScores (N : ℕ) (s : Fin (n+1) → Option ℚ) : Option (Vec n × ℚ) :=
  if h : ∀ i, (s i).isSome then
    let val := fun i => (s i).get (h i)
    some (fun i : Fin n => val i.succ - N * val i.castSucc, val 0)
  else none

def optimize (B b H : ℕ) (oracle : Vec n → FixedQuery.Action n) (c : Vec n) :
    Option (Vec n × ℚ) :=
  let N := scale (denom c) B H
  let scores := Vector.ofFn (fun i : Fin (n+1) =>
    valueFromSeparation B b H oracle (weights c N i.val))
  readScores N (fun i => scores.get i)

lemma readScores_spec (N : ℕ) (c x : Vec n) :
    readScores N (fun i => some (weights c N i.val ⬝ᵥ x)) = some (x,c ⬝ᵥ x) := by
  simp only [readScores,Option.isSome_some,forall_const, dite_true,Option.get_some,
    Option.some.injEq,Prod.mk.injEq]
  refine ⟨?_,rfl⟩
  funext i
  simp only [Fin.val_succ,Fin.val_castSucc,weights,adjust_score,add_sub_cancel_left]

/-- Exact point and value from a separator, in the bounded full-dimensional
case with supplied size bounds. The vertex table appears only in the proof. -/
theorem optimize_spec (hn : 1 < n) {P : Set (V n)} {B b H : ℕ}
    (hP : P ⊆ ball 0 (2^B)) {z : V n} (hz : ball z ((2^b)⁻¹) ⊆ P)
    {m : ℕ} {v : Fin m → Vec n}
    (reprP : P = convexHull ℝ (Set.range fun i => FixedQuery.realVec (v i)))
    (width : ∀ i, rationalVector (v i) ≤ H)
    {oracle : Vec n → FixedQuery.Action n} (sep : ∀ q, FixedQuery.Separates P q (oracle q))
    (c : Vec n) :
    ∃ x : Vec n, optimize B b H oracle c = some (x, c ⬝ᵥ x) ∧
      FixedQuery.Optimizes P c (.vertex x) := by
  let N := scale (denom c) B H
  have mem : ∀ i, FixedQuery.realVec (v i) ∈ P := by
    intro i
    rw [reprP]
    exact subset_convexHull ℝ _ ⟨i,rfl⟩
  have ne : (Finset.univ : Finset (Fin m)).Nonempty := by
    by_contra h
    have he : (Set.range fun i => FixedQuery.realVec (v i)) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨i,_⟩
      exact h ⟨i,Finset.mem_univ i⟩
    have he' := hz (center_mem z _)
    rw [reprP,he,convexHull_empty] at he'
    exact he'
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => weights c N n ⬝ᵥ v j) ne
  have hcommon := common_max (c := c) (B := B) width
    (fun j => coord_bound (hP (mem j))) (i := i) (fun j => hi j (Finset.mem_univ _))
  have hopt (k : ℕ) (hk : k ≤ n) :
      IsGreatest ((fun x => FixedQuery.realVec (weights c N k) ⬝ᵥ x) '' P)
        ((weights c N k ⬝ᵥ v i : ℚ) : ℝ) := by
    let w := weights c N k
    refine ⟨⟨_,mem i,(FixedQuery.cast_dot _ _).symm⟩,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    change x ∈ {x | FixedQuery.realVec w ⬝ᵥ x ≤ ((w ⬝ᵥ v i : ℚ):ℝ)}
    rw [reprP] at hx
    refine convexHull_min ?_ ?_ hx
    · rintro _ ⟨j,rfl⟩
      change FixedQuery.realVec w ⬝ᵥ FixedQuery.realVec (v j) ≤ ((w ⬝ᵥ v i : ℚ):ℝ)
      rw [← FixedQuery.cast_dot]
      exact_mod_cast hcommon k hk j
    · intro x hx y hy a d ha hd had
      simp only [Set.mem_setOf_eq,dotProduct_add,dotProduct_smul,smul_eq_mul] at hx hy ⊢
      exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hd)).trans_eq (by rw [← add_mul,had,one_mul])
  have hv (j : Fin (n+1)) : valueFromSeparation B b H oracle (weights c N j.val) =
      some (weights c N j.val ⬝ᵥ v i) := by
    obtain ⟨r,hr,hr'⟩ := valueFromSeparation_spec hn hP hz reprP width sep (weights c N j.val)
    have he := hr'.unique (hopt j.val (Nat.le_of_lt_succ j.isLt))
    rw [hr,Rat.cast_injective he]
  refine ⟨v i,?_,mem i,?_⟩
  · simp only [optimize, Vector.get_ofFn]
    convert readScores_spec N c (v i) using 2
    funext j
    exact hv j
  · intro x hx
    rw [← FixedQuery.cast_dot]
    exact (hopt 0 (Nat.zero_le _)).2 (Set.mem_image_of_mem _ hx)

end EllipsoidCut
