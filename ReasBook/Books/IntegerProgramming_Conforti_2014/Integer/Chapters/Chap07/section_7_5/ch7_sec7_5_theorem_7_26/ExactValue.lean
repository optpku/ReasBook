/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.Cutoff

/-! Recover a rational value from a short closed interval by successive
integer parts and reciprocals. Bounds here count recursion depth. -/
namespace EllipsoidCut

def interval : ℕ → ℚ → ℚ → Option (ℤ × ℤ)
  | 0, _, _ => none
  | f+1, l, r =>
    let a := ⌈l⌉
    if (a:ℚ) ≤ r then some (a,1)
    else
      let k := a - 1
      (interval f (r-k)⁻¹ (l-k)⁻¹).map fun (u,d) => (k*u+d,u)

private lemma interval_spec (f : ℕ) (l r : ℚ) (u d : ℤ)
    (hl : 1 ≤ l) (hd : 0 < d)
    (lo : l ≤ (u:ℚ)/d) (hi : (u:ℚ)/d ≤ r)
    (enough : 2^f * min (u+d) (3*d) < (3:ℤ)^f) :
    ∃ p q : ℤ, interval f l r = some (p,q) ∧ 0 < q ∧ q ≤ d ∧ p ≤ u ∧
      l ≤ (p:ℚ)/q ∧ (p:ℚ)/q ≤ r := by
  induction f generalizing l r u d with
  | zero =>
    have h : (0:ℚ) < d := by exact_mod_cast hd
    have h' := (le_div_iff₀ h).mp (hl.trans lo)
    norm_cast at h'
    simp only [pow_zero,one_mul] at enough
    omega
  | succ f ih =>
    have h : (0:ℚ) < d := by exact_mod_cast hd
    have hu := (le_div_iff₀ h).mp (hl.trans lo)
    have hdu : d ≤ u := by simpa using hu
    have hh : l ≤ ⌈l⌉ := Int.le_ceil _
    rw [interval]
    dsimp only
    split
    · rename_i a
      refine ⟨⌈l⌉,1,rfl,by decide,hd,Int.ceil_le.mpr ?_,by simpa,by simpa⟩
      exact lo.trans (div_le_self (by linarith) (by exact_mod_cast (show (1:ℤ) ≤ d by omega)))
    · rename_i a
      let k := ⌈l⌉ - 1
      change ¬ (⌈l⌉:ℚ) ≤ r at a
      have hk : (k:ℚ) < l := by unfold k; push_cast; linarith [Int.ceil_lt_add_one l]
      have hk1 : 1 ≤ k := by
        have hlt := (hl.trans (lo.trans hi)).trans_lt (not_le.mp a)
        have hh' : (1:ℤ) < ⌈l⌉ := by exact_mod_cast hlt
        omega
      have hr : r - k < 1 := by unfold k; push_cast; linarith
      have hrl : 0 < l-k := by linarith
      let v := u - k*d
      have he : (v:ℚ)/d = (u:ℚ)/d - k := by
        unfold v
        push_cast
        field_simp
      have hv : 0 < v := by
        have ht : 0 < (v:ℚ)/d := by rw [he]; linarith
        exact_mod_cast (div_pos_iff_of_pos_right h).mp ht
      have hvd : v < d := by
        have ht : (v:ℚ)/d < 1 := by rw [he]; linarith
        exact_mod_cast (div_lt_one h).mp ht
      have hu' : v+d ≤ u := by
        have m := mul_le_mul_of_nonneg_right hk1 hd.le
        unfold v
        linarith
      have hsize : 3 * min (d+v) (3*v) ≤ 2 * min (u+d) (3*d) := by omega
      have en : 2^f * min (d+v) (3*v) < (3:ℤ)^f := by
        rw [pow_succ,pow_succ] at enough
        apply lt_of_mul_lt_mul_left _ (by decide : (0:ℤ) ≤ 3)
        linarith only [enough,mul_le_mul_of_nonneg_left hsize (show 0 ≤ (2:ℤ)^f by positivity)]
      have hl' : 1 ≤ (r-k)⁻¹ := (one_le_inv₀ (by linarith : (0:ℚ) < r-k)).mpr hr.le
      have lo' : (r-k)⁻¹ ≤ (d:ℚ)/v := by
        rw [← inv_div,he]
        exact inv_anti₀ (by linarith) (by linarith)
      have hi' : (d:ℚ)/v ≤ (l-k)⁻¹ := by
        rw [← inv_div,he]
        exact inv_anti₀ hrl (by linarith)
      obtain ⟨p,q,heq,hq,hqv,hpd,hpl,hpr⟩ := ih _ _ _ _ hl' hv lo' hi' en
      have hq' : 0 < (q:ℚ) := by exact_mod_cast hq
      have hpp : 0 < (p:ℚ) := (div_pos_iff_of_pos_right hq').mp
        (lt_of_lt_of_le zero_lt_one (hl'.trans hpl))
      refine ⟨k*p+q,p,?_,by exact_mod_cast hpp,hpd,?_,?_,?_⟩
      · rw [heq]; rfl
      · have hh' := mul_le_mul_of_nonneg_left hpd (by omega : 0 ≤ k)
        unfold v at hqv
        linarith
      · have hy := inv_anti₀ (div_pos hpp hq') hpr
        rw [inv_inv,inv_div] at hy
        push_cast
        rw [add_div,mul_div_cancel_right₀ _ hpp.ne']
        linarith
      · have hy := inv_anti₀ (by positivity : 0 < (r-(k:ℚ))⁻¹) hpl
        rw [inv_inv,inv_div] at hy
        push_cast
        rw [add_div,mul_div_cancel_right₀ _ hpp.ne']
        linarith

def depth (D : ℕ) := 2*(D+2)

lemma depth_bound {d : ℤ} {D : ℕ} (hd : d ≤ 2^D) (u : ℤ) :
    2^(depth D) * min (u+d) (3*d) < (3:ℤ)^(depth D) := by
  have hm := mul_le_mul_of_nonneg_left
    ((min_le_right (u+d) (3*d)).trans (mul_le_mul_of_nonneg_left hd (by decide : (0:ℤ) ≤ 3)))
    (show (0:ℤ) ≤ 2^(depth D) by positivity)
  apply hm.trans_lt
  have h : (8:ℤ)^(D+2) ≤ 9^(D+2) := by gcongr; norm_num
  apply lt_of_lt_of_le _ (show (8:ℤ)^(D+2) ≤ 3^(depth D) by
    unfold depth
    rw [pow_mul]; exact h)
  unfold depth
  rw [show (8:ℤ) = 2^2 * 2 by norm_num, mul_pow, pow_mul, pow_add (2:ℤ) D 2]
  rw [mul_comm 3]
  gcongr
  norm_num

/-- Two fractions with bounded positive denominators in a sufficiently
short interval are the same, without any coprimality assumption. -/
private lemma unique_value {p q u d : ℤ} {l r : ℚ}
    (hq : 0 < q) (hd : 0 < d) (hqd : q ≤ d)
    (hl : l ≤ (p:ℚ)/q) (hr : (p:ℚ)/q ≤ r)
    (lo : l ≤ (u:ℚ)/d) (hi : (u:ℚ)/d ≤ r)
    (hs : (r-l)*d^2 < (1:ℚ)) : (p:ℚ)/q = (u:ℚ)/d := by
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  have hd' : (0:ℚ) < d := by exact_mod_cast hd
  have hm : (r-l) * (q : ℚ) * d < 1 := by
    apply lt_of_le_of_lt _ hs
    rw [pow_two, ← mul_assoc]
    gcongr
    · linarith
  rw [le_div_iff₀ hq'] at hl
  rw [le_div_iff₀ hd'] at lo
  rw [div_le_iff₀ hq'] at hr
  rw [div_le_iff₀ hd'] at hi
  have ha : (p:ℚ)*d - (u:ℚ)*q < 1 := by
    linarith only [hm,mul_le_mul_of_nonneg_right lo hq'.le,mul_le_mul_of_nonneg_right hr hd'.le]
  have hb : (u:ℚ)*q - (p:ℚ)*d < 1 := by
    linarith only [hm,mul_le_mul_of_nonneg_right hl hd'.le,mul_le_mul_of_nonneg_right hi hq'.le]
  norm_cast at ha hb
  rw [div_eq_div_iff hq'.ne' hd'.ne']
  exact_mod_cast (show p*d = u*q by omega)

def recover (D : ℕ) (l r : ℚ) : Option ℚ :=
  let k := ⌊l⌋-1
  (interval (depth D) (l-k) (r-k)).map fun (p,q) => p/(q:ℚ) + k

theorem recover_spec {D : ℕ} {l r x : ℚ}
    (hx : x.den ≤ 2^D) (hl : l ≤ x) (hr : x ≤ r)
    (hs : (r-l)*((2:ℚ)^D)^2 < 1) : recover D l r = some x := by
  let k := ⌊l⌋-1
  let u := x.num - k*x.den
  let d : ℤ := x.den
  have hd : 0 < d := by unfold d; exact_mod_cast x.den_pos
  have hd' : (0:ℚ) < x.den := by exact_mod_cast x.den_pos
  have hD : d ≤ 2^D := by unfold d; exact_mod_cast hx
  have hu : (u:ℚ)/d = x-k := by
    unfold u d
    push_cast
    rw [sub_div,mul_div_cancel_right₀ _ hd'.ne',Rat.num_div_den]
  have h1 : 1 ≤ l - (k:ℚ) := by unfold k; push_cast; linarith [Int.floor_le l]
  have lo : l-k ≤ (u:ℚ)/d := by rw [hu]; linarith
  have hi : (u:ℚ)/d ≤ r-k := by rw [hu]; linarith
  obtain ⟨p,q,he,hq,hqd,_,hpl,hpr⟩ := interval_spec _ _ _ _ _ h1 hd lo hi (depth_bound hD u)
  have hb : ((r-k)-(l-k))*(d:ℚ)^2 < 1 := by
    rw [sub_sub_sub_cancel_right]
    apply lt_of_le_of_lt _ hs
    gcongr
    · linarith
    · exact_mod_cast hD
  have hm := unique_value hq hd hqd hpl hpr lo hi hb
  change (interval (depth D) (l-k) (r-k)).map _ = _
  rw [he,Option.map_some]
  dsimp only
  rw [hm,hu,sub_add_cancel]

variable {n : ℕ}
open EncodingSize
def normBits (c : Vec n) := 2*(rationalVector c + rationalVector c)+3

lemma dot_bits (c x : Vec n) :
    rational (c ⬝ᵥ x) ≤ 2*(rationalVector c + rationalVector x)+3 := by
  rw [dotProduct, ← QueryBits.dot_eq]
  exact QueryBits.dot_size_le c x

lemma norm_le (c : Vec n) :
    Real.sqrt (FixedQuery.realVec c ⬝ᵥ FixedQuery.realVec c) ≤ (2:ℝ)^normBits c := by
  rw [← FixedQuery.cast_dot]
  let q := c ⬝ᵥ c
  have h : rational q ≤ normBits c := dot_bits c c
  rw [rational_eq] at h
  have h' : q.num.natAbs < 2^normBits c :=
    (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have he : (q:ℝ) ≤ (2:ℝ)^normBits c := by
    rw [Rat.cast_def,div_le_iff₀ (show (0:ℝ) < q.den by exact_mod_cast q.den_pos)]
    apply le_trans (b := (q.num.natAbs:ℝ))
    · rw [← Int.cast_natCast]
      exact Int.cast_le.mpr Int.le_natAbs
    · exact (show (q.num.natAbs:ℝ) ≤ 2^normBits c by exact_mod_cast h'.le).trans
        (le_mul_of_one_le_right (by positivity) (by exact_mod_cast (show 1 ≤ q.den from q.den_pos)))
  exact Real.sqrt_le_iff.mpr ⟨by positivity, he.trans (le_self_pow₀
    (one_le_pow₀ (by norm_num)) (by decide))⟩

def digits (B D : ℕ) (c : Vec n) := B + normBits c + 2*D + 2
def margin (D : ℕ) : ℚ := 1/(2*((2:ℚ)^D)^2)

lemma digits_spec (B D : ℕ) (c : Vec n) :
    ((2:ℝ)^digits B D c)⁻¹ *
      (2 * 2^B * Real.sqrt (FixedQuery.realVec c ⬝ᵥ FixedQuery.realVec c)) ≤
        (margin D:ℝ) := by
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (norm_le c) (by positivity))
    (show 0 ≤ ((2:ℝ)^digits B D c)⁻¹ by positivity))
  apply le_of_eq
  unfold margin digits
  push_cast
  rw [pow_add, pow_add, pow_add, Nat.mul_comm 2 D, pow_mul]
  field_simp

/-- Recover the exact objective value from a near-optimal feasible query.
D bounds the number of denominator bits of the optimum. -/
def solveValue (B b D : ℕ) (oracle : Vec n → FixedQuery.Action n) (c : Vec n) : Option ℚ :=
  (maximize B (b + digits B D c) oracle c).bind fun y =>
    recover D (c ⬝ᵥ y) ((c ⬝ᵥ y) + margin D)

theorem solveValue_spec (hn : 1 < n) {P : Set (V n)} {B b D : ℕ}
    (hc : Convex ℝ P) (hP : P ⊆ ball 0 (2^B))
    {z : V n} (hz : ball z ((2^b)⁻¹) ⊆ P)
    {oracle : Vec n → FixedQuery.Action n} (sep : ∀ q, FixedQuery.Separates P q (oracle q))
    (c : Vec n) {v : ℚ} (hd : v.den ≤ 2^D)
    (opt : IsGreatest ((fun x => FixedQuery.realVec c ⬝ᵥ x) '' P) (v:ℝ)) :
    solveValue B b D oracle c = some v := by
  obtain ⟨y,hy,hyp,hbound⟩ := maximize_error hn hc hP hz (digits B D c) sep c
  unfold solveValue
  rw [hy,Option.bind_some]
  apply recover_spec hd
  · have h := opt.2 (Set.mem_image_of_mem _ hyp)
    rw [← FixedQuery.cast_dot] at h
    exact_mod_cast h
  · obtain ⟨x,hx,he⟩ := opt.1
    have h := (hbound x hx).trans (add_le_add le_rfl (digits_spec B D c))
    rw [← FixedQuery.cast_dot,show FixedQuery.realVec c ⬝ᵥ x = (v:ℝ) from he] at h
    exact_mod_cast h
  · rw [add_sub_cancel_left]
    unfold margin
    field_simp
    norm_num

def valueBits (H : ℕ) (c : Vec n) := 2*(rationalVector c + H)+3

/-- The oracle algorithm is given the three size bounds and the objective.
Neither the inner point nor the vertex table is an argument of the program. -/
def valueFromSeparation (B b H : ℕ) (oracle : Vec n → FixedQuery.Action n) (c : Vec n) :=
  solveValue B b (valueBits H c) oracle c

theorem valueFromSeparation_spec (hn : 1 < n) {P : Set (V n)} {B b H : ℕ}
    (hP : P ⊆ ball 0 (2^B)) {z : V n} (hz : ball z ((2^b)⁻¹) ⊆ P)
    {m : ℕ} {v : Fin m → Vec n}
    (reprP : P = convexHull ℝ (Set.range fun i => FixedQuery.realVec (v i)))
    (width : ∀ i, rationalVector (v i) ≤ H)
    {oracle : Vec n → FixedQuery.Action n} (sep : ∀ q, FixedQuery.Separates P q (oracle q))
    (c : Vec n) :
    ∃ value : ℚ, valueFromSeparation B b H oracle c = some value ∧
      IsGreatest ((fun x => FixedQuery.realVec c ⬝ᵥ x) '' P) (value:ℝ) := by
  have ne : (Finset.univ : Finset (Fin m)).Nonempty := by
    by_contra h
    have hn' : IsEmpty (Fin m) := ⟨fun i => h ⟨i,Finset.mem_univ i⟩⟩
    have hz' := hz (center_mem z _)
    have he : (Set.range fun i => FixedQuery.realVec (v i)) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨i,_⟩
      exact hn'.false i
    rw [reprP,he,convexHull_empty] at hz'
    exact hz'
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => c ⬝ᵥ v i) ne
  let value := c ⬝ᵥ v i
  have hd : value.den ≤ 2^valueBits H c := by
    have h := dot_bits c (v i)
    rw [rational_eq] at h
    have hw := width i
    exact (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide)
      (by unfold valueBits value; omega))
  have best : IsGreatest ((fun x => FixedQuery.realVec c ⬝ᵥ x) '' P) (value:ℝ) := by
    constructor
    · refine ⟨FixedQuery.realVec (v i),?_,(FixedQuery.cast_dot _ _).symm⟩
      rw [reprP]
      exact subset_convexHull ℝ _ ⟨i,rfl⟩
    · rintro _ ⟨x,hx,rfl⟩
      change x ∈ {x | FixedQuery.realVec c ⬝ᵥ x ≤ (value:ℝ)}
      rw [reprP] at hx
      refine convexHull_min ?_ ?_ hx
      · rintro _ ⟨j,rfl⟩
        change FixedQuery.realVec c ⬝ᵥ FixedQuery.realVec (v j) ≤ (value:ℝ)
        rw [← FixedQuery.cast_dot]
        exact_mod_cast hi j (Finset.mem_univ _)
      · intro x hx y hy a d ha hd' had
        simp only [Set.mem_setOf_eq,dotProduct_add,dotProduct_smul,smul_eq_mul] at *
        exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
          (mul_le_mul_of_nonneg_left hy hd')).trans_eq (by rw [← add_mul,had,one_mul])
  have hc : Convex ℝ P := by rw [reprP]; exact convex_convexHull ℝ _
  exact ⟨value, solveValue_spec hn hc hP hz sep c hd best,best⟩

end EllipsoidCut
