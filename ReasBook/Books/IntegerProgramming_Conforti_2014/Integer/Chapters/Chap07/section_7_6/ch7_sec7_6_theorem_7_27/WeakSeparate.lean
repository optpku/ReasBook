/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_6.ch7_sec7_6_theorem_7_27.DualBall

/-! Two corrected versions of the reverse direction. With the book's WOPT
oracle the cut is valid on the inner set. With optimization guarantees on
all of K the algorithm returns exactly the book's WSEP answer. -/
namespace Weak727
open EllipsoidCut Matrix EncodingSize
open FixedQuery (realVec)
open scoped Matrix
variable {n : ℕ}

/-- Keep the outer neighbourhood of K but require the objective bound on L. -/
def optOn (K L : Set (V n)) (q : WeakOptimizationQuery n) : Option (Vec n) → Prop
  | none => L = ∅
  | some u => realVec u ∈ near K q.epsilon ∧ ∀ x ∈ L,
      realVec q.objective ⬝ᵥ x ≤ realVec q.objective ⬝ᵥ realVec u + q.epsilon

def sepOn (K L : Set (V n)) (q : WeakSeparationQuery n) : Option (Vec n) → Prop
  | none => realVec q.point ∈ near K q.delta
  | some a => (∀ i, |a i| ≤ 1) ∧ (∃ i, |a i| = 1) ∧
      ∀ x ∈ L, realVec a ⬝ᵥ x ≤ realVec a ⬝ᵥ realVec q.point + q.delta

def maxAbs (v : Vec n) : ℚ :=
  if hn : 0 < n then
    Finset.univ.sup' ⟨⟨0,hn⟩,Finset.mem_univ _⟩ (fun i => |v i|)
  else 0

def scaleNormal (v : Vec n) : Vec n :=
  if 0 < maxAbs v then fun i => v i / maxAbs v else fun _ => 1

lemma maxAbs_spec (hn : 0 < n) (v : Vec n) :
    (∀ i, |v i| ≤ maxAbs v) ∧ ∃ i, |v i| = maxAbs v := by
  unfold maxAbs
  rw [dif_pos hn]
  constructor
  · exact fun i => Finset.le_sup' (fun i => |v i|) (Finset.mem_univ i)
  · obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
      (show (Finset.univ : Finset (Fin n)).Nonempty from ⟨⟨0,hn⟩,Finset.mem_univ _⟩)
      (fun i => |v i|)
    exact ⟨i,hi.symm⟩

lemma normalize_spec (hn : 0 < n) (v : Vec n) {K L : Set (V n)}
    (q : WeakSeparationQuery n)
    (h : ∀ x ∈ L, realVec v ⬝ᵥ x < realVec v ⬝ᵥ realVec q.point) :
    sepOn K L q (some (scaleNormal v)) := by
  obtain ⟨hub,⟨i,hi⟩⟩ := maxAbs_spec hn v
  have hd : 0 < (q.delta:ℝ) := by exact_mod_cast q.delta_pos
  unfold scaleNormal
  split
  · rename_i hv
    refine ⟨fun j => ?_,⟨i,?_⟩,fun x hx => ?_⟩
    · rw [abs_div,abs_of_pos hv]
      exact div_le_one hv |>.mpr (hub j)
    · rw [abs_div,abs_of_pos hv,hi,div_self hv.ne']
    · have he : realVec (fun j => v j / maxAbs v) = (maxAbs v:ℝ)⁻¹ • realVec v := by
        ext j
        simp [realVec,div_eq_mul_inv,mul_comm]
      rw [he,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
      exact (mul_le_mul_of_nonneg_left (h x hx).le (by positivity)).trans
        (le_add_of_nonneg_right hd.le)
  · rename_i hv
    refine ⟨by simp,⟨i,by simp⟩,fun x hx => ?_⟩
    have hzero : v = 0 := funext fun j =>
      abs_nonpos_iff.mp ((hub j).trans (not_lt.mp hv))
    have hh := h x hx
    simp [hzero,realVec,dotProduct] at hh

def objQuery (q : WeakSeparationQuery n) (t : Vec n) : WeakOptimizationQuery n :=
  ⟨t, q.delta / 32, div_pos q.delta_pos (by norm_num)⟩

/-- An outside trial normal costs no optimization query. All other
branches evaluate the oracle exactly once. A zero difference forces the
protected dual region to be empty, so a fixed nonzero cut is then safe. -/
def dualStep (o : OptOracle n) (q : WeakSeparationQuery n) (z : Vec (n+1)) :
    Option (Vec (n+1)) × Bool :=
  let t := vecTail z
  if 1 < t ⬝ᵥ t then (some (pad t),false) else
  match o (objQuery q t) with
  | none => (none,true)
  | some u =>
    let a := u - q.point
    if t ⬝ᵥ a ≤ -q.delta/16 then (none,true)
    else if a = 0 then (some (vecCons 1 0),true) else (some (pad a),true)

def action : Option (Vec n) → FixedQuery.Action n
  | none => .inside
  | some a => .cut a 0

def accepted (K L : Set (V n)) (q : WeakSeparationQuery n) : Set (V (n+1)) :=
  {x | ∃ z : Vec (n+1), realVec z = x ∧ sepOn K L q (some (scaleNormal (vecTail z)))}

lemma dot_cast_sub (v u y : Vec n) :
    ((v ⬝ᵥ (u-y):ℚ):ℝ) = realVec v ⬝ᵥ realVec u - realVec v ⬝ᵥ realVec y := by
  rw [dotProduct_sub,Rat.cast_sub,FixedQuery.cast_dot,FixedQuery.cast_dot]

lemma outside_cut {t : Vec n} (h : 1 < t ⬝ᵥ t) {w : V n} (hw : w ⬝ᵥ w ≤ 1) :
    realVec t ⬝ᵥ w ≤ realVec t ⬝ᵥ realVec t := by
  have h₁ : 1 < realVec t ⬝ᵥ realVec t := by rw [← FixedQuery.cast_dot]; exact_mod_cast h
  have h₂ := dot_nonneg (realVec t - w)
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm w (realVec t)] at h₂
  linarith

lemma retain_dual {K : Set (V n)} {q : WeakSeparationQuery n} {u t : Vec n}
    (hu : realVec u ∈ near K (↑(q.delta/32 : ℚ)))
    (ht : ¬ t ⬝ᵥ (u-q.point) ≤ -q.delta/16)
    {w : V n} (hw : w ∈ dual K q) :
    realVec (u-q.point) ⬝ᵥ w < realVec (u-q.point) ⬝ᵥ realVec t := by
  obtain ⟨x,hx,hu⟩ := hu
  have hd : 0 < (q.delta:ℝ) := by exact_mod_cast q.delta_pos
  push_cast at hu
  have h₁ := objectives (by positivity) hu (-w)
  rw [neg_dotProduct,neg_dotProduct,neg_dotProduct,dotProduct_neg,neg_neg] at h₁
  have h₂ := Real.sqrt_le_iff.mpr (show 0 ≤ (1:ℝ) ∧ w ⬝ᵥ w ≤ 1^2 from
    ⟨by norm_num,by simpa using hw.1⟩)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (q.delta:ℝ)/32 by positivity)
  have h₄ := hw.2 x hx
  rw [dotProduct_sub] at h₄
  have h₅ := (Rat.cast_lt (K := ℝ)).mpr (lt_of_not_ge ht)
  rw [dot_cast_sub] at h₅
  push_cast at h₅
  have he : realVec (u-q.point) = realVec u - realVec q.point := by ext; simp [realVec]
  rw [he,dotProduct_comm _ w,dotProduct_comm _ (realVec t),dotProduct_sub,dotProduct_sub]
  linarith only [h₁,h₃,h₄,h₅,hd]

theorem dualStep_spec {K L : Set (V n)} (hn : 0 < n) {o : OptOracle n}
    {q : WeakSeparationQuery n} (ho : ∀ t, optOn K L (objQuery q t) (o (objQuery q t)))
    (z : Vec (n+1)) :
    responds (accepted K L q) (cylinder (dual K q)) z (action (dualStep o q z).1) := by
  let t := vecTail z
  have hpad (a : Vec n) (ha : a ≠ 0) : pad a ≠ 0 := by
    intro he
    apply ha
    ext i
    simpa [pad] using congrFun he i.succ
  have hd : 0 < (q.delta:ℝ) := by exact_mod_cast q.delta_pos
  unfold dualStep
  dsimp only
  split
  · rename_i h
    have ht : t ≠ 0 := by intro he; change 1 < t ⬝ᵥ t at h; norm_num [he] at h
    refine ⟨hpad _ ht,fun x hx => ?_⟩
    rw [pad_dot,pad_dot,tail_real]
    exact outside_cut h hx.1
  · have hh := ho t
    cases e : o (objQuery q (vecTail z)) <;> rw [show o (objQuery q t) = _ from e] at hh
    case none =>
      refine ⟨z,rfl,normalize_spec hn t q ?_⟩
      change L = ∅ at hh
      simp [hh]
    case some u =>
      obtain ⟨hu,hx⟩ := hh
      dsimp only
      split
      · rename_i h
        refine ⟨z,rfl,normalize_spec hn t q ?_⟩
        intro x hL
        have h₁ := hx x hL
        have h₂ := (Rat.cast_le (K := ℝ)).mpr h
        rw [dot_cast_sub] at h₂
        simp only [objQuery,Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,t] at h₁ h₂ ⊢
        linarith only [h₁,h₂,hd]
      · rename_i h
        split
        · rename_i he
          refine ⟨?_,fun x hx => ?_⟩
          · intro heq
            have := congrFun heq 0
            simp at this
          · have hfalse := retain_dual (q := q) (u := u) hu h
              (show vecTail x ∈ dual K q from hx)
            rw [he] at hfalse
            simp [realVec,dotProduct] at hfalse
        · rename_i ha
          refine ⟨hpad _ ha,fun x hx => ?_⟩
          rw [pad_dot,pad_dot,tail_real]
          exact (retain_dual (q := q) (u := u) hu h hx).le

def dualCalls (R : ℚ) (q : WeakSeparationQuery n) := iterations (n+1) 0 (dualBits R q)

def dualAction (o : OptOracle n) (q : WeakSeparationQuery n) (z : Vec (n+1)) :=
  let s := dualStep o q z
  (action s.1,s.2)

def dualRun (R : ℚ) (o : OptOracle n) (q : WeakSeparationQuery n) : Run (n+1) :=
  traceRun (dualAction o q) 0 (dualCalls R q) 0 (start (n+1) 0)

def separate (R : ℚ) (o : OptOracle n) (q : WeakSeparationQuery n) : Option (Vec n) × ℕ :=
  let s := dualRun R o q
  (s.answer.map fun z => scaleNormal (vecTail z),s.queries.length)

theorem separate_spec {K L : Set (V n)} {R : ℚ} (hK : circumscribed K R)
    {o : OptOracle n} (q : WeakSeparationQuery n)
    (ho : ∀ t, optOn K L (objQuery q t) (o (objQuery q t))) :
    sepOn K L q (separate R o q).1 ∧ (separate R o q).2 ≤ dualCalls R q := by
  have hs := trace_spec (Nat.succ_lt_succ hK.1) (dualAction o q) 0
    (dualCalls R q) 0 (start (n+1) 0) (Grid.initial _ 0) (N := dualCalls R q) (by omega)
  refine ⟨?_,hs.2.count⟩
  simp only [separate,dualRun,hs.1]
  obtain ⟨hf,hm⟩ := maximize_spec (B := 0) (Nat.succ_lt_succ hK.1) (dualBits R q)
    (dualStep_spec hK.1 ho) 0
  let out := Grid.maximize 0 (dualBits R q) (fun y => action (dualStep o q y).1) 0
  change sepOn K L q (out.map _)
  cases e : out with
  | none =>
    change realVec q.point ∈ near K q.delta
    by_contra hout
    obtain ⟨z,hz⟩ := dual_ball hK q hout
    obtain ⟨x,_,hb⟩ := hm z (fun _ h => (hz h).1) (fun _ h => (hz h).2)
    change ¬ improves _ out x at hb
    simp [improves,e] at hb
  | some y =>
    obtain ⟨z,hz,hs⟩ := hf y e
    have he : z = y := by
      ext i
      simpa [realVec] using congrFun hz i
    exact he ▸ hs

/-- Correction A. Keep the WOPT oracle of the book. The cut is valid
on the δ-core. The 'near' alternative continues to refer to K itself. -/
theorem separate_inner {K : Set (V n)} {R : ℚ} (hK : circumscribed K R)
    {o : OptOracle n} (ho : ∀ q, validOpt K q (o q)) (q : WeakSeparationQuery n) :
    sepOn K (core K q.delta) q (separate R o q).1 ∧
      (separate R o q).2 ≤ dualCalls R q := by
  apply separate_spec hK
  intro t
  have hd : 0 < (q.delta:ℝ) := by exact_mod_cast q.delta_pos
  have hsub : core K q.delta ⊆ core K (objQuery q t).epsilon := by
    intro x hx z hz
    apply hx
    simp only [objQuery,Rat.cast_div,Rat.cast_ofNat] at hz
    exact smaller (by positivity) (by linarith) hz
  have h := ho (objQuery q t)
  cases e : o (objQuery q t) <;> rw [e] at h
  case none =>
    change core K (objQuery q t).epsilon = ∅ at h
    exact Set.eq_empty_of_subset_empty (h ▸ hsub)
  case some u => exact ⟨h.1,fun x hx => h.2 x (hsub hx)⟩

/-- Correction B. Keep the WSEP conclusion of the book. Strengthen
the optimization guarantee to compare against all of K. -/
theorem separate_all {K : Set (V n)} {R : ℚ} (hK : circumscribed K R)
    {o : OptOracle n} (ho : ∀ q, optOn K K q (o q)) (q : WeakSeparationQuery n) :
    validSep K q (separate R o q).1 ∧ (separate R o q).2 ≤ dualCalls R q := by
  obtain ⟨h,hc⟩ := separate_spec hK q (fun t => ho (objQuery q t))
  refine ⟨?_,hc⟩
  cases e : (separate R o q).1 <;> rw [e] at h <;> exact h

end Weak727
