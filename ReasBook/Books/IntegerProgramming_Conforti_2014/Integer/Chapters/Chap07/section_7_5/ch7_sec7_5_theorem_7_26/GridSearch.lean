/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.Storage

/-! The finite precision algorithm at the original iteration cutoff. -/
namespace EllipsoidCut.Grid
open EncodingSize Matrix
open scoped Matrix
variable {n : ℕ}

private lemma cutoff_gap (n B b : ℕ) :
    (start n B).potential - (iterations n B b : ℝ)*decrease n <
      Real.log ((((2:ℝ)^b)⁻¹ ^ 2)^n) := by
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hm := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2*(n:ℝ)*(B+b:ℝ) by positivity)
  have hpos : 0 < 1 / (2 * ((n:ℝ)+1)) := by positivity
  unfold State.potential
  rw [start_matrix,det_smul,det_one,mul_one,Fintype.card_fin]
  have e : (iterations n B b:ℝ)*decrease n =
      2*(n:ℝ)*(B+b:ℝ) + 1/(2*((n:ℝ)+1)) := by
    unfold iterations decrease
    push_cast
    field_simp
    ring
  rw [e]
  simp only [Real.log_pow, Real.log_inv,Nat.cast_ofNat]
  linarith only [hpos, hm]

/-- At an inside answer, keep the center as a candidate and continue
with the halfspace of at least as good values. Outside, use the oracle cut. -/
def slide (oracle : Vec n → FixedQuery.Action n) (c : Vec n) :
    ℕ → ℕ → State n → Option (Vec n)
  | 0, _, _ => none
  | k+1, t, E =>
    match oracle E.c with
    | .inside => if c = 0 then some E.c else best c E.c (slide oracle c k (t+1) (next t E (-c)))
    | .cut a _ => if a = 0 then none else slide oracle c k (t+1) (next t E a)
    | _ => none

theorem slide_spec (hn : 1 < n) {P : Set (V n)}
    {oracle : Vec n → FixedQuery.Action n} (sep : ∀ q, FixedQuery.Separates P q (oracle q))
    (c : Vec n) (k t : ℕ) (E : State n) {B : ℕ} (g : Good B t E) :
    quality P c k E (slide oracle c k t E) := by
  induction k generalizing t E with
  | zero =>
    refine ⟨by simp [slide,feasible], fun z r hr _ hb _ => ?_⟩
    simp only [Nat.cast_zero,zero_mul,sub_zero]
    exact Real.log_le_log (by positivity) (det_lower g.pos hb)
  | succ k ih =>
    have h := sep E.c
    rw [slide]
    cases e : oracle E.c <;> rw [e] at h
    case inside =>
      change FixedQuery.realVec E.c ∈ P at h
      dsimp only
      split
      · rename_i hc
        refine ⟨by simpa [feasible] using h, fun z r _ _ _ hbetter => ?_⟩
        have hfalse := hbetter z (center_mem z r) E.c rfl
        simp [hc, FixedQuery.realVec, dotProduct] at hfalse
      · rename_i hc
        obtain ⟨_,_,_,hd,keep⟩ := next_spec hn t E g.pos g.floor (neg_ne_zero.mpr hc)
        obtain ⟨hf,hi⟩ := ih _ _ (g.step hn (neg_ne_zero.mpr hc))
        obtain ⟨hb,im⟩ := best_spec c E.c _ h hf
        refine ⟨hb,fun z r hr hz he hbetter => ?_⟩
        have hm := fun x hx => im x (hbetter x hx)
        have hkeep : ball z r ⊆ (next t E (-c)).carrier := by
          intro x hx
          apply keep x (he hx)
          rw [show FixedQuery.realVec (-c) = -FixedQuery.realVec c by
                ext; simp [FixedQuery.realVec],neg_dotProduct,neg_dotProduct]
          exact neg_le_neg (hm x hx).1.le
        have hr' := hi z r hr hz hkeep (fun x hx => (hm x hx).2)
        rw [Nat.cast_succ]
        linarith only [hr',hd]
    case cut a b =>
      simp only [FixedQuery.Separates] at h
      dsimp only
      split
      · rename_i ha
        refine ⟨by simp [feasible],fun z r _ hz _ _ => ?_⟩
        have hfalse := (h.1 z (hz (center_mem z r))).trans_lt h.2
        simp [ha,FixedQuery.realVec,dotProduct] at hfalse
      · rename_i ha
        obtain ⟨_,_,_,hd,keep⟩ := next_spec hn t E g.pos g.floor ha
        obtain ⟨hf,hi⟩ := ih _ _ (g.step hn ha)
        refine ⟨hf, fun z r hr hz he hbetter => ?_⟩
        have hkeep : ball z r ⊆ (next t E a).carrier :=
          fun x hx => keep x (he hx) ((h.1 x (hz hx)).trans h.2.le)
        have hr' := hi z r hr hz hkeep hbetter
        rw [Nat.cast_succ]
        linarith only [hr',hd]
    all_goals contradiction

def maximize (B b : ℕ) (oracle : Vec n → FixedQuery.Action n) (c : Vec n) :=
  slide oracle c (iterations n B b) 0 (start n B)

theorem maximize_spec (hn : 1 < n) {P : Set (V n)} {B : ℕ}
    (hP : P ⊆ ball 0 (2^B)) (b : ℕ)
    {oracle : Vec n → FixedQuery.Action n} (sep : ∀ q, FixedQuery.Separates P q (oracle q))
    (c : Vec n) :
    feasible P (maximize B b oracle c) ∧
      ∀ z : V n, ball z ((2^b)⁻¹) ⊆ P →
        ∃ x ∈ ball z ((2^b)⁻¹), ¬ improves c (maximize B b oracle c) x := by
  have hs := slide_spec hn sep c (iterations n B b) 0 (start n B) (initial n B)
  refine ⟨hs.1, fun z hz => ?_⟩
  by_contra! h
  exact (not_le.mpr (cutoff_gap n B b)) (hs.2 z _ (by positivity) hz
      (hz.trans (hP.trans (start_contains B))) h)

private lemma objective_abs {B : ℕ} {x : V n} (hx : x ∈ ball 0 (2^B)) (c : V n) :
    |c ⬝ᵥ x| ≤ 2^B * Real.sqrt (c ⬝ᵥ c) := by
  have h : x ⬝ᵥ x ≤ ((2:ℝ)^B)^2 := by simpa [ball] using hx
  have hc : 0 ≤ c ⬝ᵥ c := by
    simp only [dotProduct, ← pow_two]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt hc,mul_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left h hc)
  simpa only [dotProduct, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c x

theorem maximize_error (hn : 1 < n) {P : Set (V n)} {B b : ℕ}
    (hc : Convex ℝ P) (hP : P ⊆ ball 0 (2^B))
    {z : V n} (hz : ball z ((2^b)⁻¹) ⊆ P) (k : ℕ)
    {oracle : Vec n → FixedQuery.Action n} (sep : ∀ q, FixedQuery.Separates P q (oracle q))
    (c : Vec n) :
    ∃ y : Vec n, maximize B (b+k) oracle c = some y ∧ FixedQuery.realVec y ∈ P ∧
      ∀ x ∈ P, FixedQuery.realVec c ⬝ᵥ x ≤
        FixedQuery.realVec c ⬝ᵥ FixedQuery.realVec y +
          (2^k)⁻¹ * (2 * 2^B * Real.sqrt (FixedQuery.realVec c ⬝ᵥ FixedQuery.realVec c)) := by
  let t := ((2:ℝ)^k)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hrad : ((2:ℝ)^(b+k))⁻¹ = t * ((2:ℝ)^b)⁻¹ := by rw [pow_add,_root_.mul_inv_rev]
  obtain ⟨hf,hm⟩ := maximize_spec hn hP (b+k) sep c
  rw [hrad] at hm
  have comb : ∀ x ∈ P, ball ((1-t) • x + t • z) (t*((2:ℝ)^b)⁻¹) ⊆ P := by
    intro x hx u hu
    obtain ⟨w,hw,rfl⟩ := scaled_ball ht hu
    exact hc hx (hz hw) (sub_nonneg.mpr ht1) ht.le (sub_add_cancel _ _)
  cases e : maximize B (b+k) oracle c with
  | none =>
    obtain ⟨u,_,hu⟩ := hm _ (comb z (hz (center_mem z _)))
    simp [e,improves] at hu
  | some y =>
    refine ⟨y,rfl,hf y e,?_⟩
    intro x hx
    obtain ⟨u,hu,hbad⟩ := hm _ (comb x hx)
    obtain ⟨w,hw,rfl⟩ := scaled_ball ht hu
    simp only [e,improves,Option.mem_def,Option.some.injEq,forall_eq',not_lt,
      dotProduct_add,dotProduct_smul,smul_eq_mul] at hbad
    have h1 := (abs_le.mp (objective_abs (hP hx) (FixedQuery.realVec c))).2
    have h2 := (abs_le.mp (objective_abs (hP (hz hw)) (FixedQuery.realVec c))).1
    change _ ≤ _ + t * _
    linarith only [hbad,mul_le_mul_of_nonneg_left h1 ht.le,mul_le_mul_of_nonneg_left h2 ht.le]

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

def optimize (B b H : ℕ) (oracle : Vec n → FixedQuery.Action n) (c : Vec n) :
    Option (Vec n × ℚ) :=
  let N := scale (denom c) B H
  let scores := Vector.ofFn (fun i : Fin (n+1) =>
    valueFromSeparation B b H oracle (weights c N i.val))
  readScores N (fun i => scores.get i)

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

  obtain ⟨x,hx,ho⟩ := EllipsoidCut.optimize_spec hn hP hz reprP width sep c
  refine ⟨x,?_,ho⟩
  rw [← hx]
  simp only [optimize,EllipsoidCut.optimize,Vector.get_ofFn]
  congr 1
  funext i
  let w := weights c (scale (denom c) B H) i.val
  obtain ⟨s,hs,hs'⟩ := valueFromSeparation_spec hn hP hz reprP width sep w
  obtain ⟨r,hr,hr'⟩ := EllipsoidCut.valueFromSeparation_spec hn hP hz reprP width sep w
  exact hs.trans ((congrArg some (Rat.cast_injective (hs'.unique hr'))).trans hr.symm)

/-- The zero objective searches for an interior-scale witness in §7.22.
No lower bound on the volume or a shrink certificate is supplied to the program. -/
def search (B b : ℕ) (oracle : Vec n → FixedQuery.Action n) :=
  maximize B b oracle 0

theorem search_spec (hn : 1 < n) {P : Set (V n)} {B : ℕ}
    (hP : P ⊆ ball 0 (2^B)) (b : ℕ)
    {oracle : Vec n → FixedQuery.Action n} (sep : ∀ q, FixedQuery.Separates P q (oracle q)) :
    match search B b oracle with
    | some x => FixedQuery.realVec x ∈ P
    | none => ∀ z : V n, ¬ ball z ((2^b)⁻¹) ⊆ P := by
  obtain ⟨hf,ho⟩ := maximize_spec hn hP b sep 0
  unfold search
  cases e : maximize B b oracle 0 with
  | some x => exact hf x e
  | none =>
    intro z hz
    obtain ⟨x,_,hx⟩ := ho z hz
    simp [e,improves] at hx

end EllipsoidCut.Grid
