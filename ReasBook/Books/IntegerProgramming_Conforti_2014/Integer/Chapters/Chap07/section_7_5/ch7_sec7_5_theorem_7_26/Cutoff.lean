/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.EllipsoidCut

/-! A quantitative stopping rule for the rational central-cut loop. -/
namespace EllipsoidCut
open Matrix
open scoped Matrix
variable {n : ℕ}

def ball (z : V n) (r : ℝ) : Set (V n) :=
  {x | (x-z) ⬝ᵥ (x-z) ≤ r^2}

/-- If a ball fits inside the state, every principal semiaxis is at least
as long as its radius. Use the two opposite points on each principal axis. -/
theorem det_lower {E : State n} (hp : (realMat E.Q).PosDef)
    {z : V n} {r : ℝ} (hb : ball z r ⊆ E.carrier) :
    (r^2)^n ≤ (realMat E.Q).det := by
  let Q := realMat E.Q
  let hQ := hp.isHermitian
  rw [hQ.det_eq_prod_eigenvalues, show (r^2)^n = ∏ _i : Fin n, r^2 by simp]
  refine Finset.prod_le_prod (fun _ _ => sq_nonneg r) ?_
  intro i _
  let v : V n := ⇑(hQ.eigenvectorBasis i)
  have he : v ⬝ᵥ Q *ᵥ v = hQ.eigenvalues i := by
    simpa [v,Q,hQ] using (hQ.eigenvalues_eq i).symm
  have hunit : v ⬝ᵥ v = 1 := by
    have hv : Q *ᵥ v = hQ.eigenvalues i • v := hQ.mulVec_eigenvectorBasis i
    rw [hv, dotProduct_smul,smul_eq_mul] at he
    exact mul_left_cancel₀ (hp.eigenvalues_pos i).ne' (he.trans (mul_one _).symm)
  have hplus : z + r • v ∈ ball z r := by
    change ((z+r • v)-z) ⬝ᵥ ((z+r • v)-z) ≤ r^2
    rw [add_sub_cancel_left, smul_dotProduct, dotProduct_smul, hunit]
    simp [pow_two]
  have hminus : z - r • v ∈ ball z r := by
    change ((z-r • v)-z) ⬝ᵥ ((z-r • v)-z) ≤ r^2
    rw [sub_right_comm,sub_self,zero_sub,neg_dotProduct,dotProduct_neg,neg_neg,
      smul_dotProduct,dotProduct_smul,hunit]
    simp [pow_two]
  have hp1 := hb hplus v
  have hp2 := hb hminus v
  simp only [dotProduct_sub,dotProduct_add,dotProduct_smul,smul_eq_mul,hunit,mul_one] at hp1 hp2
  change r^2 ≤ hQ.eigenvalues i
  rw [← he]
  change _ ≤ v ⬝ᵥ realMat E.Q *ᵥ v
  nlinarith only [hp1,hp2,sq_nonneg (v ⬝ᵥ z - v ⬝ᵥ FixedQuery.realVec E.c)]

def start (n B : ℕ) : State n :=
  ⟨0, ((2:ℚ)^B)^2 • (1 : Mat n ℚ)⟩

lemma start_matrix (B : ℕ) :
    realMat (start n B).Q = ((2:ℝ)^B)^2 • (1 : M n) := by
  ext i j
  by_cases h : i = j <;> simp [realMat,start,h]

lemma start_positive (B : ℕ) : (realMat (start n B).Q).PosDef := by
  rw [start_matrix]
  exact Matrix.PosDef.one.smul (by positivity)

lemma start_contains (B : ℕ) : ball (0:V n) (2^B) ⊆ (start n B).carrier := by
  intro x hx v
  have hz : FixedQuery.realVec (start n B).c = 0 := by ext; simp [start,FixedQuery.realVec]
  rw [hz, sub_zero, start_matrix, smul_mulVec, one_mulVec, dotProduct_smul,smul_eq_mul]
  have h : x ⬝ᵥ x ≤ ((2:ℝ)^B)^2 := by simpa [ball] using hx
  rw [mul_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by
    simp only [dotProduct, ← pow_two]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _))
  simpa only [dotProduct, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v x

def iterations (n B b : ℕ) := 4*n*(n+1)*(B+b)+1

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

/-- Full-dimensional feasibility at a specified resolution. The caller
need only supply the outer radius. Failure excludes an inner ball of the
specified radius and does not preclude a lower-dimensional feasible set. -/
def search (B b : ℕ) (oracle : Vec n → FixedQuery.Action n) : Option (Vec n) :=
  match run oracle (iterations n B b) (start n B) with
  | .found x => some x
  | _ => none

theorem search_spec (hn : 1 < n) {P : Set (V n)} {B : ℕ}
    (hP : P ⊆ ball 0 (2^B)) (b : ℕ)
    {oracle : Vec n → FixedQuery.Action n} (sep : ∀ q, FixedQuery.Separates P q (oracle q)) :
    match search B b oracle with
    | some x => FixedQuery.realVec x ∈ P
    | none => ∀ z : V n, ¬ ball z ((2^b)⁻¹) ⊆ P := by
  have h := run_correct hn sep (iterations n B b) (start n B)
    (start_positive B) (hP.trans (start_contains B))
  unfold search
  cases e : run oracle (iterations n B b) (start n B) <;> rw [e] at h
  case found => exact h
  case empty =>
    intro z hz
    have hm : z ∈ P := hz (by simp [ball])
    change P = ∅ at h
    rw [h] at hm
    exact hm
  case remaining E =>
    intro z hz
    have hl := det_lower h.1 (hz.trans h.2.1)
    exact (not_le.mpr (h.2.2.trans_lt (cutoff_gap n B b)))
      (Real.log_le_log (by positivity) hl)
  case invalid => contradiction

/-- Choose the larger of two feasible objective values. -/
def best (c x : Vec n) : Option (Vec n) → Option (Vec n)
  | none => some x
  | some y => if c ⬝ᵥ x < c ⬝ᵥ y then some y else some x

def feasible (P : Set (V n)) (out : Option (Vec n)) :=
  ∀ y ∈ out, FixedQuery.realVec y ∈ P

def improves (c : Vec n) (out : Option (Vec n)) (x : V n) :=
  ∀ y ∈ out, FixedQuery.realVec c ⬝ᵥ FixedQuery.realVec y < FixedQuery.realVec c ⬝ᵥ x

open FixedQuery in
lemma best_spec {P : Set (EllipsoidCut.V n)} (c x : Vec n) (out : Option (Vec n))
    (hx : realVec x ∈ P) (ho : feasible P out) :
    feasible P (best c x out) ∧ ∀ z, improves c (best c x out) z →
      realVec c ⬝ᵥ realVec x < realVec c ⬝ᵥ z ∧ improves c out z := by
  cases out with
  | none => simp [feasible,improves,best,hx]
  | some y =>
    have hy := ho y rfl
    simp only [best]
    split
    · rename_i h
      have hm : realVec c ⬝ᵥ realVec x < realVec c ⬝ᵥ realVec y := by
        rw [← cast_dot, ← cast_dot]
        exact_mod_cast h
      refine ⟨by simpa [feasible] using hy, fun z hz => ⟨hm.trans (hz y rfl),hz⟩⟩
    · rename_i h
      have hm : realVec c ⬝ᵥ realVec y ≤ realVec c ⬝ᵥ realVec x := by
        rw [← cast_dot, ← cast_dot]
        exact_mod_cast le_of_not_gt h
      refine ⟨by simpa [feasible] using hx, fun z hz => ⟨hz x rfl,?_⟩⟩
      simpa [improves] using (hm.trans_lt (hz x rfl))

/-- At an inside answer, keep the center as a candidate and continue
with the halfspace of at least as good values. Outside, use the oracle cut. -/
def slide (oracle : Vec n → FixedQuery.Action n) (c : Vec n) :
    ℕ → State n → Option (Vec n)
  | 0, _ => none
  | k+1, E =>
    match oracle E.c with
    | .inside => if c = 0 then some E.c else best c E.c (slide oracle c k (E.update (-c)))
    | .cut a _ => if a = 0 then none else slide oracle c k (E.update a)
    | _ => none

def quality (P : Set (V n)) (c : Vec n) (k : ℕ) (E : State n) (out : Option (Vec n)) :=
  feasible P out ∧ ∀ (z : V n) (r : ℝ), 0 < r → ball z r ⊆ P → ball z r ⊆ E.carrier →
    (∀ x ∈ ball z r, improves c out x) →
      Real.log ((r^2)^n) ≤ E.potential - k * decrease n

lemma center_mem (z : V n) (r : ℝ) : z ∈ ball z r := by simp [ball]; exact sq_nonneg _

theorem slide_spec (hn : 1 < n) {P : Set (V n)}
    {oracle : Vec n → FixedQuery.Action n} (sep : ∀ q, FixedQuery.Separates P q (oracle q))
    (c : Vec n) (k : ℕ) (E : State n) (hp : (realMat E.Q).PosDef) :
    quality P c k E (slide oracle c k E) := by
  induction k generalizing E with
  | zero =>
    refine ⟨by simp [slide,feasible], fun z r hr _ hb _ => ?_⟩
    simp only [Nat.cast_zero,zero_mul,sub_zero]
    exact Real.log_le_log (by positivity) (det_lower hp hb)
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
        obtain ⟨hq,hd,keep⟩ := update_spec hn E hp (neg_ne_zero.mpr hc)
        obtain ⟨hf,hi⟩ := ih _ hq
        obtain ⟨hb,im⟩ := best_spec c E.c _ h hf
        refine ⟨hb,fun z r hr hz he hbetter => ?_⟩
        have hm := fun x hx => im x (hbetter x hx)
        have hkeep : ball z r ⊆ (E.update (-c)).carrier := by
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
        obtain ⟨hq,hd,keep⟩ := update_spec hn E hp ha
        obtain ⟨hf,hi⟩ := ih _ hq
        refine ⟨hf, fun z r hr hz he hbetter => ?_⟩
        have hkeep : ball z r ⊆ (E.update a).carrier :=
          fun x hx => keep x (he hx) ((h.1 x (hz hx)).trans h.2.le)
        have hr' := hi z r hr hz hkeep hbetter
        rw [Nat.cast_succ]
        linarith only [hr',hd]
    all_goals contradiction

def maximize (B b : ℕ) (oracle : Vec n → FixedQuery.Action n) (c : Vec n) :=
  slide oracle c (iterations n B b) (start n B)

theorem maximize_spec (hn : 1 < n) {P : Set (V n)} {B : ℕ}
    (hP : P ⊆ ball 0 (2^B)) (b : ℕ)
    {oracle : Vec n → FixedQuery.Action n} (sep : ∀ q, FixedQuery.Separates P q (oracle q))
    (c : Vec n) :
    feasible P (maximize B b oracle c) ∧
      ∀ z : V n, ball z ((2^b)⁻¹) ⊆ P →
        ∃ x ∈ ball z ((2^b)⁻¹), ¬ improves c (maximize B b oracle c) x := by
  have hs := slide_spec hn sep c (iterations n B b) (start n B) (start_positive B)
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

/-- The ball centered on the segment from x to z with radius scaled by t
is made entirely of convex combinations with first point x. -/
lemma scaled_ball {x z : V n} {r t : ℝ} (ht : 0 < t)
    {u : V n} (hu : u ∈ ball ((1-t) • x + t • z) (t*r)) :
    ∃ y ∈ ball z r, u = (1-t) • x + t • y := by
  let v := u - ((1-t) • x + t • z)
  change v ⬝ᵥ v ≤ (t*r)^2 at hu
  refine ⟨z + t⁻¹ • v, ?_, ?_⟩
  · change ((z+t⁻¹ • v)-z) ⬝ᵥ ((z+t⁻¹ • v)-z) ≤ r^2
    rw [add_sub_cancel_left,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    rw [mul_pow] at hu
    field_simp
    linarith
  · rw [smul_add, smul_inv_smul₀ ht.ne',← add_assoc]
    exact (add_sub_cancel _ _).symm

/-- A quantitative approximation theorem for any separating oracle.
Only B, b and k are needed by the algorithm, not the center of the inner ball.
This is a call bound, not yet a bit bound for all intermediate fractions. -/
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

end EllipsoidCut
