/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.Family
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_claim_2

/-! Optimization to separation for families of polytopes containing the
origin in their interior. Coordinate version of the bipolar argument. -/
namespace EllipsoidCut.Grid
open EncodingSize
open scoped Matrix
variable {n m : ℕ}

def dual (P : Set (V n)) := {u : V n | ∀ x ∈ P, u ⬝ᵥ x ≤ 1}

lemma dual_eq {P : Set (V n)} {v : Fin m → Vec n}
    (e : P = convexHull ℝ (Set.range fun i => FixedQuery.realVec (v i))) :
    dual P = rational_matrix_polyhedron (Matrix.of v) (fun _ => 1) := by
  ext x
  rw [mem_rational_matrix_polyhedron]
  constructor
  · intro h i
    change FixedQuery.realVec (v i) ⬝ᵥ x ≤ ((1:ℚ):ℝ)
    rw [Rat.cast_one,dotProduct_comm]
    exact h _ (by rw [e]; exact subset_convexHull ℝ _ ⟨i,rfl⟩)
  · intro h y hy
    rw [e] at hy
    change y ∈ {y : V n | x ⬝ᵥ y ≤ 1}
    apply convexHull_min _ _ hy
    · rintro _ ⟨i,rfl⟩
      change x ⬝ᵥ FixedQuery.realVec (v i) ≤ 1
      rw [dotProduct_comm,← Rat.cast_one (α:=ℝ)]
      exact h i
    · intro u hu w hw a b ha hb hab
      simp only [Set.mem_setOf_eq,dotProduct_add,dotProduct_smul,smul_eq_mul] at *
      exact (add_le_add (mul_le_mul_of_nonneg_left hu ha)
        (mul_le_mul_of_nonneg_left hw hb)).trans_eq (by rw [← add_mul,hab,one_mul])

lemma dual_interior {P : Set (V n)} {v : Fin m → Vec n}
    (e : P = convexHull ℝ (Set.range fun i => FixedQuery.realVec (v i))) :
    (0:V n) ∈ interior (dual P) := by
  let S := fun i => {x : V n | FixedQuery.realVec (v i) ⬝ᵥ x < 1}
  have h : IsOpen (⋂ i, S i) := isOpen_iInter_of_finite (fun i =>
    isOpen_lt (by unfold dotProduct; fun_prop) continuous_const)
  have hs : (⋂ i, S i) ⊆ dual P := by
    rw [dual_eq e]
    intro x hx
    apply (mem_rational_matrix_polyhedron _ _ _).mpr
    intro i
    change FixedQuery.realVec (v i) ⬝ᵥ x ≤ ((1:ℚ):ℝ)
    rw [Rat.cast_one]
    exact (show FixedQuery.realVec (v i) ⬝ᵥ x < 1 from Set.mem_iInter.mp hx i).le
  exact interior_maximal hs h (by simp [S])

lemma dual_bounded {P : Set (V n)} (h0 : (0:V n) ∈ interior P) :
    Bornology.IsBounded (dual P) := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  refine isBounded_iff_forall_norm_le.mpr ⟨1/(r/2),fun x hx =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_)⟩
  have h (t : ℝ) (ht : |t| ≤ r/2) : x i*t ≤ 1 := by
    have hm : Pi.single i t ∈ P := by
      apply hs
      rw [Metric.mem_ball,dist_zero_right]
      apply lt_of_le_of_lt _ (show r/2 < r by linarith)
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro j
      by_cases hj : j = i
      · subst j; simpa using ht
      · simp [hj]; positivity
    simpa using hx _ hm
  rw [Real.norm_eq_abs,le_div_iff₀ (by positivity)]
  have hp := h (r/2) (by rw [abs_of_pos (by positivity)])
  have hn := h (-(r/2)) (by rw [abs_neg,abs_of_pos (by positivity)])
  rcases le_total 0 (x i) with h | h
  · rwa [abs_of_nonneg h]
  · rw [abs_of_nonpos h]; linarith

open scoped Polar in
lemma euclidean_dual (P : Set (V n)) :
    Set.toEuclidean (dual P) = (Set.toEuclidean P)* := by
  rw [toEuclidean_eq_toLpImage,toEuclidean_eq_toLpImage]
  ext x
  rw [Set.mem_polar_iff_dotProduct]
  constructor
  · rintro ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
    exact hy z hz
  · intro h
    exact ⟨x,fun z hz => h _ ⟨z,hz,rfl⟩,rfl⟩

open scoped Polar in
lemma bidual (P : Set (V n)) (hp : is_polyhedron P) (h0 : (0:V n) ∈ P) :
    dual (dual P) = P := by
  have he := euclidean_dual (dual P)
  rw [euclidean_dual P,polyhedron_polar_polar_eq_self P hp h0,
    toEuclidean_eq_toLpImage,toEuclidean_eq_toLpImage] at he
  ext x
  have hx := Set.ext_iff.mp he (WithLp.toLp 2 x)
  simpa using hx

theorem dual_family {ι : Type*} {len dim : ι → ℕ} {P : ∀ i, Set (V (dim i))}
    (h : IsWellDescribedFamily len dim P) (hb : ∀ i, Bornology.IsBounded (P i)) :
    IsWellDescribedFamily len dim (fun i => dual (P i)) ∧
    ∀ i, (0:V (dim i)) ∈ interior (dual (P i)) := by
  obtain ⟨π,hπ⟩ := family_generators h
  obtain ⟨_,hh⟩ := (isWellDescribedFamily_iff len dim P).mp h
  constructor
  · refine (isWellDescribedFamily_iff _ _ _).mpr ⟨π+Polynomial.C (rational 1),fun i => ?_⟩
    obtain ⟨m,v,e,hw,_⟩ := hπ i (hb i)
    refine ⟨(hh i).1,m,Matrix.of v,fun _ => 1,dual_eq e,fun j k => ?_,fun _ => ?_⟩
    · rw [Polynomial.eval_add]
      exact ((coord_bits _ _).trans (hw j)).trans (Nat.le_add_right _ _)
    · rw [Polynomial.eval_add,Polynomial.eval_C]
      exact Nat.le_add_left _ _
  · intro i
    obtain ⟨m,v,e,_⟩ := hπ i (hb i)
    exact dual_interior e

end EllipsoidCut.Grid

namespace EllipsoidCut.Grid
open EncodingSize
open scoped Matrix
variable {n : ℕ}

lemma post_dual {P : Set (V n)} (q x : Vec n) (hx : FixedQuery.Optimizes P q (.vertex x)) :
    FixedQuery.Separates (dual P) q (polarPost (.vertex x,q ⬝ᵥ x)).1 := by
  simp only [polarPost,QueryBits.lt_iff]
  split
  · rename_i h
    refine ⟨fun z hz => ?_,?_⟩
    · rw [dotProduct_comm,Rat.cast_one]
      exact hz _ hx.1
    · rw [dotProduct_comm,← FixedQuery.cast_dot]
      exact_mod_cast h
  · rename_i h
    intro z hz
    apply (hx.2 z hz).trans
    rw [← FixedQuery.cast_dot]
    exact_mod_cast le_of_not_gt h

lemma via_polar {P : Set (V n)} (hc : IsCompact P) (hne : P.Nonempty)
    (s : LinearOptimizationSolver P) (q : Vec n) :
    FixedQuery.Separates (dual P) q (oracle (.viaPolar s.program) q) := by
  have h := (attainingOptimizer hc hne s).correct q
  change Attains _ _ (s.program.eval q) at h
  simp only [oracle,SeparationCode.run,polarRun,FixedQuery.Plan.run_correct]
  cases e : s.program.eval q <;> rw [e] at h
  case vertex x => exact post_dual q x (e ▸ s.correct q)
  all_goals contradiction

lemma reconstruct_size {N : ℕ} {s : Fin (n+1) → Option ℚ}
    {x : Vec n} {v : ℚ} (h : (reconstruct N s).1 = some (x,v)) :
    rationalVector x + rational v ≤ (reconstruct N s).2 := by
  unfold reconstruct at h ⊢
  split at h <;> rename_i he
  · rw [dif_pos he]
    cases h
    dsimp only
    apply Nat.add_le_add_right
    apply le_trans _ (Nat.le_add_left _ _)
    rw [rationalVector_eq_sum]
    exact Finset.sum_le_sum fun i _ => Nat.le_add_left _ _
  · contradiction

lemma conversion_size {r : Parameters} {L : ℕ} {p : SeparationCode n} {c x : Vec n} {v : ℚ}
    (h : (convertPlan r L p c).1 = some (x,v)) :
    rationalVector x+rational v ≤ (convertPlan r L p c).2 := by
  simp only [convertPlan,batch] at h ⊢
  exact (reconstruct_size h).trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))

/-- Execute the original optimizer at each polar separation call. Only
the returned point and score enter the final comparison. -/
def reverse (r : Parameters) (L : ℕ) (p : FixedQuery.Plan n) (q : Vec n) :=
  let z := convertPlan r L (.viaPolar p) q
  match z.1 with
  | none => ((.inside : FixedQuery.Action n), z.2+1)
  | some (x,v) =>
    let y := polarPost (.vertex x,v)
    (y.1,z.2+y.2)

lemma reverse_cost {r : Parameters} {L : ℕ} {p : FixedQuery.Plan n} {q x : Vec n}
    {v : ℚ} (h : (convertPlan r L (.viaPolar p) q).1 = some (x,v))
    (π : Polynomial ℕ) {S : ℕ} (hs : (convertPlan r L (.viaPolar p) q).2 ≤ π.eval S) :
    (reverse r L p q).2 ≤ (polarPoly π).eval S := by
  have ht := (conversion_size h).trans hs
  have hu := (QueryBits.lt_cost_le 1 v).trans (QueryBits.bound_mono
    (Nat.add_le_add_left (show rational v ≤ π.eval S by omega) (rational 1)))
  simp only [reverse,h,polarPost,polarPoly,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_ofNat]
  unfold QueryBits.bound at hu
  split <;> dsimp only <;> omega

/-- The reverse reduction on families in which the origin is interior.
The polar's well-describedness follows from the original vertex bound.
No polar solver or polar description is an extra argument. -/
theorem family_separation {ι : Type*} {len dim : ι → ℕ}
    {P : ∀ i, Set (V (dim i))} (h : IsWellDescribedFamily len dim P)
    (hb : ∀ i, Bornology.IsBounded (P i))
    (hz : ∀ i, (0:V (dim i)) ∈ interior (P i))
    (s : ∀ i, LinearOptimizationSolver (P i)) (π : Polynomial ℕ)
    (speed : ∀ i q, ((s i).program.run q).2 ≤ π.eval (len i+rationalVector q)) :
    ∃ r : Parameters, ∃ p : Polynomial ℕ, ∀ i, 1 < dim i → ∀ q : Vec (dim i),
      FixedQuery.Separates (P i) q (reverse r (len i) (s i).program q).1 ∧
      (reverse r (len i) (s i).program q).2 ≤ p.eval (len i+rationalVector q) := by
  obtain ⟨hd,hi⟩ := dual_family h hb
  obtain ⟨_,hh⟩ := (isWellDescribedFamily_iff len dim P).mp h
  have h0 (i : ι) : (0:V (dim i)) ∈ P i := interior_subset (hz i)
  have hcomp (i : ι) : IsCompact (P i) := by
    obtain ⟨_,m,A,b,e,_⟩ := hh i
    rw [e]
    exact compact_matrix A b (by rw [← e]; exact hb i)
  have hpoly (i : ι) : is_polyhedron (P i) := by
    obtain ⟨_,m,A,b,e,_⟩ := hh i
    exact is_polyhedron_iff.mpr ⟨m,A.map (Rat.castHom ℝ),fun j => (b j:ℝ),e⟩
  obtain ⟨r,p,hp⟩ := coded_optimization hd (fun i => .viaPolar (s i).program)
    (fun i => via_polar (hcomp i) ⟨0,h0 i⟩ (s i)) (polarPoly π)
    (fun i q => polarRun_uniform π _ _ _ (speed i q))
  refine ⟨r,polarPoly p,fun i hn q => ?_⟩
  obtain ⟨x,hx,ho,hc⟩ := hp i hn (dual_bounded (hz i)) ⟨0,hi i⟩ q
  refine ⟨?_,reverse_cost hx p hc⟩
  have hs := post_dual q x ho
  rw [bidual (P i) (hpoly i) (h0 i)] at hs
  simp only [reverse,hx]
  exact hs

end EllipsoidCut.Grid
