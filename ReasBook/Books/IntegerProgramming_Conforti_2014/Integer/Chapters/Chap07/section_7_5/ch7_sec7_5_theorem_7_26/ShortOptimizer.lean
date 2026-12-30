/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.Line
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_claim_1
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_7.ch1_sec1_7_exercise_1_9.LinearSystem

/-! Force short replies even when the optimizer can choose arbitrary points of a face. -/
namespace EllipsoidCut.Grid.Frame
open EncodingSize FixedQuery
open scoped Matrix
variable {n : ℕ}


structure Body (P : Set (V n)) (H : ℕ) : Prop where
  compact : IsCompact P
  convex : Convex ℝ P
  full : (interior P).Nonempty
  bound : P ⊆ ball 0 (2^(n+H))
  generators : ∃ m : ℕ, ∃ v : Fin m → Vec n,
    P = convexHull ℝ (Set.range fun i => realVec (v i)) ∧ ∀ i, rationalVector (v i) ≤ H

lemma inject {x y : Vec n} (h : realVec x = realVec y) : x = y :=
  funext fun i => Rat.cast_injective (congrFun h i : (x i:ℝ) = (y i:ℝ))

lemma unique {P : Set (V n)} {H : ℕ} (h : Body P H) (c x : Vec n)
    (hx : Optimizes P (weights c (scale (denom c) (n+H) H) n) (.vertex x)) :
    Optimizes P c (.vertex x) ∧ rationalVector x ≤ H := by
  obtain ⟨m,v,e,w⟩ := h.generators
  let N := scale (denom c) (n+H) H
  let u := weights c N n
  have mem (i : Fin m) : realVec (v i) ∈ P := by
    rw [e]
    exact subset_convexHull ℝ _ ⟨i,rfl⟩
  have ne : (Finset.univ : Finset (Fin m)).Nonempty := by
    by_contra hn
    have he : (Set.range fun i => realVec (v i)) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨i,_⟩
      exact hn ⟨i,Finset.mem_univ i⟩
    have hm := hx.1
    rw [e,he,convexHull_empty] at hm
    exact hm
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => u ⬝ᵥ v j) ne
  have hi' (j) := hi j (Finset.mem_univ j)
  have allmax (i : Fin m) := common_max (i:=i) (c:=c) (B:=n+H) w (fun j => coord_bound (h.bound (mem j)))
  have hm := allmax i hi'
  have eq (j : Fin m) (hj : u ⬝ᵥ v i ≤ u ⬝ᵥ v j) : v j = v i := by
    have hj' := allmax j (fun t => (hi' t).trans hj)
    have ea (k : ℕ) (hk : k ≤ n) : weights c N k ⬝ᵥ v j = weights c N k ⬝ᵥ v i :=
      le_antisymm (hm k hk j) (hj' k hk i)
    funext t
    have ht := ea (t.val+1) t.isLt
    rw [weights,adjust_score,adjust_score,ea t.val t.isLt.le] at ht
    exact add_left_cancel ht
  let M := realVec u ⬝ᵥ realVec (v i)
  let S := {z : V n | realVec u ⬝ᵥ z ≤ M ∧ (M ≤ realVec u ⬝ᵥ z → z = realVec (v i))}
  have sub : P ⊆ S := by
    rw [e]
    apply convexHull_min
    · rintro _ ⟨j,rfl⟩
      simp only [S,Set.mem_setOf_eq,M,← cast_dot]
      exact ⟨by exact_mod_cast hi' j,fun hle => congrArg realVec (eq j (by exact_mod_cast hle))⟩
    · rw [convex_iff_forall_pos]
      intro z hz y hy a b ha hb hab
      simp only [S,Set.mem_setOf_eq,dotProduct_add,dotProduct_smul,smul_eq_mul] at hz hy ⊢
      have l := mul_le_mul_of_nonneg_left hz.1 ha.le
      have r := mul_le_mul_of_nonneg_left hy.1 hb.le
      have E : a*M+b*M=M := by rw [← add_mul,hab,one_mul]
      refine ⟨(add_le_add l r).trans_eq E,fun hle => ?_⟩
      rw [hz.2 ((mul_le_mul_iff_right₀ ha).mp (by linarith only [hle,E,r])),
        hy.2 ((mul_le_mul_iff_right₀ hb).mp (by linarith only [hle,E,l])),← add_smul,hab,one_smul]
  have ex := inject ((sub hx.1).2 (hx.2 _ (mem i)))
  subst x
  refine ⟨⟨mem i,fun z hz => ?_⟩,w i⟩
  change z ∈ {y | realVec c ⬝ᵥ y ≤ realVec c ⬝ᵥ realVec (v i)}
  rw [e] at hz
  refine convexHull_min ?_ ?_ hz
  · rintro _ ⟨j,rfl⟩
    simp only [Set.mem_setOf_eq,← cast_dot]
    exact_mod_cast (show c ⬝ᵥ v j ≤ c ⬝ᵥ v i from hm 0 (Nat.zero_le _) j)
  · intro y hy z hz a b ha hb hab
    simp only [Set.mem_setOf_eq,dotProduct_add,dotProduct_smul,smul_eq_mul] at hy hz ⊢
    exact (add_le_add (mul_le_mul_of_nonneg_left hy ha)
      (mul_le_mul_of_nonneg_left hz hb)).trans_eq (by rw [← add_mul,hab,one_mul])

def ask (H : ℕ) (p : Plan n) (c : Vec n) : Vec n × ℕ :=
  let a := objectives c (scale (denom c) (n+H) H) n
  let z := p.run a.1
  let x := match z.1.1 with | .vertex y => y | _ => 0
  (x,batchSetup n (n+H) 0 H (rationalVector c)+a.2+z.2+rationalVector x)

theorem ask_spec {P : Set (V n)} {H : ℕ} (h : Body P H) (s : LinearOptimizationSolver P)
    (c : Vec n) :
    Optimizes P c (.vertex (ask H s.program c).1) ∧ rationalVector (ask H s.program c).1 ≤ H := by
  let u := weights c (scale (denom c) (n+H) H) n
  have ha := (attainingOptimizer h.compact (h.full.mono interior_subset) s).correct u
  change Attains _ _ (s.program.eval u) at ha
  have he := (obj_spec c (n+H) H n le_rfl).1
  simp only [ask,he,Plan.run_correct]
  change Optimizes _ _ (.vertex (match s.program.eval u with | .vertex y => y | _ => 0)) ∧ _
  cases e : s.program.eval u <;> rw [e] at ha
  case vertex x =>
    exact unique h c x (e ▸ s.correct u)
  all_goals contradiction

def askCost (π : Polynomial ℕ) (n L H C : ℕ) :=
  let B := n+H
  batchCost n B 0 H C 0 + π.eval (L+weightBits n C B H) + H

lemma ask_le {H L C : ℕ} {P : Set (V n)} (h : Body P H) (s : LinearOptimizationSolver P)
    (π : Polynomial ℕ) (speed : ∀ q, (s.program.run q).2 ≤ π.eval (L+rationalVector q))
    {c : Vec n} (hc : rationalVector c ≤ C) :
    (ask H s.program c).2 ≤ askCost π n L H C := by
  let B := n+H
  have hw : weightBits n (rationalVector c) B H ≤ weightBits n C B H := by
    unfold weightBits
    gcongr
  have h1 : batchSetup n B 0 H (rationalVector c) ≤ batchSetup n B 0 H C := by
    unfold batchSetup scaleBits rounds iterations precisionBits
    dsimp only
    gcongr
  have h2 : objCost n (rationalVector c) B H ≤ objCost n C B H := by
    unfold objCost bumpWidth scaleBits Cell.cap QueryBits.bound
    dsimp only
    gcongr
  obtain ⟨he,ha⟩ := obj_spec c B H n le_rfl
  have hu := (speed _).trans (poly_mono π (Nat.add_le_add_left
    ((weights_size c B H n le_rfl).trans hw) L))
  refine Nat.add_le_add (Nat.add_le_add ?_ (by rw [he]; exact hu)) (ask_spec h s c).2
  unfold batchCost
  dsimp only
  apply le_trans _ (Nat.le_add_right _ _)
  apply Nat.add_le_add h1
  rw [Nat.succ_mul]
  exact (ha.trans h2).trans ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _))

end EllipsoidCut.Grid.Frame
