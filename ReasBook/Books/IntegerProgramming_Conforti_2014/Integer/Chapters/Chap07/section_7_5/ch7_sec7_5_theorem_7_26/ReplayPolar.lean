/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.ReplayTournament

/-! The recovered tests characterize all valid inequalities by the
point-plus-cone representation, with no pointedness assumption. -/
namespace EllipsoidCut.Grid.Replay
open EncodingSize FixedQuery Homogeneous
open scoped Matrix Pointwise
variable {n m k t : ℕ}

def support (P : Set (V n)) :=
  {u : V (n+1) | ∀ x ∈ P, u 0 + rest u ⬝ᵥ x ≤ 1}

def Original (P : Set (V n)) (p : Plan n) :=
  ∃ k t : ℕ, ∃ v : Fin k → Vec n, ∃ r : Fin t → Vec n,
    P = convexHull ℝ (Set.range fun i => realVec (v i)) +
      finitely_generated_cone (fun i => realVec (r i)) ∧ p = FixedQuery.optimize v r

lemma ray_pair (a : Vec n) (u : V (n+1)) :
    realVec (rayRow a) ⬝ᵥ u = rest u ⬝ᵥ realVec a := by
  rw [dotProduct_comm (rest u)]
  simp [realVec,rayRow,rest,dotProduct,Fin.sum_univ_succ]

lemma valid {P : Set (V n)} (v : Fin k → Vec n) (r : Fin t → Vec n) (i : Fin k)
    (h : P = convexHull ℝ (Set.range fun i => realVec (v i)) +
      finitely_generated_cone (fun i => realVec (r i))) :
    support P = coneTests v r (List.finRange t) := by
  ext u
  simp only [support,coneTests,tests,Set.mem_setOf_eq,List.mem_finRange,forall_const,
    pair,ray_pair,Rat.cast_zero,Rat.cast_one]
  constructor
  · intro hu
    refine ⟨fun j => hu _ (listedVertex_mem_polyhedron v r h j),fun j => ?_⟩
    have hx := listedVertex_mem_polyhedron v r h i
    apply Slack.slope (u:=u 0+rest u ⬝ᵥ realVec (v i)) (w:=1)
    intro a ha
    have ht := hu _ (feasibleAddSmulListedRay v r h hx j ha)
    rw [dotProduct_add,dotProduct_smul,smul_eq_mul,← add_assoc] at ht
    exact ht
  · rintro ⟨hv,hr⟩ x hx
    rw [h] at hx
    obtain ⟨y,hy,z,hz,rfl⟩ := Set.mem_add.mp hx
    obtain ⟨a,ha,hs,he⟩ := mem_convexHull_range_iff_exists_barycentric_weights.mp hy
    obtain ⟨b,hb,hf⟩ := mem_finitely_generated_cone_iff.mp hz
    have hy' : rest u ⬝ᵥ y ≤ 1-u 0 := by
      calc
        _ = ∑ j, a j * (rest u ⬝ᵥ realVec (v j)) := by
          rw [he]; simp [dotProduct_sum,dotProduct_smul]
        _ ≤ ∑ j, a j * (1-u 0) := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (by linarith [hv j]) (ha j)
        _ = _ := by rw [← Finset.sum_mul,hs,one_mul]
    have hz' : rest u ⬝ᵥ z ≤ 0 := by
      rw [hf]
      simp only [dotProduct_sum,dotProduct_smul,smul_eq_mul]
      exact Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hb j) (hr j)
    rw [dotProduct_add]
    linarith

lemma decode_spec {P : Set (V n)} {p : Plan n} {U : ℕ} (h : Original P p)
    (hn : n ≤ U) (hu : (p.run 0).2 ≤ U) : Good (support P) p U := by
  obtain ⟨k,t,v,r,he,rfl⟩ := h
  unfold FixedQuery.optimize at hu ⊢
  split at hu <;> rename_i hk
  · rw [dif_pos hk,valid v r ⟨0,hk⟩ he]
    exact rays_path _ _ _ _ hu
  · have hp : P = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨j⟩ := nonemptyVertexIndexOfRepresentation v r he hx
      exact hk (Nat.zero_lt_of_lt j.isLt)
    have hs : support P = Set.univ := by ext; simp [hp,support]
    rw [dif_neg hk,hs]
    exact ⟨nil _ _,by simp only [decode,Plan.run,Action.write,one_mul,unitCost]; omega⟩

lemma polar_region (P : Set (V n)) :
    polar P = Truncate.region (support P) 0 := by
  ext; simp [polar,Truncate.region,box,support,and_comm]

lemma polar_ne (P : Set (V n)) : (polar P).Nonempty := by
  exact ⟨0,fun _ => by simp,fun _ _ => by simp [rest,dotProduct]⟩

end EllipsoidCut.Grid.Replay
