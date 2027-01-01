/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import ReasLib.Optimization.BFGS.ProjectionRun
import ReasLib.Optimization.BFGS.LevelChoice

open Filter Topology Asymptotics
namespace BFGS
open Projection Level

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (Module.finrank ℝ V = 2)]

structure Levels (o : ℕ → Orientation ℝ V (Fin 2)) (g x : ℕ → V)
    (δ p : ℕ → ℝ) (η : ℝ) (ω : ℝ → ℝ) : Prop extends ProjectionRun o g x δ p where
  init : δ 0 = η
  pos : ∀ k, 0 < δ k
  dec : StrictAnti δ
  odd : ∀ k, k % 2 = 1 → δ k < p k / 2 ∧ δ k ≤ ‖g (k + 1)‖ ^ (k + 1)
  even : ∀ k, 0 < k → k % 2 = 0 → ∀ t, 0 < t → t ≤ 2 * ‖g (k + 1)‖ → ω t ≤ δ k ^ 2

private theorem step_pos (o : Orientation ℝ V (Fin 2)) {v : V} (hv : v ≠ 0)
    {p d : ℝ} (hne : d ≠ p) : step o v p d ≠ 0 := by
  apply norm_pos_iff.mp
  rw [step_norm]
  exact mul_pos (div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by positivity))
    (norm_pos_iff.mpr hv)

theorem construct_levels (o : ℕ → Orientation ℝ V (Fin 2)) (ho : ∀ k, o (k + 1) = -o k)
    (v : V) (hv : v ≠ 0) {η : ℝ} (hη : 0 < η)
    {ω : ℝ → ℝ} (hw : Tendsto ω (𝓝[>] 0) (𝓝 0)) :
    ∃ g x δ p, g 0 = v ∧ Levels o g x δ p η ω := by
  classical
  let S := {s : V × ℝ // s.1 ≠ 0 ∧ 0 < s.2}
  have chooseStep (k : ℕ) (s : S) :
      ∃ d, 0 < d ∧ d < s.val.2 ∧
        (k % 2 = 1 → d < s.val.2 / 2 ∧ d ≤ nextNorm ‖s.val.1‖ s.val.2 d ^ (k + 1)) ∧
        (k % 2 = 0 → ∀ t, 0 < t → t ≤ 2 * nextNorm ‖s.val.1‖ s.val.2 d → ω t ≤ d ^ 2) := by
    have hp := s.property.2
    have hg := norm_pos_iff.mpr s.property.1
    by_cases h : k % 2 = 1
    · obtain ⟨d, hd, hu, hb⟩ := odd_choice hg hp k
      exact ⟨d, hd, by linarith, fun _ => ⟨hu, hb⟩, fun he => by omega⟩
    · obtain ⟨d, hd, hu, hb⟩ := even_choice hg hp hw
      exact ⟨d, hd, hu, fun he => (h he).elim, fun _ => hb⟩
  choose D hD using chooseStep
  let advance (i : ℕ) (s : S) : S :=
    ⟨(step (o (i + 1)) s.val.1 s.val.2 (D (i + 1) s), D (i + 1) s),
      step_pos _ s.property.1 (hD (i + 1) s).2.1.ne, (hD (i + 1) s).1⟩
  let a : ℕ → S := Nat.rec (motive := fun _ => S)
    ⟨(step (o 0) v 0 η, η), step_pos _ hv hη.ne', hη⟩ advance
  let g : ℕ → V := fun k => Nat.casesOn k v (fun i => (a i).val.1)
  let δ := fun i => (a i).val.2
  let p : ℕ → ℝ := fun k => Nat.casesOn k 0 δ
  let x := fun i => point (o i) (g i) (δ i)
  have hg (k : ℕ) : g k ≠ 0 := by
    cases k with
    | zero => exact hv
    | succ i => exact (a i).property.1
  have hc (k : ℕ) : g (k + 1) = step (o k) (g k) (p k) (δ k) := by cases k <;> rfl
  have hdec (i : ℕ) : δ (i + 1) < δ i := (hD (i + 1) (a i)).2.1
  have hn (i : ℕ) : ‖g (i + 2)‖ = nextNorm ‖(a i).val.1‖ (a i).val.2 (D (i + 1) (a i)) := by
    rw [hc (i + 1), step_norm, abs_of_neg (sub_neg.mpr (show δ (i + 1) < p (i + 1) from hdec i)),
      neg_sub]
    rfl
  refine ⟨g, x, δ, p, rfl, ⟨⟨ho, hv, rfl, fun _ => rfl, fun k => (a k).property.2.le,
    ?_, fun _ => rfl, ?_⟩, rfl, fun k => (a k).property.2, strictAnti_nat_of_succ_lt hdec, ?_, ?_⟩⟩
  · rintro (_|i)
    · exact hη.ne'
    · exact (hdec i).ne
  · intro k
    rw [hc k]
    exact (projection _ _ _ _ (hg k)).symm
  · rintro (_|i) he
    · omega
    rw [hn i]
    exact (hD (i + 1) (a i)).2.2.1 he
  · rintro (_|i) hi he
    · omega
    rw [hn i]
    exact (hD (i + 1) (a i)).2.2.2 he

end BFGS
