/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import Mathlib

/-! Exercises 1.1 and 1.3. The same four real coordinates are used in every
relaxation. Only the domains imposed on top of (1.18)–(1.21) change. -/
namespace Exercise1_1

def feasible (y a b c : ℝ) : Prop :=
  0 ≤ y ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 1/5 ≤ y+a ∧ 4/5 ≤ y+b ∧ 3/2 ≤ y+c

noncomputable def cost (y a b c : ℝ) : ℝ := 8*y + 3*a + 4*b + 2*c

def integral (x : ℝ) : Prop := ∃ z : ℤ, x = z

def ILP (y a b c : ℝ) : Prop :=
  feasible y a b c ∧ integral y ∧ integral a ∧ integral b ∧ integral c

def MILP1 (y a b c : ℝ) : Prop := feasible y a b c ∧ integral y

def MILP2 (y a b c : ℝ) : Prop := feasible y a b c ∧ integral a ∧ integral b ∧ integral c

/-- An attained minimum and the equality case for every feasible tuple. -/
def UniqueMin (S : ℝ → ℝ → ℝ → ℝ → Prop) (r s t u v : ℝ) : Prop :=
  S r s t u ∧ cost r s t u = v ∧
  ∀ y a b c, S y a b c → v ≤ cost y a b c ∧
    (cost y a b c = v → y = r ∧ a = s ∧ b = t ∧ c = u)

theorem lp : UniqueMin feasible (1/5) 0 (3/5) (13/10) (33/5) := by
  refine ⟨by norm_num [feasible], by norm_num [cost], ?_⟩
  rintro y a b c ⟨_, ha, _, _, h₁, h₂, h₃⟩
  unfold cost
  exact ⟨by linarith, fun h => by refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩

private theorem splitInt {x : ℝ} (hx : integral x) (k : ℤ) :
    x ≤ k ∨ (k : ℝ) + 1 ≤ x := by
  obtain ⟨z, rfl⟩ := hx
  exact_mod_cast (show z ≤ k ∨ k+1 ≤ z by omega)

theorem ilp : UniqueMin ILP 1 0 0 1 10 := by
  refine ⟨⟨by norm_num [feasible], ⟨1, by norm_num⟩, ⟨0, by norm_num⟩,
    ⟨0, by norm_num⟩, ⟨1, by norm_num⟩⟩, by norm_num [cost], ?_⟩
  rintro y a b c ⟨⟨hy, ha, hb, hc, h₁, h₂, h₃⟩, iy, ia, ib, ic⟩
  unfold cost
  rcases splitInt iy 0 with h|h
  · have a1 : 1 ≤ a := by rcases splitInt ia 0 with h'|h' <;> norm_num at * <;> linarith
    have b1 : 1 ≤ b := by rcases splitInt ib 0 with h'|h' <;> norm_num at * <;> linarith
    have c2 : 2 ≤ c := by rcases splitInt ic 1 with h'|h' <;> norm_num at * <;> linarith
    exact ⟨by linarith, fun eq => by exfalso; linarith⟩
  · norm_num at h
    rcases splitInt iy 1 with h'|h' <;> norm_num at h'
    · have c1 : 1 ≤ c := by rcases splitInt ic 0 with he|he <;> norm_num at he <;> linarith
      exact ⟨by linarith, fun eq => by refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
    · exact ⟨by linarith, fun eq => by exfalso; linarith⟩

theorem milp1 : UniqueMin MILP1 0 (1/5) (4/5) (3/2) (34/5) := by
  refine ⟨⟨by norm_num [feasible], ⟨0, by norm_num⟩⟩, by norm_num [cost], ?_⟩
  rintro y a b c ⟨⟨hy, ha, hb, hc, h₁, h₂, h₃⟩, iy⟩
  unfold cost
  rcases splitInt iy 0 with h|h <;> norm_num at h
  · exact ⟨by linarith, fun eq => by refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith⟩
  · exact ⟨by linarith, fun eq => by exfalso; linarith⟩

/-- LP optimum at a branch node, including a primal certificate of attainment. -/
def Node (P : ℝ → ℝ → ℝ → Prop) (r s t u v : ℝ) : Prop :=
  feasible r s t u ∧ P s t u ∧ cost r s t u = v ∧
  ∀ y a b c, feasible y a b c → P a b c → v ≤ cost y a b c

namespace Branch

theorem root : Node (fun _ _ _ => True) (1/5) 0 (3/5) (13/10) (33/5) :=
  ⟨lp.1, trivial, lp.2.1, fun y a b c h _ => (lp.2.2 y a b c h).1⟩

theorem left : Node (fun _ b _ => b ≤ 0) (4/5) 0 0 (7/10) (39/5) := by
  refine ⟨by norm_num [feasible], by norm_num, by norm_num [cost], ?_⟩
  rintro y a b c ⟨_, ha, hb, _, _, h₂, h₃⟩ h
  unfold cost
  linarith

theorem leftLeft : Node (fun _ b c => b ≤ 0 ∧ c ≤ 0) (3/2) 0 0 0 12 := by
  refine ⟨by norm_num [feasible], by norm_num, by norm_num [cost], ?_⟩
  rintro y a b c ⟨_, ha, hb, hc, _, _, h₃⟩ ⟨_, h⟩
  unfold cost
  linarith

theorem leftRight : Node (fun _ b c => b ≤ 0 ∧ 1 ≤ c) (4/5) 0 0 1 (42/5) := by
  refine ⟨by norm_num [feasible], by norm_num, by norm_num [cost], ?_⟩
  rintro y a b c ⟨_, ha, hb, _, _, h₂, _⟩ ⟨h, k⟩
  unfold cost
  linarith

theorem right : Node (fun _ b _ => 1 ≤ b) 0 (1/5) 1 (3/2) (38/5) := by
  refine ⟨by norm_num [feasible], by norm_num, by norm_num [cost], ?_⟩
  rintro y a b c ⟨hy, _, _, _, h₁, _, h₃⟩ h
  unfold cost
  linarith

theorem rightRight : Node (fun a b _ => 1 ≤ b ∧ 1 ≤ a) 0 1 1 (3/2) 10 := by
  refine ⟨by norm_num [feasible], by norm_num, by norm_num [cost], ?_⟩
  rintro y a b c ⟨hy, _, _, _, _, _, h₃⟩ ⟨h, k⟩
  unfold cost
  linarith

theorem rightLeft : Node (fun a b _ => 1 ≤ b ∧ a ≤ 0) (1/5) 0 1 (13/10) (41/5) := by
  refine ⟨by norm_num [feasible], by norm_num, by norm_num [cost], ?_⟩
  rintro y a b c ⟨_, ha, _, _, h₁, _, h₃⟩ ⟨h, k⟩
  unfold cost
  linarith

theorem rightLeftLeft : Node (fun a b c => 1 ≤ b ∧ a ≤ 0 ∧ c ≤ 1) (1/2) 0 1 1 10 := by
  refine ⟨by norm_num [feasible], by norm_num, by norm_num [cost], ?_⟩
  rintro y a b c ⟨_, ha, _, _, _, _, h₃⟩ ⟨h, _, k⟩
  unfold cost
  linarith

theorem rightLeftRight : Node (fun a b c => 1 ≤ b ∧ a ≤ 0 ∧ 2 ≤ c) (1/5) 0 1 2 (48/5) := by
  refine ⟨by norm_num [feasible], by norm_num, by norm_num [cost], ?_⟩
  rintro y a b c ⟨_, ha, _, _, h₁, _, _⟩ ⟨h, k, l⟩
  unfold cost
  linarith

end Branch

open Branch

/-- Exercise 1.3. Branch first on x₂, then on x₃ (left) or x₁ (right),
and finally on x₃ at the right-left node. Four leaves are strictly worse. -/
theorem milp2_branch_and_bound : UniqueMin MILP2 (4/5) 0 0 1 (42/5) := by
  refine ⟨⟨leftRight.1, ⟨0, by norm_num⟩, ⟨0, by norm_num⟩,
    ⟨1, by norm_num⟩⟩, leftRight.2.2.1, ?_⟩
  rintro y a b c ⟨hf, ia, ib, ic⟩
  have prune (h : 42/5 < cost y a b c) :
      42/5 ≤ cost y a b c ∧ (cost y a b c = 42/5 → y = 4/5 ∧ a = 0 ∧ b = 0 ∧ c = 1) :=
    ⟨h.le, fun eq => (h.ne eq.symm).elim⟩
  rcases splitInt ib 0 with h|h <;> norm_num at h
  · rcases splitInt ic 0 with k|k <;> norm_num at k
    · exact prune (lt_of_lt_of_le (by norm_num : (42:ℝ)/5 < 12)
        (leftLeft.2.2.2 y a b c hf ⟨h, k⟩))
    · refine ⟨leftRight.2.2.2 y a b c hf ⟨h, k⟩, ?_⟩
      obtain ⟨_, ha, hb, _, _, h₂, _⟩ := hf
      unfold cost
      intro eq
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rcases splitInt ia 0 with k|k <;> norm_num at k
    · rcases splitInt ic 1 with l|l <;> norm_num at l
      · exact prune (lt_of_lt_of_le (by norm_num : (42:ℝ)/5 < 10)
          (rightLeftLeft.2.2.2 y a b c hf ⟨h, k, l⟩))
      · exact prune (lt_of_lt_of_le (by norm_num : (42:ℝ)/5 < 48/5)
          (rightLeftRight.2.2.2 y a b c hf ⟨h, k, l⟩))
    · exact prune (lt_of_lt_of_le (by norm_num : (42:ℝ)/5 < 10)
        (rightRight.2.2.2 y a b c hf ⟨h, k⟩))

end Exercise1_1
