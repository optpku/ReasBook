/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_example_7_23.Interior

namespace Subtour723.PhaseI
open FixedQuery EncodingSize EllipsoidCut.Grid Homogeneous
variable {n m : ℕ}

/-- Test a minimum cut against the new right-hand side 2−3t. The local
tests have already certified all capacities before running the contraction. -/
def finish (E : Edges n m) (q : Fin (m+1) → ℚ) : Action (m+1) × ℕ :=
  if 2 ≤ n then
    let c := minCut E (tail q)
    let a := checkRows q [lower (cut E c.1)]
    (a.1,scans n (m+1) + c.2 + a.2)
  else (.inside,scans n (m+1))

lemma finish_spec (E : Edges n m) (q : Fin (m+1) → ℚ)
    (h : ∀ r ∈ localRows E, Holds r (realVec q)) :
    Separates (body E) q (finish E q).1 ∧
    (finish E q).2 ≤ finalBits n (m+1) (rationalVector q) := by
  unfold finish
  split
  next hn =>
    have hx (i : Fin m) : 0 ≤ tail q i := by
      have hi : 0 ≤ (tail q i : ℝ) := (((local_iff E _).mp h).1 i.succ).1
      exact_mod_cast hi
    obtain ⟨hb,ht⟩ := minCut_spec E (tail q) hx
    have hm := hb hn
    have cost : (minCut E (tail q)).2 ≤
        scans n (m+1) + n * roundBits n (m+1) (rationalVector q) := by
      apply ht.trans
      have hq := tail_bits q
      unfold roundBits stepBits compareBits scans QueryBits.bound
      dsimp only
      gcongr <;> omega
    refine ⟨tests_spec _ _ ?_ ?_,?_⟩
    · intro r hr z hz
      rw [List.mem_singleton.mp hr]
      exact hz.2 _ hm.proper
    · intro hh
      refine ⟨h,fun c hc => ?_⟩
      have hb := (lower_iff _ _).mp (hh _ (List.mem_singleton_self _))
      rw [lower_iff]
      apply le_trans hb
      apply add_le_add_left
      rw [show rest (realVec q) = realVec (tail q) from rfl,total_cast,total_cast]
      exact_mod_cast hm.least c hc
    · apply Nat.add_le_add (Nat.add_le_add le_rfl cost)
      simpa only [List.length_singleton,one_mul] using tests_cost q
        [lower (cut E (minCut E (tail q)).1)] (by
          intro r hr
          rw [List.mem_singleton.mp hr]
          exact short_small (lower_short _))
  next hn =>
    refine ⟨⟨h,?_⟩,by unfold finalBits; dsimp; omega⟩
    rintro c ⟨u,_,v,_,hne⟩
    have e : u = v := by omega
    exact (hne (congrArg c e)).elim

/-- Charge the original graph read, the query, and 2(m+1)+2n local rows.
The extra slack coordinate is not an input edge. -/
def prepare (n m l : ℕ) :=
  graphBits n m + l + ((m+1)+(m+1)+n+n+1)*scans n (m+1)

def run (E : Edges n m) (q : Fin (m+1) → ℚ) : Action (m+1) × ℕ :=
  let a := checkRows q (localRows E)
  let w := prepare n m (rationalVector q) + a.2
  match a.1 with
  | .inside =>
    let b := finish E q
    (b.1,w+b.2)
  | t => (t,w)

theorem run_spec (E : Edges n m) (q : Fin (m+1) → ℚ) :
    Separates (body E) q (run E q).1 ∧
    (run E q).2 ≤ budget n (m+1) (rationalVector q) := by
  let P := {z | ∀ r ∈ localRows E, Holds r z}
  have h := tests_spec (P:=P) q (localRows E) (fun r hr _ hz => hz r hr) id
  have ht := tests_cost q (localRows E) (fun r hr => short_small (local_short E r hr))
  rw [show (localRows E).length = (m+1)+(m+1)+n+n by simp [localRows,Nat.add_assoc]] at ht
  have hs : prepare n m (rationalVector q) ≤ setup n (m+1) (rationalVector q) := by
    unfold prepare setup graphBits
    gcongr <;> omega
  unfold run budget
  dsimp only
  cases e : (checkRows q (localRows E)).1 <;> rw [e] at h
  case inside =>
    obtain ⟨ok,hb⟩ := finish_spec E q h
    exact ⟨ok,Nat.add_le_add (Nat.add_le_add hs ht) hb⟩
  case cut a b =>
    exact ⟨⟨fun z hz => h.1 z hz.1,h.2⟩,(Nat.add_le_add hs ht).trans (Nat.le_add_right _ _)⟩
  all_goals contradiction

theorem written (E : Edges n m) (q : Fin (m+1) → ℚ) {a : Fin (m+1) → ℚ} {b : ℚ}
    (h : (run E q).1 = .cut a b) : rationalVector a ≤ (run E q).2 := by
  unfold run at *
  dsimp only at h ⊢
  cases e : (checkRows q (localRows E)).1 <;> rw [e] at h <;> dsimp only at h ⊢
  case inside =>
    unfold finish at h ⊢
    split at h
    next h' =>
      rw [if_pos h']
      exact (tests_written _ _ h).trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))
    next => contradiction
  case cut =>
    exact (tests_written q (localRows E) (e.trans h)).trans (Nat.le_add_left _ _)
  all_goals contradiction

def callback (E : Edges n m) : Callback.Code (m+1) where
  run := run E
  written := fun q _ _ => written E q

theorem uniform : ∃ π : Polynomial ℕ, ∀ {n m : ℕ} (E : Edges n m) q,
    (run E q).2 ≤ π.eval (graphBits n m+1+rationalVector q) := by
  obtain ⟨p,hp⟩ := uniform_budget
  refine ⟨p.comp (3*Polynomial.X),?_⟩
  intro n m E q
  rw [Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
  apply (run_spec E q).2.trans
  apply (hp _ _ _).trans
  apply poly_mono
  have he : n.size ≤ n := Nat.size_le.mpr (Nat.lt_two_pow_self)
  unfold graphBits
  rw [Nat.succ_mul]
  omega

end Subtour723.PhaseI
