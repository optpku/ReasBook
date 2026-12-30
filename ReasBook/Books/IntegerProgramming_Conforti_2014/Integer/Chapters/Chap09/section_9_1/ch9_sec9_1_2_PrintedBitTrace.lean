/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrintedTransition

namespace FlatnessBits.PrintedBitTrace
open Binary BitRoutine Conforti96 RationalSweep RationalAdjacent PrintedRun SharpState
open PrintedTransition (body nextWord)
open RestoreSize (matrixSize)
attribute [local irreducible] body
variable {n : ℕ} (B : RationalBasis n) (a : Fin n → ℚ)

def width (n w l : ℕ) := 16*w + 4*(n*n) + 2*n + 1 + l

theorem trace (w l : ℕ) (hl : (system B.basisMatrix a).length ≤ l)
    (size : ∀ (V : Change n) (hv : IsUnit V.det), phi B V ≤ phi B 1 →
      basis_reduction_condition_i (B.basisAfterUnimodular V hv) → matrixSize V ≤ w)
    (m : ℕ) (U : Change n) (hu : IsUnit U.det) (hp : phi B U ≤ phi B 1)
    (hs : matrixSize U ≤ w) {W : Change n} {s : ℕ}
    (he : PrintedRun.loop B m U = some (W, s)) :
    ∃ t, Iterate.Trace (body n).code (state U B.basisMatrix a) (state W B.basisMatrix a) t ∧
      t ≤ m * (body n).fuel (width n w l) := by
  induction m generalizing U s with
  | zero => simp [PrintedRun.loop] at he
  | succ m ih =>
    have hw : (state U B.basisMatrix a).length ≤ width n w l := by
      rw [SharpState.size, width]
      omega
    have ht := PrintedTransition.step B a U
    rw [PrintedRun.loop] at he
    cases h : pick B (sweep B U n) with
    | none =>
      have e : (sweep B U n,0) = (W,s) := by simpa [h] using he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rw [h,nextWord] at ht
      obtain ⟨t,hr,hb⟩ := RowLoop.price ht hw
      exact ⟨t,.last hr,by rw [Nat.succ_mul]; omega⟩
    | some i =>
      let V := interchange (sweep B U n) i
      cases hrun : PrintedRun.loop B m V with
      | none => unfold V at hrun; simp [h,hrun] at he
      | some r =>
        obtain ⟨Z,k⟩ := r
        have e : (Z,k+1) = (W,s) := by
          unfold V at hrun
          simpa [h,hrun] using he
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        obtain ⟨hv,hg,hc⟩ := complete B U hu
        have hphi : phi B (sweep B U n) ≤ phi B 1 := by
          rwa [← invariant B U _ hu hv hg]
        have hV : matrixSize V ≤ w := by
          unfold V
          rw [WordPrintedLimit.swap_size]
          exact size _ hv hphi hc
        obtain ⟨hu',hd⟩ := (PrintedRun.step B U hu i h).progress
        obtain ⟨t,hr,hb⟩ := ih V hu' (by unfold V; omega) hV hrun
        rw [h,nextWord] at ht
        obtain ⟨u,hi,hj⟩ := RowLoop.price ht hw
        exact ⟨u+t,.next hi hr,by rw [Nat.succ_mul]; omega⟩

end FlatnessBits.PrintedBitTrace
