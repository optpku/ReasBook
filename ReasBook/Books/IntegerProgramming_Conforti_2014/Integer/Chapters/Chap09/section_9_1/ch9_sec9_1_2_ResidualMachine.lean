/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BranchResponse
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CertificateReader

/-! Consume the actual solver output, decoding either a point or a direction.
The estimate covers the component machines, not host scheduling or fuel setup.
The solver correctness premise is still needed. -/
namespace FlatnessBits.ResidualMachine
open Polynomial LiftPath

def run {k : ℕ} (r : Residual k) (code : Program) (fuel : ℕ) :
    Option (BranchStep.Result k × ℕ) := do
  let xs ← r.ellipsoid
  let (ys, t) ← FlatnessBits.run code xs fuel
  let (a, v) ← CertificateReader.read r.s.n ys
  let (y, w) ← BranchResponse.dispatch r a
  return (y, t + v + w)

private theorem feed {α β : Type} {x : Option α} {a : α} {f : α → Option β} {b : Option β}
    (h : x = some a) (e : f a = b) : (x >>= f) = b := by rw [h]; exact e

theorem certified (k : ℕ) (s : Solver) : ∃ p : Polynomial ℕ, ∀ r : Residual k,
    r.ready → 0 < r.s.n → EllipsoidCorrect s r.s.n →
    ∃ xs y t, r.ellipsoid = some xs ∧
      run r s.code (s.bound.eval xs.length) = some (y, t) ∧ BranchStep.sound r y ∧
      t + BranchStep.payload y ≤ p.eval r.costSize := by
  obtain ⟨p, hp⟩ := CertificateReader.certified
  obtain ⟨q, hq⟩ := CertificateBound.encoded
  obtain ⟨a, ha⟩ := BranchResponse.response k
  refine ⟨s.bound + p.comp q + a, ?_⟩
  intro r hr hn he
  obtain ⟨xs, c, t, hx, ht, hb⟩ := BranchResponse.transport r hr hn s he
  obtain ⟨v, hv, hvb⟩ := hp (BranchResponse.data (r := r) c)
  obtain ⟨y, w, hw, hy, hwb⟩ := ha r hr hn c
  refine ⟨xs, y, t + v + w, hx, ?_, hy, ?_⟩
  · rw [run]
    refine feed hx ?_
    refine feed ht ?_
    refine feed hv ?_
    exact feed hw rfl
  · have hlen : (encodeCertificate c).length ≤ q.eval r.costSize :=
      (hq _ _ hr.2.1 hr.1 c).trans (evalMono _ (by unfold Residual.costSize; omega))
    have hv' : v ≤ p.eval (q.eval r.costSize) := hvb.trans (evalMono _ hlen)
    rw [eval_add, eval_add, eval_comp]
    omega

end FlatnessBits.ResidualMachine
