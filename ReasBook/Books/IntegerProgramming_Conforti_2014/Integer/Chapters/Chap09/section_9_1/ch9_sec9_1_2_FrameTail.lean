/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SignBranch
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordFrame

/-! Copy a self-delimiting frame to output and run a relocated program
on the remaining input. Each copied bit incurs one pop and one emit. -/
namespace FlatnessBits.FrameTail
open ProgramChain Binary

def header : Program :=
  [.pop false 1 1 2, .emit false 6, .emit true 3,
   .pop false 1 4 5, .emit false 0, .emit true 0]

def code (p : Program) : Program := header ++ p.map (shift header.length)

def overhead (n : ℕ) := 4 * n + 2

theorem copy (p : Program) (x y acc : Bits) :
    Steps (code p) ⟨0,frame x ++ y,[],acc⟩
      ⟨6,y,[],(frame x).reverse ++ acc⟩ (overhead x.length) := by
  induction x generalizing acc with
  | nil =>
    refine step (i := .pop false 1 1 2) rfl rfl ?_
    exact step (i := .emit false 6) rfl rfl stop
  | cons b x ih =>
    rw [List.length_cons, show overhead (x.length + 1) = overhead x.length + 4 by
      unfold overhead; omega, frame, List.reverse_cons, List.reverse_cons,
      List.append_assoc, List.singleton_append, List.append_assoc, List.singleton_append]
    refine step (i := .pop false 1 1 2) rfl rfl ?_
    refine step (i := .emit true 3) rfl rfl ?_
    refine step (i := .pop false 1 4 5) rfl rfl ?_
    cases b
    · exact step (i := .emit false 0) rfl rfl (ih _)
    · exact step (i := .emit true 0) rfl rfl (ih _)

theorem execution {p : Program} (x : Bits) {y z : Bits} {f t : ℕ}
    (h : run p y f = some (z, t)) :
    run (code p) (frame x ++ y) (f + overhead x.length) =
      some (frame x ++ z, t + overhead x.length) := by
  have hs := copy p x y []
  rw [List.append_nil] at hs
  apply hs
  have hw := SignBranch.write_prefix (frame x).reverse h
  rw [List.reverse_reverse, ← relocated header] at hw
  exact hw

noncomputable def lift (p : Solver) : Solver :=
  ⟨code p.code, p.bound + 2 * Polynomial.X⟩

theorem overhead_length (x : Bits) : overhead x.length = 2 * (frame x).length := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    unfold overhead at *
    rw [frame,List.length_cons,List.length_cons,List.length_cons]
    omega

theorem produces {p : Solver} (x : Bits) {y z : Bits} (h : p.Produces y z) :
    (lift p).Produces (frame x ++ y) (frame x ++ z) := by
  obtain ⟨t,ht⟩ := h
  refine ⟨_,run_mono (execution x ht) ?_⟩
  rw [lift, List.length_append, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_ofNat, overhead_length]
  exact Nat.add_le_add (evalMono _ (Nat.le_add_left _ _))
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

end FlatnessBits.FrameTail
