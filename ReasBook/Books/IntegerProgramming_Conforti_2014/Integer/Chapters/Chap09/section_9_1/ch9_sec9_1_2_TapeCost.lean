/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DirectionCharge
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueuePolynomial

/-! Cost of the actual branch sequence, including the total encoding
length of its consumed directions. The fixed-dimensional polynomial is
in the original input length. Selecting directions is outside the count. -/
namespace FlatnessBits.TapeCost
open LiftPath BranchStep BranchTape Polynomial FrontierWeight
open QueuePolynomial (iter)
variable {k : ℕ}

def volume : Tape → ℕ
  | [] => 0
  | x :: xs => EncodingSize.integerVector x.2 + volume xs

theorem lower (p : Polynomial ℕ) (j x : ℕ) : x ≤ (iter p j).eval x :=
  (QueuePolynomial.base p x).symm.le.trans (QueuePolynomial.mono p (Nat.zero_le _) le_rfl)

theorem bounded (k : ℕ) : ∃ p : Polynomial ℕ, ∀ {rs : Queue k} {xs y t},
    Trace rs xs y t → live rs →
    t + payload y + volume xs ≤ (iter p (total rs)).eval (storage rs) := by
  obtain ⟨p, hp⟩ := DirectionCharge.local_cost k
  refine ⟨p, ?_⟩
  intro rs xs y t h
  induction h with
  | stop rs =>
    intro _
    rw [zero_add, volume, Nat.add_zero]
    exact lower _ _ _
  | @found r rs d z t h =>
    intro hl
    have hv := hl r List.mem_cons_self
    have hs : r.costSize ≤ storage (r :: rs) := by rw [cons]; omega
    have hb := (hp r hv.1 hv.2 d h).trans (evalMono p hs)
    have hi : 0 < total (r :: rs) :=
      (positive r.s.n).trans_le (Nat.le_add_right _ _)
    have he := QueuePolynomial.pay p (x := storage (r :: rs)) (y := 0)
      (t := t + payload (.found z) + EncodingSize.integerVector d.1) hi
      (by rw [Nat.add_zero]; exact hb.trans (Nat.le_add_left _ _))
    rw [QueuePolynomial.base, Nat.add_zero] at he
    rw [volume, volume, Nat.add_zero]
    exact he
  | @step r rs ts d t h xs y u tail ih =>
    intro hl
    obtain ⟨hl', _, hw⟩ := BranchTape.advance hl d h
    have hv := hl r List.mem_cons_self
    have hs : r.costSize ≤ storage (r :: rs) := by rw [cons]; omega
    have hb := (hp r hv.1 hv.2 d h).trans (evalMono p hs)
    change t + storage ts + EncodingSize.integerVector d.1 ≤ _ at hb
    have hstep : t + EncodingSize.integerVector d.1 + storage (ts ++ rs) ≤
        storage (r :: rs) + p.eval (storage (r :: rs)) := by
      rw [append]
      have : storage rs ≤ storage (r :: rs) := by rw [cons]; omega
      omega
    have he := QueuePolynomial.pay p hw hstep
    have hu := ih hl'
    rw [volume]
    change t + u + payload y + (EncodingSize.integerVector d.1 + volume xs) ≤ _
    omega

theorem from_input (k : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (b : Fin m → ℚ)
    {r : Residual k} {v xs y t},
    DescentInput.run (system A b) = some (⟨k, .pending r⟩, v) →
    Trace [r] xs y t →
    play xs [r] = some (y, t) ∧ Correct A b y ∧ xs.length ≤ weight k ∧
    v + t + payload y + volume xs ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p, hp⟩ := bounded k
  obtain ⟨q, hq⟩ := DescentReplay.cost k
  refine ⟨q + (iter p (weight k)).comp (q + 1), ?_⟩
  intro m A b r v xs y t hv ht
  have hs := DescentInput.valid A b hv
  have hl : live [r] := by
    intro a ha
    have : a = r := List.mem_singleton.mp ha
    subst a
    exact ⟨hs.2.2.1.1, hs.1⟩
  obtain ⟨hc, hn⟩ := correct A b ht hl (PendingBranch.start A b hs.2.2.1)
  refine ⟨execution ht, hc, hn.trans (initial r), ?_⟩
  have he := hq A b (.pending r) v hv
  change v + r.costSize ≤ _ at he
  rw [eval_add, eval_comp, eval_add, eval_one, Nat.add_assoc v, Nat.add_assoc v]
  refine Nat.add_le_add ((Nat.le_add_right _ _).trans he)
    ((hp ht hl).trans (QueuePolynomial.mono p (initial r) ?_))
  rw [cons]
  have : storage ([] : Queue k) = 0 := rfl
  omega

end FlatnessBits.TapeCost
