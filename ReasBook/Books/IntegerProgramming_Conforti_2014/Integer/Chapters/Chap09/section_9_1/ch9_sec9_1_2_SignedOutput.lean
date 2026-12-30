/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SignBranch

/-! Convert a signed word to the textbook integer encoding on a single
two-stack machine, with no width or sign parameter in its code. -/
namespace FlatnessBits.SignedOutput
open ProgramChain Binary Polynomial

theorem sign (x : Bits) : x.reverse.headD false = decide (decode x < 0) := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    cases xs with
    | nil => cases b <;> rfl
    | cons a xs =>
      have he : ((a::xs).reverse ++ [b]).headD false = (a::xs).reverse.headD false := by
        cases hr : (a::xs).reverse with
        | nil => simp at hr
        | cons => rfl
      rw [List.reverse_cons,he,ih]
      apply decide_eq_decide.mpr
      conv_rhs => rw [decode]
      cases b <;> simp only [List.isEmpty_cons,Bool.false_eq_true,if_false,if_true] <;> omega

theorem branch (p q : Program) (x y : Bits) (b : Bool) (f t : ℕ)
    (hs : x.reverse.headD false = b)
    (h : run (if b then q else p) x f = some (y, t)) :
    run (SignBranch.code p q) x (f+(4*x.length+3)) =
      some (b::y,t+(4*x.length+3)) := by
  have hr := SignBranch.route p q x
  rw [hs] at hr
  apply hr
  cases b
  · have he := (relocated (SignBranch.header p.length) p {left := x} f).trans h
    exact SignBranch.write_prefix [false] (SignBranch.append (q.map (shift (14+p.length))) he)
  · let pre := SignBranch.header p.length ++ p.map (shift 14)
    have he := (relocated pre q {left := x} f).trans h
    have hl : pre.length = 14+p.length := by simp [pre,SignBranch.header]; omega
    rw [hl] at he
    exact SignBranch.write_prefix [true] he

def negative := chain WordMagnitude.code EmitNatural.code
def code := SignBranch.code EmitNatural.code negative
def fuel (w : ℕ) := 7*w+5+allowance w (WordMagnitude.negCost w)+1+(4*w+3)

theorem execution (w : ℕ) (z : ℤ) (h : EncodingSize.integer z ≤ w) :
    ∃ t, run code (word w z) (fuel w) = some (integer z,t) := by
  have hs := sign (word w z)
  rw [decode_word _ _ h] at hs
  rw [EncodingSize.integer_eq] at h
  have ha := EmitNatural.execution w z.natAbs (by omega)
  rw [EmitNatural.emit,word_length] at ha
  by_cases hz : z < 0
  · rw [decide_eq_true hz] at hs
    rw [Int.natCast_natAbs,abs_of_neg hz] at ha
    have hn := WordMagnitude.neg_all w z
    rw [WordMagnitude.neg,word_length] at hn
    obtain ⟨u,hu,hb⟩ := execute_chain hn ha
    rw [word_length] at hb
    have he := branch EmitNatural.code negative (word w z) (natural z.natAbs) true _ _ hs hu
    rw [word_length] at he
    rw [integer,decide_eq_true hz]
    exact ⟨_,run_mono he (by unfold fuel; omega)⟩
  · rw [decide_eq_false hz] at hs
    rw [Int.natCast_natAbs,abs_of_nonneg (le_of_not_gt hz)] at ha
    have he := branch EmitNatural.code negative (word w z) (natural z.natAbs) false _ _ hs ha
    rw [word_length] at he
    rw [integer,decide_eq_false hz]
    exact ⟨_,run_mono he (by unfold fuel; omega)⟩

noncomputable def bound : Polynomial ℕ :=
  7*X+5+(2*X+2)*(8*(X+(2*X+2))+5)+1+(4*X+3)

theorem bound_eval (w : ℕ) : bound.eval w = fuel w := by
  simp only [bound,fuel,allowance,WordMagnitude.negCost,eval_add,eval_mul,eval_X,eval_ofNat,eval_one]

noncomputable def solver : Solver := ⟨code,bound⟩

theorem produces (w : ℕ) (z : ℤ) (h : EncodingSize.integer z ≤ w) :
    solver.Produces (word w z) (integer z) := by
  simp only [Solver.Produces,solver,word_length,bound_eval]
  exact execution w z h

end FlatnessBits.SignedOutput
