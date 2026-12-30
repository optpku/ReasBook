/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ResidualStorage
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReducedInput

/-! Read a queue head through the reduced rational reader. The
length bound for the first record is independent of the suffix. -/
namespace FlatnessBits.QueueInput
open Polynomial LiftPath BranchTape ResidualStorage
variable {k : ℕ}

def parse (k : ℕ) : ReadSystem.Parser (Residual k) := fun xs ↦ do
  let (s,ys,t) ← PolyReader.parse ReducedInput.fraction xs
  let (p,zs,u) ← ResidualPath.parse s.n k ys
  let (e,tail,v) ← ResidualFrame.parse zs
  return (⟨s,e,p⟩,tail,t+u+v)

noncomputable def bound : Polynomial ℕ := (2*X+X*ReducedInput.limit)+2*X

theorem reads (r : Residual k) (tail : Bits) :
    ∃ t, parse k (record r ++ tail) = some (r,tail,t) ∧
      t ≤ bound.eval (record r).length := by
  obtain ⟨t,ht,bt⟩ := PolyReader.parse_spec ReducedInput.fraction ReducedInput.limit
    ReducedInput.polynomial r.s
    (ResidualPath.encode r.path ++ (ResidualFrame.pack r.ellipsoid ++ tail))
  obtain ⟨u,hu,bu⟩ := ResidualPath.reads _ _ r.path (ResidualFrame.pack r.ellipsoid ++ tail)
  refine ⟨t+u+(3*r.ellipsoid.elim 0 List.length+4),?_,?_⟩
  · simp only [record,List.append_assoc,parse,ht,Option.bind_eq_bind,Option.bind_some,
      hu,ResidualFrame.exact,Option.pure_def]
  · have hs : r.s.encode.length ≤ (record r).length := by
      rw [record,List.length_append,List.length_append]
      omega
    rw [bound,eval_add,eval_mul (p := 2) (q := X),eval_ofNat,eval_X]
    rw [Nat.add_assoc]
    refine Nat.add_le_add (bt.trans (evalMono _ hs)) ?_
    rw [record,List.length_append,List.length_append,ResidualFrame.length]
    omega

noncomputable def budget (k : ℕ) := bound.comp (C (ResidualStorage.factor k) * X)

theorem head (r : Residual k) (rs : Queue k) :
    ∃ t, parse k (encode (r :: rs)) = some (r,encode rs,t) ∧
      t ≤ (budget k).eval (storage (r :: rs)) := by
  obtain ⟨t,ht,hb⟩ := reads r (encode rs)
  refine ⟨t,ht,hb.trans ?_⟩
  rw [budget,eval_comp,eval_mul,eval_C,eval_X]
  apply evalMono
  refine (record_length r).trans (Nat.mul_le_mul_left _ ?_)
  rw [cons]
  omega

end FlatnessBits.QueueInput
