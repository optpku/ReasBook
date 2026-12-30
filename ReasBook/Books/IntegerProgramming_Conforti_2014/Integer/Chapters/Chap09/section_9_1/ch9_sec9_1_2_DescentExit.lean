/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DescentPacket

namespace FlatnessBits.DescentExit
open LiftPath DescentPacket DescentSplice BitRoutine Binary FieldBranch Polynomial
variable {m n : ℕ}

def Implements (n : ℕ) (f : BitRoutine) :=
  ∀ {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (a : Answer n) (t : ℕ),
    CompactDescent.run A b (system A b) = some (a,t) → f.Emits (system A b) (packet a)

def decideLeaf : BitRoutine := ⟨Leaf.code,fun n => n+4,⟨X+4,by intro n; simp⟩⟩

def leaf := duplicate.seq ((head false decideLeaf).seq (branch (wrap true) GraphJoin.erase))

theorem leaf_ok : Implements 0 leaf := by
  intro m A b a t h
  obtain ⟨tag,c,_,he,_⟩ := Leaf.execution A b
  have read : decideLeaf.Emits (system A b) [tag] := ⟨c,he⟩
  rw [CompactDescent.run, CompactDescent.leaf, LeafDomain.run, he] at h
  refine chain (dup _) (chain (first false _ read) ?_)
  cases tag with
  | false =>
    simp only [Bool.not_false, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      if_true, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, some_eq]
    exact selected _ _ false (wrapped true _)
  | true =>
    simp only [Bool.not_true, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
      Bool.false_eq_true, if_false, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    exact selected _ _ true ⟨1,rfl⟩

def ell := (tag true (wrap false)).seq (wrap false)

theorem enclosed (y : Bits) :
    ell.Emits y (frame (ResidualFrame.pack (some y))) :=
  chain (tagged true (framed y)) (framed _)

def terminal (rounding : BitRoutine) := duplicate.seq ((rounding.seq ell).tail)

theorem full {rounding : BitRoutine}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) {y : Bits}
    (hy : rounding.Emits (system A b) y) :
    (terminal rounding).Emits (system A b)
      (packet (some (⟨⟨m,n,A,b⟩,some y,.stop⟩ : Residual n))) := by
  rw [some_eq]
  exact chain (dup _) (second _ (chain hy (enclosed _)))

end FlatnessBits.DescentExit
