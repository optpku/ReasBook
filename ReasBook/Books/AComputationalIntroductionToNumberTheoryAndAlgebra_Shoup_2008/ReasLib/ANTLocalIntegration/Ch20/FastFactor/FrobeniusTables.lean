/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.BlockEvaluation
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor

open Polynomial

/-- Starting at the residue of X, repeatedly compose with a fixed Frobenius image. -/
noncomputable def composeIterates {F : Type*} [Field F] (f step : F[X]) : ℕ → F[X]
  | 0 => X %ₘ f
  | n + 1 => ((composeIterates f step n).comp step) %ₘ f

theorem composeIterates_spec {F : Type*} [Field F] [Fintype F] (f step : F[X])
    (h : f.Monic) (stride n : ℕ)
    (image : AdjoinRoot.mk f step = AdjoinRoot.root f ^ (Fintype.card F ^ stride)) :
    (composeIterates f step n).degree < f.degree ∧
      AdjoinRoot.mk f (composeIterates f step n) =
        AdjoinRoot.root f ^ (Fintype.card F ^ (n * stride)) := by
  induction n with
  | zero =>
    refine ⟨degree_modByMonic_lt _ h, ?_⟩
    simpa only [Nat.zero_mul, pow_zero, pow_one, composeIterates, AdjoinRoot.mk_X] using
      (AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub X f))
  | succ n ih =>
    refine ⟨degree_modByMonic_lt _ h, ?_⟩
    rw [composeIterates, frobenius_composition f _ _ stride image, ih.2, ← pow_mul,
      ← pow_add, Nat.succ_mul]

/-- Build both exponent lists by modular composition. The giant stride uses
the m-th residue obtained by baby stepping from the supplied image of X. -/
noncomputable def composeTables {F : Type*} [Field F] (f xq : F[X]) (m : ℕ) : List F[X] :=
  let exps := List.range (m - 1)
  let giant := composeIterates f xq m
  exps.map (fun i => composeIterates f xq (i + 1)) ++
    exps.map (fun i => composeIterates f giant (i + 1))

theorem composeTables_spec {F : Type*} [Field F] [Fintype F] (f xq : F[X])
    (h : f.Monic) (m : ℕ) (image : AdjoinRoot.mk f xq = AdjoinRoot.root f ^ Fintype.card F) :
    let exps := (List.range (m - 1)).map (fun i => i + 1) ++
      (List.range (m - 1)).map (fun i => (i + 1) * m)
    let tables := composeTables f xq m
    tables.length = exps.length ∧
      (∀ p ∈ tables, p.degree < f.degree) ∧
      tables.map (AdjoinRoot.mk f) = exps.map (fun i => AdjoinRoot.root f ^ (Fintype.card F ^ i)) := by
  have small (i : ℕ) := composeIterates_spec f xq h 1 i (by simpa using image)
  have large (i : ℕ) := composeIterates_spec f (composeIterates f xq m) h m i
    (by simpa using (small m).2)
  dsimp only
  constructor
  · simp [composeTables]
  constructor
  · intro p hp
    simp only [composeTables, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
    · exact (small _).1
    · exact (large _).1
  · simp only [composeTables, List.map_append, List.map_map, Function.comp_def]
    simp_rw [(small _).2, Nat.mul_one, (large _).2]

end ANTLocal.Ch20.FastFactor
end
