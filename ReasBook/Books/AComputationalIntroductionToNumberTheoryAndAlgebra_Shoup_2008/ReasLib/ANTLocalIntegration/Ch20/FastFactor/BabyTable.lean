/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.BabyMultiply
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor

open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine
open ANTLocal.Ch20.Berlekamp ANTLocal.Ch20.Berlekamp.B2Machine

/-- Value in the accumulator after the specified number of emitted table entries. -/
noncomputable def advanceBaby {F : Type*} [Field F] (f a x : F[X]) : ℕ → F[X]
  | 0 => x
  | n + 1 => advanceBaby f a ((x * a) %ₘ f) n

theorem advanceBaby_image {F : Type*} [Field F] (f a x : F[X]) (n : ℕ) :
    AdjoinRoot.mk f (advanceBaby f a x n) = AdjoinRoot.mk f x * (AdjoinRoot.mk f a) ^ n := by
  induction n generalizing x with
  | zero => simp [advanceBaby]
  | succ n ih =>
    rw [advanceBaby, ih, AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub (x * a) f), map_mul, pow_succ]
    ring

theorem advanceBaby_small {F : Type*} [Field F] (f a x : F[X]) (n : ℕ)
    (hm : f.Monic) (hd : 0 < f.natDegree) (hx : x.natDegree < f.natDegree) :
    (advanceBaby f a x n).natDegree < f.natDegree := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    exact ih _ (natDegree_modByMonic_lt _ hm (fun bad => by simp [bad] at hd))

/-- Fill the complete consecutive table. Each slot holds the coefficients of
one more reduced power. The exit branch leaves all arithmetic data untouched. -/
theorem baby_table_run {F : Type*} [Field F] (P : Program) (I : FieldRAM.Input F)
    (t e slot n : ℕ) (f a x : F[X]) (hm : f.Monic) (pos : 0 < f.natDegree)
    (aSmall : a.natDegree < f.natDegree) (xSmall : x.natDegree < f.natDegree)
    (high : 9 * f.natDegree + 3 ≤ slot) (loc : Placed P e (babyCode e))
    (st : BabyAt (FieldRAM.run (RandomFieldRAM.deterministicCode P) I t) e slot n f a x) :
    let s := FieldRAM.run (RandomFieldRAM.deterministicCode P) I t
    ∃ ticks, let z := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t + ticks)
             BabyAt z (e + 81) (slot + n * f.natDegree) 0 f a (advanceBaby f a x n) ∧
             (∀ i < n, ∀ j < f.natDegree,
               z.fields (slot + i * f.natDegree + j) = (advanceBaby f a x i).coeff j) ∧
             (∀ j, 9 * f.natDegree + 3 ≤ j → (j < slot ∨ slot + n * f.natDegree ≤ j) →
               z.fields j = s.fields j) ∧
             (∀ i, 711 < i → z.naturals i = s.naturals i) ∧
             z.fieldOps = s.fieldOps + 4 * f.natDegree * f.natDegree * n ∧
             z.fieldSpace ≤ max s.fieldSpace (slot + n * f.natDegree) := by
  let raw := RandomFieldRAM.deterministicCode P
  induction n generalizing t slot x with
  | zero =>
    let s := FieldRAM.run raw I t
    change BabyAt s e slot 0 f a x at st
    obtain ⟨gate, _⟩ := placed_append loc
    have stop := eq_branch_run P s
      (show P[e]? = some (det (.branchNatEq powerLeft ctlZero (e+81) (e+1))) from
        by simpa using gate 0 (by simp)) st.pc st.go
    rw [if_pos (st.left.trans st.zero.symm)] at stop
    have stopped := RadicalProduct.advance_path I stop (t := t) rfl
    refine ⟨1, ?_⟩
    dsimp only
    rw [stopped]
    simp only [Nat.zero_mul, Nat.add_zero, Nat.mul_zero, advanceBaby]
    refine ⟨?_, by simp, fun _ _ _ => rfl, fun _ _ => rfl, rfl, le_max_left ..⟩
    exact ⟨rfl, st.go, ⟨st.cfg.width, st.cfg.accumulator, st.cfg.work, st.cfg.scratch,
      st.cfg.generator, st.cfg.product⟩, st.ptr, st.left, st.zero, st.one, st.val, st.gen, st.mod_, st.free⟩
  | succ n ih =>
    let s := FieldRAM.run raw I t
    obtain ⟨k, entry, copied, saved, highRegs, charge, room⟩ :=
      baby_one P I t e slot n f a x hm pos aSmall xSmall high loc st
    have small : ((x * a) %ₘ f).natDegree < f.natDegree :=
      natDegree_modByMonic_lt _ hm (fun heq => by simp [heq] at pos)
    obtain ⟨k', exit, stored, outside, moreRegs, cost, space⟩ :=
      ih (t+k) (slot+f.natDegree) ((x*a)%ₘf) small (by omega) entry
    refine ⟨k+k', ?_⟩
    dsimp only
    rw [← Nat.add_assoc]
    simp only [Nat.succ_mul n f.natDegree]
    refine ⟨?_, ?_, ?_, fun i hi => (moreRegs i hi).trans (highRegs i hi), ?_, ?_⟩
    · simpa only [advanceBaby, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using exit
    · intro i hi j hj
      cases i with
      | zero =>
        simp only [Nat.zero_mul, Nat.add_zero, advanceBaby]
        exact (outside _ (by omega) (.inl (by omega))).trans (copied j hj)
      | succ i =>
        simpa only [advanceBaby, Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
          using stored i (by omega) j hj
    · intro j hj span
      exact (outside j hj (by omega)).trans (saved j hj (by omega))
    · rw [cost, charge, Nat.mul_succ]
      ac_rfl
    · exact space.trans (by omega)

end ANTLocal.Ch20.FastFactor
end
