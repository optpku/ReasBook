/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap02.section_2_4.ch2_sec2_4_3_definition_2_16.Blocker
import Mathlib.Tactic

theorem Clutter.exercise_2_11 {α : Type*} [DecidableEq α] {E T : Finset α}
    {S : Set (Finset α)} (h : T ∈ blocker E S) {j : α} (hj : j ∈ T) :
    ∃ s ∈ S, T ∩ s = {j} := by
  obtain ⟨hT,hmin⟩ := mem_blocker_iff.mp h
  have missing : ¬ ∀ s ∈ S, (s ∩ T.erase j).Nonempty := by
    intro hall
    have h' : IsTransversal E S (T.erase j) :=
      ⟨(Finset.erase_subset _ _).trans hT.subset_ground, hall⟩
    exact Finset.notMem_erase j T (hmin h' (Finset.erase_subset _ _) hj)
  push Not at missing
  obtain ⟨s,hs,hempty⟩ := missing
  obtain ⟨a,ha⟩ := hT.hits s hs
  have only_j : ∀ b ∈ s ∩ T, b = j := by
    intro b hb
    obtain ⟨bs,bt⟩ := Finset.mem_inter.mp hb
    exact by_contra fun hne => Finset.Nonempty.ne_empty ⟨b,Finset.mem_inter.mpr ⟨bs,Finset.mem_erase.mpr ⟨hne,bt⟩⟩⟩ hempty
  rw [only_j a ha] at ha
  refine ⟨s,hs,?_⟩
  rw [Finset.inter_comm]
  ext b
  simp only [Finset.mem_singleton]
  exact ⟨only_j b,fun e => e.symm ▸ ha⟩
