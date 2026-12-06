/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Notation_2_8_1_MthPowers

/-!
# Remark 2.8.1: the set of `m`th powers `(Z_n^*)^m` is non-empty

The source observes that the set `(Z_n^*)^m := { β^m : β ∈ Z_n^* }` of `m`th powers in the unit
group `Z_n^*` of the residue ring `Z_n` is non-empty, because it contains `[1]`.

Translation: the residue ring `Z_n` is `ZMod n` and its unit group `Z_n^*` is `(ZMod n)ˣ`. The
set of `m`th powers is the reusable item-owned owner `ZMod.Units.mthPowers n m` from
`Ch2.Notation_2_8_1_MthPowers`, and the source's witness `[1]` is the unit `1`, which lies in
`(Z_n^*)^m` because `1 = 1 ^ m`. The source-facing entry below records the nonemptiness reading and
reuses the existing witness lemma `ZMod.Units.one_mem_mthPowers` rather than restating it.
-/

public section

/-- Remark 2.8.1: the set `(Z_n^*)^m` of `m`th powers in the unit group `Z_n^*` of `Z_n = ZMod n` is
non-empty, since it contains `[1]`, i.e. the unit `1`, as witnessed by
`ZMod.Units.one_mem_mthPowers`. -/
theorem mthPowers_nonempty (n : ℕ) (m : ℤ) :
    ((ZMod.Units.mthPowers n m : Set (ZMod n)ˣ)).Nonempty :=
  sorry

end

-- Remark 2.8.1 is canonical reuse over the Notation 2.8.1 foundation owners: the set of `m`th
-- powers and the membership witness `[1] ∈ (Z_n^*)^m`.
#check ZMod.Units.mthPowers
#check ZMod.Units.one_mem_mthPowers
#check mthPowers_nonempty
