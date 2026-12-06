/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_9_2

/-!
# Theorem 2.9.3: the number of squares in `Z_p^*`

Source (Shoup, printed as Theorem 2.20, §2.8.1 "Quadratic residues modulo `p`"): for an odd prime
`p`, the set `(Z_p^*)^2` of squares of units has cardinality `(p - 1) / 2`.

Translation dictionary used below: the unit group `Z_p^*` is the bundled unit group
`(ZMod p)ˣ`, and `(Z_p^*)^2` is the image `Set.range (fun u ↦ u ^ 2)` of the squaring map
`σ : u ↦ u ^ 2` on `(ZMod p)ˣ`, which is exactly the object the source proof counts. Every element
of that image has precisely two pre-images, namely `u` and `-u`, by Theorem 2.9.2
(`ZMod.Units.sq_eq_sq_iff_eq_or_eq_neg`, imported from `Ch2.Theorem_2_9_2`).
-/

public section

namespace ZMod.Units

/-- Theorem 2.9.3: for an odd prime `p`, the set of squares of units of `ZMod p`,
`(Z_p^*)^2 = Set.range (fun u : (ZMod p)ˣ ↦ u ^ 2)`, has cardinality `(p - 1) / 2`.
This is half of `|Z_p^*| = p - 1`, since by Theorem 2.9.2 the squaring map on `(ZMod p)ˣ` is
two-to-one, the two pre-images of `u ^ 2` being `u` and `-u`. -/
theorem card_sq_image (p : ℕ) [Fact p.Prime] (hpodd : Odd p) :
    Nat.card (Set.range (fun u : (ZMod p)ˣ ↦ u ^ 2)) = (p - 1) / 2 :=
  by
    change Nat.card (powMonoidHom 2 : (ZMod p)ˣ →* (ZMod p)ˣ).range = _
    rw [IsCyclic.card_powMonoidHom_range, Nat.card_eq_fintype_card, ZMod.card_units]
    have hd : 2 ∣ p - 1 := by
      obtain ⟨k, hk⟩ := hpodd
      exact ⟨k, by omega⟩
    rw [Nat.gcd_eq_right hd]

end ZMod.Units

end
