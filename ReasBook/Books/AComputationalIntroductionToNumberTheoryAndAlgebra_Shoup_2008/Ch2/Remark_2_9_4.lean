/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.Wilson

/-!
# Remark 2.9.4 (Wilson's theorem in congruence language)

Remark 2.9.4: in the language of congruences, Wilson's theorem may be stated as follows:
for an odd prime `p`, `(p - 1)! ≡ -1 (mod p)`.

Translation: congruence modulo `p` is equality in `ZMod p`, so the displayed congruence is
`((p - 1)! : ZMod p) = -1`. This is exactly mathlib's `ZMod.wilsons_lemma`, checked below
as the canonical owner.
-/

#check ZMod.wilsons_lemma
