/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_9_1

/-!
# Remark 2.9.1: §2.8.1 studies quadratic residues modulo an odd prime and begins with the
square roots of `1`

Source (Shoup, §2.8.1 "Quadratic residues modulo `p`", opening remark): "We first study quadratic
residues modulo an odd prime `p`, and we begin by determining the square roots of `1` modulo `p`."

This is a forward-pointing editorial remark: it declares the plan of the section and announces the
immediately following result (printed in Shoup as Theorem 2.18, formalized as the project item
Theorem 2.9.1). It introduces no new mathematical object.

The announced content — the square roots of `1` modulo an odd prime `p` are exactly `± 1` — is
expressed through the project's square-roots-of-`1` owner `ZMod.sqRootsOne`
(`{x : ZMod p | x ^ 2 = 1}`, cf. `ZMod.mem_sqRootsOne`). The criterion and its set-level reading
are owned by Theorem 2.9.1 (`ZMod.sq_eq_one_iff_prime`, `ZMod.sqRootsOne_prime_eq`) and are
recalled here by `#check`, so the remark does not duplicate them.
-/

/- Remark 2.9.1: the square roots of `1` modulo a prime `p` are exactly the residue classes `1`
and `-1`, i.e. `ZMod.sqRootsOne p = {1, -1}`, the set-level reading of the criterion announced by
the remark. -/
#check (ZMod.sqRootsOne_prime_eq : ∀ (p : ℕ) [Fact p.Prime], ZMod.sqRootsOne p = ({1, -1} : Finset (ZMod p)))
