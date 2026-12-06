/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.Group.Int.Defs

/-!
# Proposition 1.2.1: elementary closure and example facts for ideals of `ℤ`

The source records the standard immediate consequences of the definition of an ideal of `ℤ`
(Definition 1.2.1): every ideal contains `0`; if an ideal contains `a` it also contains `-a`; if it
contains `a` and `b` it also contains `a - b`; the set `{0}` and `ℤ` itself are ideals; and an ideal
`I` is equal to `ℤ` if and only if `1 ∈ I`.

The canonical owner of this mathematics is mathlib's bundled `Ideal ℤ` (`= Submodule ℤ ℤ`), with
its closure lemmas and its lattice members `⊥` and `⊤`. The proposition introduces no new
mathematical owner, so the labeled entry below is a canonical-reuse `#check` block together with
one term-mode `example` per source clause; the set-level reading of `{0}`, `ℤ`, and `I = ℤ` is
recovered through the carrier lemmas `Submodule.bot_coe`, `Submodule.top_coe`, and
`Submodule.coe_eq_univ`.
-/

/- Proposition 1.2.1: for every ideal `I` of `ℤ` we have `0 ∈ I`, `a ∈ I → -a ∈ I`, and
`a ∈ I → b ∈ I → a - b ∈ I`; the sets `{0}` and `ℤ` are ideals, and `I = ℤ ↔ 1 ∈ I`. Recorded as the
`ℤ` instances of the canonical mathlib lemmas (canonical reuse, no new owner or alias). The
companions `Ideal.zero_mem`, `Submodule.neg_mem` (`Ideal.neg_mem_iff`), `Ideal.sub_mem`,
`Submodule.bot_coe`, `Submodule.top_coe`, and `Ideal.eq_top_iff_one` supply the clauses, and the
term-mode `example`s below restate them over `Ideal ℤ`. -/
#check Ideal.zero_mem
#check Submodule.neg_mem
#check Ideal.neg_mem_iff
#check Ideal.sub_mem
#check Submodule.bot_coe
#check Submodule.top_coe
#check Submodule.coe_eq_univ
#check Ideal.eq_top_iff_one
#check Ideal.span_singleton_eq_bot
#check Ideal.span_univ

-- (1) Every ideal of `ℤ` contains `0`.
example (I : Ideal ℤ) : (0 : ℤ) ∈ I := I.zero_mem

-- (2) If an ideal contains `a`, then it contains `-a`.
example (I : Ideal ℤ) {a : ℤ} (ha : a ∈ I) : -a ∈ I := I.neg_mem ha

-- (3) If an ideal contains `a` and `b`, then it contains `a - b`.
example (I : Ideal ℤ) {a b : ℤ} (ha : a ∈ I) (hb : b ∈ I) : a - b ∈ I := I.sub_mem ha hb

-- (4) The set `{0}` is an ideal of `ℤ`: the underlying set of `⊥ : Ideal ℤ` is `{0}`.
example : ((⊥ : Ideal ℤ) : Set ℤ) = ({(0 : ℤ)} : Set ℤ) := Submodule.bot_coe

-- (5) `ℤ` is an ideal: the underlying set of `⊤ : Ideal ℤ` is all of `ℤ`.
example : ((⊤ : Ideal ℤ) : Set ℤ) = (Set.univ : Set ℤ) := Submodule.top_coe

-- (6) An ideal `I` is equal to `ℤ` if and only if `1 ∈ I`, in both directions.
example (I : Ideal ℤ) : I = ⊤ ↔ (1 : ℤ) ∈ I := Ideal.eq_top_iff_one I

-- (6') Set-level form of clause (6): `I` is all of `ℤ` if and only if `1 ∈ I`.
example (I : Ideal ℤ) : ((I : Set ℤ) = Set.univ) ↔ (1 : ℤ) ∈ I :=
  (Submodule.coe_eq_univ).trans (Ideal.eq_top_iff_one I)
