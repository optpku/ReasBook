/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Fintype.Prod

/-!
# Composition of hash families through an embedding

For a family `Φ : R → S → T` and a family `Φ' : R' → S' → T'` whose input set contains `T` via an
embedding `e : T ↪ S'`, the composed family sends `(r, r')` to `Φ' r' ∘ e ∘ Φ r`. This is the
composition used in Exercise 8.7.5 and in clause (c) of Exercise 8.7.8; it is kept here as a
primitive, directly importable owner so later exercises need neither the full Exercise 8.7.5 API
nor a duplicate local definition.
-/

public section

universe u v w x y z

namespace HashFamily

variable {R : Type u} {R' : Type v} {S : Type w} {S' : Type x} {T : Type y} {T' : Type z}

/-- The composition of two hash families: the family `Φ` from `S` to `T` followed, after the
embedding `e : T ↪ S'`, by the family `Φ'` from `S'` to `T'`. It is indexed by the product
`R × R'` and sends `(r, r')` to `Φ' r' ∘ e ∘ Φ r`. -/
abbrev comp (Φ : R → S → T) (Φ' : R' → S' → T') (e : T ↪ S') : R × R' → S → T' :=
  fun p s ↦ Φ' p.2 (e (Φ p.1 s))

/-- Value formula for the composed hash family: the key `(r, r')` hashes `s` to
`Φ' r' (e (Φ r s))`. -/
theorem comp_apply (Φ : R → S → T) (Φ' : R' → S' → T') (e : T ↪ S') (p : R × R') (s : S) :
    comp Φ Φ' e p s = Φ' p.2 (e (Φ p.1 s)) :=
  rfl

end HashFamily

end
