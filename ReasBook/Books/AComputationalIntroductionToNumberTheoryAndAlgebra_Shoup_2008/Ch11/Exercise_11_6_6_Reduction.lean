/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Exercise_11_6_6_Representation

/-!
# The representation oracle for `log_γ α` computations

Source (Shoup, §11.3, Exercise 11.6.6 (d)): suppose we are given access to an *oracle* that, when
presented with any `δ ∈ G`, tells us some representation of `δ` with respect to `γ` and `α`. This
module owns that oracle as the bundled structure `DiscreteLog.RepresentationOracle`: a plain
function `G → Representation γ α · q` together with the honesty field that the returned pair indeed
represents the queried element. It is a data owner in `Type` with an explicit field, never an
inferred class, and it is not registered as an instance. The source-facing oracle claim lives in the
target file `Ch11.Exercise_11_6_6`; this module only owns the reusable oracle primitive and its
companion API.

Statements only; the `Prop`-valued honesty field and companion lemmas have proof bodies exactly
`:= sorry`, while the oracle function itself is never deferred.
-/

public section

namespace DiscreteLog

universe u

/-- The source's (d) "oracle" that, presented with any `δ ∈ G`, returns some representation of `δ`
with respect to `γ` and `α`. It is a function `G → Representation γ α · q` together with the
correctness field `is_representation` that the returned pair genuinely represents the queried `δ`.
As a data-bearing object it is a bundled `structure` in `Type` with an explicit field, never a
class, and it is not registered as an instance. -/
structure RepresentationOracle {G : Type u} [CommGroup G] (γ α : G) (q : ℕ) where
  /-- The oracle: to each queried `δ`, it returns some representation of `δ`. -/
  repr : (δ : G) → Representation γ α δ q
  /-- The oracle's honesty: the returned representation is genuinely a representation of the
  queried `δ`, i.e. `γ ^ r * α ^ s = δ` for the returned pair `(r, s)`. -/
  is_representation : ∀ δ : G, γ ^ (repr δ).r * α ^ (repr δ).s = δ

/-- The canonical constructor for the source's (d) oracle: from any function sending each `δ` to a
representation of `δ` together with its honesty law, build the oracle. This is the `def` companion
required for the structure owner: it returns real data and registers no instance. -/
def RepresentationOracle.mkOracle {G : Type u} [CommGroup G] {γ α : G} {q : ℕ}
    (f : (δ : G) → Representation γ α δ q)
    (hf : ∀ δ : G, γ ^ (f δ).r * α ^ (f δ).s = δ) : RepresentationOracle γ α q where
  repr := f
  is_representation := hf

/-- The correctness semantics of the source's (d) oracle: querying the oracle at `δ` returns a
representation of `δ`, i.e. a pair `(r, s)` in range with `γ ^ r * α ^ s = δ`. -/
theorem RepresentationOracle.spec {G : Type u} [CommGroup G] {γ α : G} {q : ℕ}
    (O : RepresentationOracle γ α q) (δ : G) :
    (O.repr δ).r < q ∧ (O.repr δ).s < q ∧ γ ^ (O.repr δ).r * α ^ (O.repr δ).s = δ :=
  ⟨(O.repr δ).r_lt, (O.repr δ).s_lt, O.is_representation δ⟩

end DiscreteLog
