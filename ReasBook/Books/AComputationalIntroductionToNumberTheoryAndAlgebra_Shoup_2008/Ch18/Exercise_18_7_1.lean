/-
Authors: Yankun Wang
-/

module
@[expose] public section
namespace ANTLocal.Ch18
/-- Bibliographic metadata only; this entry states provenance, not a new
mathematical theorem or a completed mathematical Statement. -/
structure AlgorithmAttribution where
  citedReference : Nat
  author : String
  attributedResults : List String
  literalSource : String
def wiedemannAttribution : AlgorithmAttribution where
  citedReference := 109
  author := "Wiedemann"
  attributedResults := ["Algorithm MP (section18.3)","Sparse linear-system algorithms (section18.4)",
    "Exercise18.13 statement and proof outline"]
  literalSource := "The algorithm presented in §18.3 is due to Wiedemann [109], as are the algorithms for solving sparse linear systems in §18.4, as well as the statement and proof outline of the result in Exercise 18.13."
end ANTLocal.Ch18
