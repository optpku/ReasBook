/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_1_Eventually

/-!
# Remark 3.10.3: surveys of asymptotically fast integer-arithmetic algorithms

The source's remark is a bibliographic pointer. Closing the §3.6 "Notes", it recommends two
references for the reader who wants a good survey of asymptotically fast algorithms for integer
arithmetic: "For a good survey of asymptotically fast algorithms for integer arithmetic, see
Chapter 9 of Crandall and Pomerance [30], as well as Chapter 4 of Knuth [56]."

The sentence names two books and two chapters and asserts no proposition about integer arithmetic.
It neither defines a mathematical object nor states a theorem or cost bound; the immediately
preceding Notes passage — that faster-than-quadratic algorithms only matter for very large numbers
— is prose motivation, and the one quantitative §3.6 cost clause is owned separately by
`Ch3.Example_3_10_1`. The only formal vocabulary the surrounding Notes echo is the chapter's
running-time big-O surface `Asymptotics.IsBigO` / `Asymptotics.IsBigOWith` of
`Ch3.Definition_3_2_1_Eventually`, together with the §3.2 standing hypotheses
`Asymptotics.EventuallyDefined` and `Asymptotics.EventuallyPositive`; the `#check`s below record
that chapter context, which is *not* the content of this remark. As in `Ch3.Remark_3_3_4`, the file
deliberately introduces no declaration.
-/

/- Remark 3.10.3: the remark is a bibliographic pointer and asserts no proposition, so it has no
formal owner. The one formal notion the surrounding §3.6 Notes invoke is the big-O running-time
estimate, whose canonical owner is `Asymptotics.IsBigO`, with explicit-constant form
`Asymptotics.IsBigOWith`; the chapter's standing domain/positivity hypotheses for stating `=O`
claims are the reusable predicates owned by `Ch3.Definition_3_2_1_Eventually`. This vocabulary is
the ambient context of the section, not content of the remark. -/
#check Asymptotics.IsBigO
#check Asymptotics.IsBigOWith
#check Asymptotics.EventuallyDefined
#check Asymptotics.EventuallyPositive
