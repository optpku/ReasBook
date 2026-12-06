"""Paper overviews in manuscript order. Prose uses Verso's native inline math."""

from dataclasses import dataclass


@dataclass(frozen=True)
class ResultGroup:
    title: str
    anchor: str
    module: str
    declarations: tuple[str, ...]
    prose: str
    principal: bool = False
    definition_namespace: str = ""


PAPER_OVERVIEWS = {
    "HigherDerivativeSendov_2026": (
        ResultGroup(
            "Theorem A (Conjecture 3)", "sendov-main", "ReasLib.Analysis.Complex.Polynomial.Sendov",
            ("rootExcess_le",),
            r"Let $`p` be a polynomial with all its zeros in the closed unit disk. "
            r"For $`1\le s<\deg p`, every zero of $`p` lies within distance $`2s/(s+1)` "
            r"of a zero of $`p^{(s)}`.",
            principal=True,
        ),
        ResultGroup(
            "Definition — Metric Excess (Directed Distance)", "sendov-sharpness_distance",
            "ReasLib.Topology.MetricSpace.Excess", ("excess",),
            r"For nonempty finite sets $`E` and $`F`, this is "
            r"$`\max_{x\in E}\min_{y\in F}d(x,y)`. In Theorem A, $`E` is the zero set "
            r"of $`p` and $`F` is the zero set of $`p^{(s)}`.",
            definition_namespace="Metric",
        ),
        ResultGroup(
            "Theorem 1.2 — Reduction for Theorem A", "sendov-section3-conclusions",
            "ReasLib.Analysis.Complex.Polynomial.WeightedDerivative",
            ("existsRootNearDerivativeCombination",),
            r"For $`s\ge2`, write $`p(z)=(z-a)q(z)` at a zero $`a` of $`p` and set "
            r"$`g=q^{(s-1)}`. Then $`p^{(s)}(z)=(z-a)g'(z)+sg(z)`, so the zero bound "
            r"in Theorem 1.2 gives Theorem A for $`s\ge2`.",
        ),
        ResultGroup(
            "Sendov’s Classical Theorem — Theorem A for $`s=1`", "sendov-classical-conjecture",
            "Sendov.Classical.Conjecture", ("sendov",),
            r"In the remaining case $`s=1`, every zero of $`p` lies within distance $`1` "
            r"of a critical point of $`p`.",
        ),
        ResultGroup(
            "Corollary 1.3 (Conjecture 9)", "sendov-convexhull", "Sendov.ConvexHull",
            ("rootConvexHullExcess_le",),
            r"Theorem A gives the same bound $`2s/(s+1)` for the distance from each zero of "
            r"$`p` to the convex hull of the zeros of $`p^{(s)}`.",
            principal=True,
        ),
        ResultGroup(
            "Theorem B (Conjecture 8)", "sendov-section4-polynomialequality",
            "ReasLib.Analysis.Complex.Polynomial.Quartic",
            ("rootExcess_le_two_div_sqrt_three", "rootExcess_eq_two_div_sqrt_three_iff"),
            r"For a quartic polynomial $`p` with all its zeros in the closed unit disk, every "
            r"zero of $`p` lies within distance $`2/\sqrt{3}` of a zero of $`p''`. The bound "
            r"is sharp, and the theorem characterizes all quartics attaining equality.",
            principal=True,
        ),
        ResultGroup(
            "Theorem 1.4 — Reduction for Theorem B", "sendov-section4-conclusions",
            "ReasLib.Analysis.Complex.FourPointRadius",
            ("enclosingRadius_ge_sqrt_three_div_two", "enclosingRadius_eq_sqrt_three_div_two_iff"),
            r"The proof of Theorem B reduces the quartic bound to a geometric estimate for four "
            r"points. Under the norm and symmetric-sum conditions of Theorem 1.4, the smallest "
            r"disk containing $`0,w_2,w_3,w_4` has radius at least $`\sqrt{3}/2`.",
        ),
    ),
}
