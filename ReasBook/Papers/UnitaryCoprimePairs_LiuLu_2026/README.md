# On the limiting distribution of the number of unitary coprime pairs of random integers

Kui Liu and Meijie Lu. [International Journal of Number Theory, published online 21 July 2026](https://doi.org/10.1142/S1793042126501307).

- Lean contributor — Yankun Wang ([@yankunwang1028](https://github.com/yankunwang1028)), with AI assistance.
- Project — `UnitaryCoprimePairs_LiuLu_2026` on `v4.32.0`, using `leanprover/lean4:v4.32.0`.
- Entry point — [Paper.lean](Paper.lean). The [statement index](Front_Matter.lean)
  and [supporting library](ReasLib.lean) are both imported.

## Scope

This development proves the Wasserstein bounds in Theorems 1.1 and 1.2,
and the CDF estimate and fixed-range central limit theorem in Theorem 1.1.
It uses a finite Stein argument. The interface covers 42 entries, including
20 with proofs of the stated Lean targets, 20 unproved propositions, one
context entry and a counterexample to the uncorrected triangle formula.

### Main results

The labels below use an extraction index. Theorem numbers in this paragraph
follow the printed paper.

- **Theorem 1.1** (pp. 3–4, entry 9). `M2FItems.Theorem_1_2_2.proof`
  proves the Wasserstein bound of order `m^(-1/2)` for the normalized
  semi-unitary count, the uniform CDF bound of order `m^(-1/4)` and
  convergence to the standard normal for each fixed sufficiently large `n`.
- **Theorem 1.2** (p. 4, entry 10). `M2FItems.Theorem_1_2_3.proof`
  includes the ordered-pair definition and the Wasserstein bound of order
  `m^(-1/2)` for the unitary count.

In [the precise statements](Paper/Probability.lean), the threshold and
constants depend only on the fixed positive integer `l`. Both bounds apply
to `m,n ≥ 2` with `l ≤ n` and `n` above the threshold. The proof uses a
variance lower bound and local dependence of pairs. No relation `n = m`
or general Stein estimate from entry 38 is assumed.

### Limits and corrections

- Entry 11 compares real-valued big-O on eventually nonnegative scales.
  Entry 13 keeps the printed Euler product criterion separate from a
  candidate repair. A product limit of zero needs particular care here.
- Many intermediate asymptotic statements are recorded as propositions
  without proofs. Entry 35 is introductory context. Entry 36 proves the
  CDF identity, and entry 37 uses finite first moments.
- Entry 38 retains the original general Stein statement separately from
  the variant requiring positive variance. Neither has a proof here.
  The main results use the specific finite model.
- Entry 40 distinguishes a failed local identity at `p = 3` from the
  global inequality. Entry 41 counts a diagonal twice. At `n = 2, l = 1`
  the two sides are `3/4` and `1`. See the
  [diagonal correction](Paper/UnitaryTriangle.lean).

### Reused proofs

[Local dependence](Paper/LocalDependence.lean) and the
[probability bridges](Paper/SharedResourceBridges.lean) adapt work by
Xuanzhi Ren in ReasBook's Klenke formalization. The
[asymptotic bridges](Paper/SharedAsymptoticBridges.lean) adapt work by
Zichen Wang from `DFP_wolfe_local`. These files retain the Apache 2.0
notices and identify the source revisions.

## Verification

Run these commands from the `ReasBook` package directory on `v4.32.0`.

```bash
lake build UnitaryCoprimePairs_LiuLu_2026
lake env lean Papers/UnitaryCoprimePairs_LiuLu_2026/Paper.lean
```

- Source size — 77 Lean files, 8,603 lines.
- Imported declarations — 1,192 constants owned by the project (815 theorem constants including generated lemmas, 377 other constants).
- Proof completion — 815 / 815 (100%) of the implemented theorem constants use only standard Lean axioms
  (`propext`, `Classical.choice` and `Quot.sound`). The source contains
  0 `sorry` and 0 `admit` tokens. No project axioms were added.
- This percentage measures existing theorem constants only. A proposition
  defined without a proof adds no theorem to that denominator. Definitions,
  notation, revised targets and refutations are distinguished below.

## Item index

Entries follow the formalization inventory. Each link opens its namespace
in `Front_Matter.lean`. A `proof` establishes exactly its local `Statement`.
A `refutation` proves the negation. A bare `Statement` carries no proof.
The page column counts from the first page of the referenced PDF.

| No. | Label | PDF pages | Lean interface | Status |
| ---: | --- | --- | --- | --- |
| 1 | Definition 1.1.1 | 1, 2 | [`M2FItems.Definition_1_1_1.proof`](Front_Matter.lean#L34-L37) | checked |
| 2 | Remark 1.1.2 | 2 | [`M2FItems.Remark_1_1_2.Statement`](Front_Matter.lean#L38-L40) | unproved |
| 3 | Definition 1.1.3 | 2 | [`M2FItems.Definition_1_1_3.proof`](Front_Matter.lean#L41-L46) | checked |
| 4 | Definition 1.1.4 | 2 | [`M2FItems.Definition_1_1_4.proof`](Front_Matter.lean#L47-L60) | checked |
| 5 | Definition 1.1.5 | 2 | [`M2FItems.Definition_1_1_5.proof`](Front_Matter.lean#L61-L64) | checked |
| 6 | Remark 1.1.6 | 2 | [`M2FItems.Remark_1_1_6.Statement`](Front_Matter.lean#L65-L67) | unproved |
| 7 | Remark 1.1.7 | 3 | [`M2FItems.Remark_1_1_7.proof`](Front_Matter.lean#L68-L73) | checked |
| 8 | Definition 1.2.1 | 3 | [`M2FItems.Definition_1_2_1.proof`](Front_Matter.lean#L74-L77) | checked |
| 9 | Theorem 1.2.2 | 3, 4 | [`M2FItems.Theorem_1_2_2.proof`](Front_Matter.lean#L78-L82) | Thm. 1.1 checked |
| 10 | Theorem 1.2.3 | 4 | [`M2FItems.Theorem_1_2_3.proof`](Front_Matter.lean#L83-L87) | Thm. 1.2 checked |
| 11 | Notation 1.2.4 | 4 | [`M2FItems.Notation_1_2_4.proof`](Front_Matter.lean#L88-L91) | restricted |
| 12 | Definition 2.1.1 | 5 | [`M2FItems.Definition_2_1_1.proof`](Front_Matter.lean#L92-L108) | checked |
| 13 | Definition 2.1.2 | 5 | [`M2FItems.Definition_2_1_2.Statement`](Front_Matter.lean#L109-L114) | unproved |
| 14 | Example 2.1.3 | 5 | [`M2FItems.Example_2_1_3.proof`](Front_Matter.lean#L115-L131) | checked |
| 15 | Remark 2.1.4 | 5, 6 | [`M2FItems.Remark_2_1_4.proof`](Front_Matter.lean#L132-L135) | checked |
| 16 | Notation 2.1.5 | 6 | [`M2FItems.Notation_2_1_5.proof`](Front_Matter.lean#L136-L139) | checked |
| 17 | Lemma 2.1.6 | 6 | [`M2FItems.Lemma_2_1_6.proof`](Front_Matter.lean#L140-L143) | checked |
| 18 | Proposition 2.2.1 | 8, 9 | [`M2FItems.Proposition_2_2_1.Statement`](Front_Matter.lean#L144-L146) | unproved |
| 19 | Lemma 2.2.2 | 9 | [`M2FItems.Lemma_2_2_2.proof`](Front_Matter.lean#L147-L150) | checked |
| 20 | Remark 2.2.3 | 9, 10 | [`M2FItems.Remark_2_2_3.proof`](Front_Matter.lean#L151-L154) | checked |
| 21 | Remark 2.2.4 | 11 | [`M2FItems.Remark_2_2_4.Statement`](Front_Matter.lean#L155-L157) | unproved |
| 22 | Remark 2.2.5 | 11 | [`M2FItems.Remark_2_2_5.proof`](Front_Matter.lean#L158-L161) | checked |
| 23 | Remark 2.2.6 | 11 | [`M2FItems.Remark_2_2_6.proof`](Front_Matter.lean#L162-L165) | checked |
| 24 | Remark 2.2.7 | 12 | [`M2FItems.Remark_2_2_7.Statement`](Front_Matter.lean#L166-L168) | unproved |
| 25 | Remark 2.2.8 | 12 | [`M2FItems.Remark_2_2_8.Statement`](Front_Matter.lean#L169-L171) | unproved |
| 26 | Remark 2.2.9 | 13, 14 | [`M2FItems.Remark_2_2_9.Statement`](Front_Matter.lean#L172-L174) | unproved |
| 27 | Remark 2.2.10 | 14 | [`M2FItems.Remark_2_2_10.Statement`](Front_Matter.lean#L175-L177) | unproved |
| 28 | Remark 2.2.11 | 14 | [`M2FItems.Remark_2_2_11.Statement`](Front_Matter.lean#L178-L180) | unproved |
| 29 | Remark 2.2.12 | 14 | [`M2FItems.Remark_2_2_12.Statement`](Front_Matter.lean#L181-L183) | unproved |
| 30 | Remark 2.2.13 | 15 | [`M2FItems.Remark_2_2_13.Statement`](Front_Matter.lean#L184-L186) | unproved |
| 31 | Remark 2.2.14 | 15 | [`M2FItems.Remark_2_2_14.Statement`](Front_Matter.lean#L187-L189) | unproved |
| 32 | Remark 2.2.15 | 15 | [`M2FItems.Remark_2_2_15.Statement`](Front_Matter.lean#L190-L192) | unproved |
| 33 | Remark 2.2.16 | 16 | [`M2FItems.Remark_2_2_16.Statement`](Front_Matter.lean#L193-L195) | unproved |
| 34 | Remark 2.2.17 | 16 | [`M2FItems.Remark_2_2_17.Statement`](Front_Matter.lean#L196-L198) | unproved |
| 35 | Definition 2.3.1 | 16 | [`M2FItems.Definition_2_3_1.TestFamily`](Front_Matter.lean#L212-L215) | context |
| 36 | Definition 2.3.2 | 16, 17 | [`M2FItems.Definition_2_3_2.proof`](Front_Matter.lean#L216-L219) | CDF identity |
| 37 | Proposition 2.3.3 | 17 | [`M2FItems.Proposition_2_3_3.proof`](Front_Matter.lean#L220-L223) | finite first moments |
| 38 | Proposition 2.3.4 | 17 | [`M2FItems.Proposition_2_3_4.Statement`](Front_Matter.lean#L224-L228) | unproved |
| 39 | Proposition 2.4.1 | 18 | [`M2FItems.Proposition_2_4_1.Statement`](Front_Matter.lean#L199-L201) | unproved |
| 40 | Remark 2.4.2 | 18, 19 | [`M2FItems.Remark_2_4_2.Statement`](Front_Matter.lean#L202-L204) | unproved |
| 41 | Remark 2.4.3 | 19 | [`M2FItems.Remark_2_4_3.refutation`](Front_Matter.lean#L205-L208) | refuted |
| 42 | Remark 2.2.18 | 12, 13 | [`M2FItems.Remark_2_2_18.Statement`](Front_Matter.lean#L209-L211) | unproved |
