# A Complete Congruence System for the Erdos-Straus Conjecture

Miguel Angel Lopez. [arXiv:2404.01508v3, 15 April 2024](https://arxiv.org/abs/2404.01508v3).

- Lean contributor — Yankun Wang ([@yankunwang1028](https://github.com/yankunwang1028)), with AI assistance.
- Project — `ErdosStrausCongruences_Lopez_2024` on `v4.32.0`, using `leanprover/lean4:v4.32.0`.
- Entry point — [Paper.lean](Paper.lean). The [statement index](Front_Matter.lean)
  and [supporting library](ReasLib.lean) are both imported.

## Scope

The development covers congruences, constructions of Egyptian fractions
and conditional reductions to prime coverage. It does not prove the
Erdős–Straus conjecture. Of 57 entries, 50 have proofs of their Lean
targets, including definitions and corrected variants. Two coverage
conjectures remain open, four finite claims are uncertified and one
statement about inheritance has a counterexample.

### What the reductions prove

For primes congruent to 1 modulo 4, coverage by the specified families
is a hypothesis. [Coverage.lean](Work/Coverage.lean) proves the
implications `ESExperiment.AB_prime_coverage_implies_ES` and
`ESExperiment.ABC_prime_coverage_implies_ES`. The latter also requires
that each witness of the third family yield a solution.
Conjectures 1 and 2 (pp. 8 and 16, entries 27 and 50) remain propositions
without proofs. Entries 15, 28, 29 and 30 have no finite certificates here.

### Limits and corrections

- Entry 19 separates a fixed parameter `d` from existence of `d`.
  Entry 21 refutes the inheritance assertion for the encoded square case
  `s > 1`. The counterexample concerns that assertion only.
- Entry 25 uses divisibility by the product `ab`. Entry 26 distinguishes
  scaling an Egyptian fraction solution from preserving its type.
- Entry 31 formalizes the displayed projection and surface. The external
  six-coordinate domain has separate material in
  [SigmaSource.lean](Work/SigmaSource.lean). Entry 45 gives two orientations
  without promising two distinct congruences in every case.
- Entry 49 uses a Jacobi symbol with an admissible witness and a pair of
  opposite roots. Entry 54 adds `gcd(n, k+d) = 1`.
  For entries 25 and 54 the original formulas have separate
  `OriginalPDFStatement` names. The proofs belong to the revised targets.
- Entries 56 and 57 record normalization choices. Index numbers below
  need not match printed theorem numbers.

## Verification

Run these commands from the `ReasBook` package directory on `v4.32.0`.

```bash
lake build ErdosStrausCongruences_Lopez_2024
lake env lean Papers/ErdosStrausCongruences_Lopez_2024/Paper.lean
```

- Source size — 37 Lean files, 4,539 lines.
- Imported declarations — 1,026 constants owned by the project (827 theorem constants including generated lemmas, 199 other constants).
- Proof completion — 827 / 827 (100%) of the implemented theorem constants use only standard Lean axioms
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
| 1 | Notation 1.1.1 | 2 | [`Front_Matter.Notation_1_1_1.proof`](Front_Matter.lean#L10-L13) | checked |
| 2 | Definition 1.1.2 | 3 | [`Front_Matter.Definition_1_1_2.proof`](Front_Matter.lean#L15-L18) | checked |
| 3 | Definition 1.1.3 | 3 | [`Front_Matter.Definition_1_1_3.proof`](Front_Matter.lean#L20-L23) | checked |
| 4 | Theorem 1.1.4 | 3 | [`Front_Matter.Theorem_1_1_4.proof`](Front_Matter.lean#L25-L28) | checked |
| 5 | Solution 1.1.5 | 3 | [`Front_Matter.Solution_1_1_5.proof`](Front_Matter.lean#L30-L33) | checked |
| 6 | Proposition 1.1.6 | 3 | [`Front_Matter.Proposition_1_1_6.proof`](Front_Matter.lean#L35-L38) | checked |
| 7 | Proposition 1.1.7 | 3 | [`Front_Matter.Proposition_1_1_7.proof`](Front_Matter.lean#L40-L43) | checked |
| 8 | Theorem 1.1.8 | 3, 4 | [`Front_Matter.Theorem_1_1_8.proof`](Front_Matter.lean#L45-L48) | checked |
| 9 | Lemma 1.1.9 | 4 | [`Front_Matter.Lemma_1_1_9.proof`](Front_Matter.lean#L50-L53) | checked |
| 10 | Remark 1.1.10 | 4 | [`Front_Matter.Remark_1_1_10.proof`](Front_Matter.lean#L55-L58) | checked |
| 11 | Definition 1.1.11 | 4 | [`Front_Matter.Definition_1_1_11.proof`](Front_Matter.lean#L60-L63) | checked |
| 12 | Theorem 1.1.12 | 4, 5 | [`Front_Matter.Theorem_1_1_12.proof`](Front_Matter.lean#L65-L68) | checked |
| 13 | Proposition 1.1.13 | 5 | [`Front_Matter.Proposition_1_1_13.proof`](Front_Matter.lean#L70-L73) | checked |
| 14 | Proposition 1.1.14 | 5 | [`Front_Matter.Proposition_1_1_14.proof`](Front_Matter.lean#L75-L78) | checked |
| 15 | Example 1.1.15 | 5 | [`Front_Matter.Example_1_1_15.Statement`](Front_Matter.lean#L80-L82) | uncertified |
| 16 | Example 1.1.16 | 5 | [`Front_Matter.Example_1_1_16.proof`](Front_Matter.lean#L84-L87) | checked |
| 17 | Example 1.1.17 | 5 | [`Front_Matter.Example_1_1_17.proof`](Front_Matter.lean#L89-L92) | checked |
| 18 | Definition 1.1.18 | 5 | [`Front_Matter.Definition_1_1_18.proof`](Front_Matter.lean#L94-L97) | checked |
| 19 | Theorem 1.1.19 | 5, 6 | [`Front_Matter.Theorem_1_1_19.proof`](Front_Matter.lean#L99-L102) | split quantifiers |
| 20 | Remark 1.1.20 | 6 | [`Front_Matter.Remark_1_1_20.proof`](Front_Matter.lean#L104-L107) | checked |
| 21 | Proposition 1.1.21 | 6, 7 | [`Front_Matter.Proposition_1_1_21.refutation`](Front_Matter.lean#L109-L112) | refuted |
| 22 | Theorem 1.1.22 | 7 | [`Front_Matter.Theorem_1_1_22.proof`](Front_Matter.lean#L114-L117) | checked |
| 23 | Corollary 1.1.23 | 7 | [`Front_Matter.Corollary_1_1_23.proof`](Front_Matter.lean#L119-L122) | checked |
| 24 | Theorem 1.1.24 | 7, 8 | [`Front_Matter.Theorem_1_1_24.proof`](Front_Matter.lean#L124-L127) | checked |
| 25 | Corollary 1.1.25 | 8 | [`Front_Matter.Corollary_1_1_25.proof`](Front_Matter.lean#L129-L133) | revised |
| 26 | Theorem 1.1.26 | 6 | [`Front_Matter.Theorem_1_1_26.proof`](Front_Matter.lean#L135-L138) | revised |
| 27 | Conjecture 1.1.27 | 8 | [`Front_Matter.Conjecture_1_1_27.Statement`](Front_Matter.lean#L140-L142) | open |
| 28 | Remark 1.1.28 | 9 | [`Front_Matter.Remark_1_1_28.Statement`](Front_Matter.lean#L144-L146) | uncertified |
| 29 | Example 1.1.29 | 9 | [`Front_Matter.Example_1_1_29.Statement`](Front_Matter.lean#L148-L150) | uncertified |
| 30 | Example 1.1.30 | 9 | [`Front_Matter.Example_1_1_30.Statement`](Front_Matter.lean#L152-L154) | uncertified |
| 31 | Definition 1.1.31 | 9 | [`Front_Matter.Definition_1_1_31.proof`](Front_Matter.lean#L156-L159) | partial |
| 32 | Proposition 1.1.32 | 9 | [`Front_Matter.Proposition_1_1_32.proof`](Front_Matter.lean#L161-L164) | checked |
| 33 | Theorem 1.1.33 | 10, 11 | [`Front_Matter.Theorem_1_1_33.proof`](Front_Matter.lean#L166-L169) | checked |
| 34 | Remark 1.1.34 | 11 | [`Front_Matter.Remark_1_1_34.proof`](Front_Matter.lean#L171-L174) | checked |
| 35 | Remark 1.1.35 | 11 | [`Front_Matter.Remark_1_1_35.proof`](Front_Matter.lean#L176-L179) | checked |
| 36 | Proposition 1.1.36 | 11 | [`Front_Matter.Proposition_1_1_36.proof`](Front_Matter.lean#L181-L184) | checked |
| 37 | Proposition 1.1.37 | 12 | [`Front_Matter.Proposition_1_1_37.proof`](Front_Matter.lean#L186-L189) | checked |
| 38 | Proposition 1.1.38 | 12 | [`Front_Matter.Proposition_1_1_38.proof`](Front_Matter.lean#L191-L194) | checked |
| 39 | Remark 1.1.39 | 12 | [`Front_Matter.Remark_1_1_39.proof`](Front_Matter.lean#L196-L199) | checked |
| 40 | Remark 1.1.40 | 12 | [`Front_Matter.Remark_1_1_40.proof`](Front_Matter.lean#L201-L204) | checked |
| 41 | Proposition 1.1.41 | 12, 13 | [`Front_Matter.Proposition_1_1_41.proof`](Front_Matter.lean#L206-L209) | checked |
| 42 | Proposition 1.1.42 | 13 | [`Front_Matter.Proposition_1_1_42.proof`](Front_Matter.lean#L211-L214) | checked |
| 43 | Proposition 1.1.43 | 13 | [`Front_Matter.Proposition_1_1_43.proof`](Front_Matter.lean#L216-L219) | checked |
| 44 | Definition 1.1.44 | 13 | [`Front_Matter.Definition_1_1_44.proof`](Front_Matter.lean#L221-L224) | checked |
| 45 | Proposition 1.1.45 | 13 | [`Front_Matter.Proposition_1_1_45.proof`](Front_Matter.lean#L226-L229) | two orientations |
| 46 | Proposition 1.1.46 | 13, 14 | [`Front_Matter.Proposition_1_1_46.proof`](Front_Matter.lean#L231-L234) | checked |
| 47 | Proposition 1.2.1 | 14 | [`Front_Matter.Proposition_1_2_1.proof`](Front_Matter.lean#L236-L239) | checked |
| 48 | Theorem 1.2.2 | 14, 15, 16 | [`Front_Matter.Theorem_1_2_2.proof`](Front_Matter.lean#L241-L244) | checked |
| 49 | Corollary 1.2.3 | 16 | [`Front_Matter.Corollary_1_2_3.proof`](Front_Matter.lean#L246-L249) | revised |
| 50 | Conjecture 1.2.4 | 16 | [`Front_Matter.Conjecture_1_2_4.Statement`](Front_Matter.lean#L251-L253) | open |
| 51 | Definition 1.2.5 | 16 | [`Front_Matter.Definition_1_2_5.proof`](Front_Matter.lean#L255-L258) | checked |
| 52 | Definition 1.3.1 | 17 | [`Front_Matter.Definition_1_3_1.proof`](Front_Matter.lean#L260-L263) | checked |
| 53 | Theorem 1.3.2 | 17, 18 | [`Front_Matter.Theorem_1_3_2.proof`](Front_Matter.lean#L265-L268) | checked |
| 54 | Corollary 1.3.3 | 18 | [`Front_Matter.Corollary_1_3_3.proof`](Front_Matter.lean#L270-L274) | revised |
| 55 | Theorem 1.1.47 | 8 | [`Front_Matter.Theorem_1_1_47.proof`](Front_Matter.lean#L276-L279) | checked |
| 56 | Lemma 1.1.48 | 5, 6 | [`Front_Matter.Lemma_1_1_48.proof`](Front_Matter.lean#L281-L284) | normalization |
| 57 | Definition 1.3.4 | 17, 18 | [`Front_Matter.Definition_1_3_4.proof`](Front_Matter.lean#L286-L289) | normalization |
