# Integer Programming (Conforti, Cornuejols, Zambelli, 2014)

**Lean 4.30.0 review candidate.** Book: Integer Programming, Michele Conforti,
Gérard Cornuéjols, Giacomo Zambelli, Springer, Graduate Texts in Mathematics 271,
2014; ISBN 978-3-319-11007-3. Edition unknown. Bibliography was checked against the supplied book PDF (title and
imprint pages 1, 4 and 5); bibliographic authors are distinct from Lean code authors.
The printed book bears © Springer International Publishing Switzerland 2014;
that textbook notice is not the copyright notice for the Lean implementation.

## Source and toolchain

- [Complete import root](Book.lean)
- [Chapter source](Integer/Chapters/)
- [Validation evidence and pending checks](VALIDATION.md)
- [Metadata](book.yml)
- Exact toolchain: leanprover/lean4:v4.30.0; mathlib v4.30.0
- Original mathlib commit: c5ea00351c28e24afc9f0f84379aa41082b1188f

The original import used M2F Job 2907, archive SHA256
f3012f19df9a9ec24b75703566016068893bfe542edc8d839b765c3a23b948ee.
This revision updates definitions, proof bodies, executable programs and imports.
See [the validation record](VALIDATION.md) for the scope of these changes.

## Contributors and attribution

### Confirmed formalization attribution

- **Ziyu Wang, Zaiwen Wen** — project formalization contributors, explicitly
  confirmed by the submitter on 2026-11-04. The original 1,010 first-party chapter/support/
  integration modules use this confirmed project-level attribution. It records
  project contributions rather than individual authorship of every line. GitHub
  accounts and personal copyright ownership have not been inferred.
- **Cameron Freer** ([@cameronfreer](https://github.com/cameronfreer)) — original author
  and copyright holder named in the 55 received DPRM/Hilbert10 modules. Their existing
  copyright, Apache 2.0 and Authors notices are preserved, with the notices moved
  before the module command. These files keep their upstream author; the project's
  formalization contributors do not replace the upstream attribution.
- **TropicalFatFish** — [submission/integration account](https://github.com/TropicalFatFish),
  kept separate from the named formalization contributors.

The project-level attribution above is the submitter-confirmed scope for this candidate.
It is documented here as evidence for the individual opening headers, following the
existing Analysis II and Nesterov project-attribution format on ReasBook v4.30.0.
Historical contributor records in the v4.26.0 source and main catalog remain intact;
they are not silently assigned to these candidate files.

The repository author-header check covers all 2,784 Lean files. New first-party
files use the project's attribution convention. Code and proofs in this update
were prepared with AI assistance. The header describes the project's credited
contributors. See [third-party notices](THIRD_PARTY_NOTICES.md) for upstream
DPRM attribution.

## Coverage

Chapters 1–10, with 2,745 chapter modules imported by Book.lean and 38 historical audit copies excluded from that root. Theorem 8.20 has a fixed-dimension polynomial stage-cost bound. The printed product bound remains open. Exercise 9.11 lacks a certified polynomial-time algorithm. Some printed assertions have formal counterexamples or corrected versions.

See the [verification record](VALIDATION.md#theorem-820) for the precise cost model and the difference between the textbook and its cited result.

The Chapter 9 reduction condition (9.4)(ii) uses the printed squared-norm
coefficient 3/4. This changes the meaning of some statements relative to the
previous release. Corrected versions and counterexamples address specified
interpretations of the text. Success of the Lean checks alone does not show
equivalence to every printed assertion.

## Statistics and proof status

- The book directory contains 2,784 Lean files and 662,743 lines, including
  Book.lean and the historical audit copies.
- A line-based scan after masking comments and strings counted 35,914 declaration
  commands, including 24,100 theorems, lemmas and examples and 11,814 other
  declarations. It found no uses of sorry or admit in code.
- The dependency walk covered 51,773 distinct theorem names in the chapter import
  closure, including generated and private theorems. It found only
  propext, Classical.choice and Quot.sound.
- Overall textbook proof completion is ungraded. The metadata leaves that field
  null because command counts include helper results, repairs and counterexamples.
