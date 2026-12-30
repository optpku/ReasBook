# Validation record for the Conforti 2014 update

## Lean 4.30.0 local checks

The local check imported Book.lean using existing dependencies. The sparse
checkout covers Conforti only. A clean repository-wide build remains untested.

- Book.lean imports 2,745 chapter modules. The root excludes 38 historical
  M2FProofAxiomAudit copies. All 2,784 Lean files passed the author-header check.
- The dependency walk from 51,773 distinct theorem names visited 156,864
  constants. All references resolved. The only axioms encountered were
  propext, Classical.choice and Quot.sound.
- The first snapshot of this PR replayed 49,508 theorem names from Mathlib and
  checked 339 duplicate bodies under fresh names. Later checks used incremental
  replay. In the last batch of 52 modules, the kernel replayed 789 distinct
  theorem names and one duplicate proof body. The 23 skipped auxiliary
  implementations were recursive runtime code. No theorem was skipped.
- The README source scan counts commands and includes historical copies.
  The dependency walk includes generated theorems and excludes those copies.

## Theorem 8.20

The second commit adds 125 modules under
[the cutting-stock development](Integer/Chapters/Chap08/section_8_4/ch8_sec8_4_theorem_8_20).
For each fixed number of item types, `Bridge820.fixed` selects a finite
table of kernels and a polynomial before quantifying over instances. On the
encoded input, `Bridge820.execute` returns a table that meets demand exactly
and minimizes the number of rolls among all covers. The sum of stage costs
is polynomial in the maximum field width. This includes window generation,
packet construction, solver instructions, search, intermediate replies and
writeback. The accounting uses local list and binary-register operations.
The proof leaves the kernel table existential and allows the polynomial
degree to depend on the dimension.

The textbook on p. 343 prints a product, $\log a \cdot 2^{O(m)}$.
[Goemans and Rothvoß, Theorem 1, p. 3](https://arxiv.org/pdf/1307.5108v1#page=3)
give a power, $(\log \Delta)^{2^{O(d)}}$. `Reference.bridge` relates the
normalized model and the optimal value to the book's formulation. Even with
comparable input lengths, a power bound permits superlinear growth at fixed
dimension. It does not imply the printed product bound.

[Bridge820.not_product](Integer/Chapters/Chap08/section_8_4/ch8_sec8_4_theorem_8_20/Bridge820/Limit.lean)
rules out that deadline for this traversal alone. For one type of unit width
and unit demand, stock width $3 \cdot 2^n$ requires at least $(n+1)^2$ windows.
The existence of another program meeting the printed deadline remains open.
The original target `Fast820.Statement` is retained.

## Mathematical scope and compatibility

Exercise 9.11 proves certificate existence. Its algorithm and time bound
remain open. The old zero-time claims have been removed.

The historical check against frozen revision 27b1884 used Lean Comparator
on 34 Chapter 9 targets. Five passed and 29 failed. Of these failures, 26
involved the change from coefficient 1 to the printed 3/4 in (9.4)(ii),
including an Example 9.5 isolation discrepancy traced to the same definition.
Three Exercise 9.4 helper statements now require an order hypothesis. The
exercise's public conclusion passed. This history is separate from local
kernel replay. There is no independent comparison baseline for the other
chapters in this checkout.

## Historical import record

The following evidence describes the original submission before this update.

## Original remote result

M2F Job 2907 succeeded on 2026-11-02 at 07:46:21 UTC. The remote runner invoked
lake lean for each original target file, recorded Lean OK (proof), and published
all three files. The compiler reported non-sorry warnings. Published hashes matched
the terminal snapshot; results precede the ReasBook import-prefix relocation.

| Original path below Integer/Chapters | Attempt | Published original SHA256 |
| --- | --- | --- |
| Chap04/section_4_12/ch4_sec4_12_exercise_4_27.lean | 252165 | e91167695ec97487ae2152d05200b485cc0ee6893302dfd733a3095bf0a7e83c |
| Chap04/section_4_8/ch4_sec4_8_remark_4_32.lean | 252179 | 87143d50c418554eec8fe73af6fa89f766c6b0f71f56e7c7d74ff8cab89099b6 |
| Chap09/section_9_5/ch9_sec9_5_exercise_9_9.lean | 252169 | 63d4830a0c0f707701a02bc61e99e3076b7cec9169e243e30ea885c65ba65bec |

## Original five targets

| Declaration | Source / original file compilation | Explicit final axiom result |
| --- | --- | --- |
| SimpleGraph.matchingIncidenceVector_segment_isEdgeOf_iff_symmDiff_isCycleOrPath | replaced; original file compiled | passed: propext, Classical.choice, Quot.sound |
| SimpleGraph.matchingPolytope_inter_cardinality_hyperplane_eq_convexHull | replaced; original file compiled | missing actual output |
| rational_matrices_real_rhs_mixed_integer_hull_is_polyhedron | replaced; original file compiled | missing actual output |
| rational_matrices_real_rhs_mixed_integer_hull_recessionCone_eq | replaced; original file compiled | missing actual output |
| exists_open_split_cover_constant | replaced; original file compiled | passed: propext, Classical.choice, Quot.sound |

The Exercise 4.27 runner explicitly audited its first theorem only; its second
print-axioms command appears in source, but the returned logs lack its actual output.
The Remark 4.32 runner reconciled the planned main declaration to
exists_nonrational_matrix_counterexample_to_polyhedral_mixed_integer_hull and audited
that different theorem. Its passed output does not audit the original two targets.
An earlier worker_shutdown attempt was automatically retried by the service.
All five original statement headers were preserved against the pre-task baseline.
Only the three target Lean files changed before contribution packaging. Core object
definitions were preserved; stronger Chap09 helpers and imported Remark helpers were reviewed.
Job success and lexical zero placeholders are not complete per-target axiom evidence.
