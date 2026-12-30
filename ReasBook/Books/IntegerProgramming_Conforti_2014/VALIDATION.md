# Validation record for the Conforti 2014 update

## Lean 4.30.0 local checks

The local check imported the book root with existing dependencies. The checkout
was restricted to this book, so it did not run a clean, repository-wide Lake build.
The final packaging pass checked the root again after applying the supplied header
script and removing two trailing spaces and a trailing blank line. These packaging edits left the proof
text unchanged apart from whitespace.

- Book.lean imports 2,620 chapter modules. The 38 historical M2FProofAxiomAudit
  copies remain in the directory and are excluded from the root.
- A dependency walk from all 49,508 distinct theorem names visited 153,622
  constants. Every reference resolved. The only axioms encountered were
  propext, Classical.choice and Quot.sound.
- With Mathlib as the trusted base, Lean.Environment.replay rechecked the
  imported chapter declarations in dependency order. We separately checked
  339 duplicate theorem bodies under fresh names. The replay excluded 582
  unsafe or partial constants. No theorem was skipped.
- The book header check passed for 2,659 files. Source command statistics in
  README.md include historical copies. Kernel counts exclude them.

## Mathematical scope and compatibility

Theorem 8.20 has a verified exhaustive implementation, a compact solution
representation and a budget equivalence. Its implementation exceeds the
printed running-time bound. Exercise 9.11 proves certificate existence.
The old proofs attached constant zero runtimes to classical selections.
Those algorithm existence claims are omitted pending real cost proofs.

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
