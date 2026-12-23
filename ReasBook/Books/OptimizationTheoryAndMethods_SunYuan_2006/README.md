# Optimization Theory and Methods: Nonlinear Programming

This package covers Chapters 1–14 and includes the independent development and 24 appendix problems. The two developments share 661 indexed items. Some source statements required corrected hypotheses or counterexamples. See the audit in this directory for the disposition of each historical placeholder.

[Historical proof audit](audit.csv) · [Full Lean imports](Proofs.lean) · [Website overview](Book.lean)

## Build and browse

Run these commands from this directory. Import `OptimizationTheoryAndMethods_SunYuan_2006.Proofs` to load the complete development. The standalone Lake project pins ReasLib at `c3dc0c3af1b62ae84f82e56787c1bc3e4fec3667` so that the DFP paper's local modules cannot shadow textbook dependencies.

```sh
lake build
lake build OptimizationTheoryAndMethods_SunYuan_2006:docs
python3 -m http.server 8000 --directory .lake/build/doc
```

Open [the book documentation](http://localhost:8000/OptimizationTheoryAndMethods_SunYuan_2006/Book.html). The project uses Lean and doc-gen4 v4.32.0. Dependencies must be available for a first build.

## Contributors

Chenyi Li, Wanli Ma, Zichen Wang. Project-level attribution follows the earlier ReasBook contributor list. File-specific credits are retained where available.
