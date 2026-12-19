# Lectures on Convex Optimization

This edition covers Chapters 1–7 of the 2018 second edition. The directory keeps its historical identifier. The 1,612 indexed items include definitions, algorithms, exercises and references to existing declarations. Some source statements required corrected hypotheses or counterexamples. See the audit in this directory for the disposition of each historical placeholder.

[Historical proof audit](audit.csv) · [Full Lean imports](Proofs.lean) · [Website overview](Book.lean)

## Build and browse

Run these commands from this directory. Import `IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Proofs` to load the complete development. The standalone Lake project pins ReasLib at `c3dc0c3af1b62ae84f82e56787c1bc3e4fec3667` so that the DFP paper's local modules cannot shadow textbook dependencies.

```sh
lake build
lake build IntroductoryLecturesOnConvexOptimization_Nesterov_2004:docs
python3 -m http.server 8000 --directory .lake/build/doc
```

Open [the book documentation](http://localhost:8000/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/Book.html). The project uses Lean and doc-gen4 v4.32.0. Dependencies must be available for a first build.

## Contributors

Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long. Project-level attribution follows the earlier ReasBook contributor list. File-specific credits are retained where available.
