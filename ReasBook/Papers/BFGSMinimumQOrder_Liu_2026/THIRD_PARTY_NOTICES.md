# Third-party notices

## BFGS

This revision uses material from
[chenyili0818/bfgs-minimum-q-order at fcace6e](https://github.com/chenyili0818/bfgs-minimum-q-order/tree/fcace6ee5996e94f86bd5bbbc15cd658cce7e030).
The adapted files retain the original copyright and author notices. See the
[Apache 2.0 license and notices](LICENSES/APACHE-2.0.txt) and the
[authorship record](AUTHORSHIP.md).

## DFP

The project uses supporting lemmas from
[imathwy/DFP_wolfe_local at e308927](https://github.com/imathwy/DFP_wolfe_local/tree/e308927f5b7930bdd002f0c0e42b9d112ad821cb).
The [upstream README](https://github.com/imathwy/DFP_wolfe_local/blob/e308927f5b7930bdd002f0c0e42b9d112ad821cb/README.md)
credits Zichen Wang. The original [Apache 2.0 notice](LICENSES/DFP_wolfe_local-APACHE-2.0.txt)
is included. Chenyi Li adapted [line search](ReasLib/Optimization/LineSearch.lean)
and [rotation](ReasLib/Geometry/Euclidean/Plane/Rotation.lean) for BFGS.
Yin Liu narrowed the [library index](ReasLib.lean) to the modules used here.

In Corollary 12, the [extension rules](ReasLib/Optimization/BFGS/Extensions.lean)
use the [DFP update](ReasLib/Optimization/QuasiNewton.lean) in two ways.
The convex Broyden class combines it with the BFGS update. L-BFGS exchanges
the two secant vectors to obtain the inverse BFGS update. Neither proof
depends on the DFP counterexample.
