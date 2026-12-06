/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Exercise 4.4.1 (source equation (4.1)): the matrix-multiplication entry rule

The source (Shoup, §4.4) sets up two `m × m` matrices `A` and `B` with large integer entries
`a_{rs}` and `b_{st}` (`r, s, t = 1, …, m`), and wants to compute the product matrix `C := AB`.
For `r, t = 1, …, m` the entry `c_{rt}` of `C` is given by the usual rule for matrix
multiplication, source equation (4.1):

`c_{rt} = ∑_{s = 1}^{m} a_{rs} b_{st}`.

This is literally the entrywise evaluation of the canonical product `A * B` of
`Matrix (Fin m) (Fin m) ℤ`, which mathlib already owns as `Matrix.mul_apply`. The file therefore
records no new mathematical owner: it carries only the labeled source-facing specialization of
that canonical lemma, stated as a typed `#check`.

Source translation:

* the source's indices `r, s, t = 1, …, m` are `Fin m` values, so `∑ s` is `∑_{s = 1}^{m}`;
* the source's entries `a_{rs}`, `b_{st}`, `c_{rt}` are `A r s`, `B s t`, `(A * B) r t`;
* the source's product `C := AB` is the canonical mathlib matrix product `A * B`;
* the source's integer entries are the `α := ℤ` instance of the general statement.
-/

public section

/-
Exercise 4.4.1: for `m × m` integer matrices `A` and `B` the product `C := A * B` has entries
`(A * B) r t = ∑ s, A r s * B s t` for `r, t : Fin m`, i.e. `c_{rt} = ∑_{s = 1}^{m} a_{rs} b_{st}`
(source equation (4.1)), stated as a specialization of `Matrix.mul_apply`.
-/
#check (Matrix.mul_apply : ∀ {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℤ} {r t : Fin m},
  (A * B) r t = ∑ s, A r s * B s t)

end
