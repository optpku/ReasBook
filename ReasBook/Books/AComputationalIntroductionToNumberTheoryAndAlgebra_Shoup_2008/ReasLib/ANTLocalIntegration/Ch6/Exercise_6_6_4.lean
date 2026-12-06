/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Exercise_6_6_4_ProductSplitting
public import Mathlib.Algebra.Group.Subgroup.Even

/-!
# A unique order-`2` element splits off a `2`-power factor (Shoup, Exercise 6.49)

Euler's criterion uses only that `Z_p^*` has a unique element of order `2`. Shoup, Exercise 6.49
(project item Exercise 6.6.4, §6.6), generalizes this: if `G` is a finite abelian group of even
order `n` with a unique element of order `2`, then

- (1) `G ≅ Z_{2^e} × Z_{m_1} × ⋯ × Z_{m_k}` with `e > 0` and all `m_i` odd, and
- (2) `2G = G{n/2}`, i.e. the double subgroup of `G` is the subgroup killed by `n/2`.

Translation. `G : Type u` is the finite abelian group (`AddCommGroup` with `Finite G`); the order
`n` is `Fintype.card G`, and "even order" is `Even (Fintype.card G)`. "`G` contains a unique
element of order `2`" is stated as the existence of `y` with `addOrderOf y = 2` together with
`∀ x, addOrderOf x = 2 → x = y`. The ordered factor presentation of (1) is the explicit carrier
`splitProduct t e m` of `Ch6.Exercise_6_6_4_ProductSplitting`, with `Z_{2^e}` the distinguished
factor the remaining factors `Z_{m (Fin.succ i)}`, `i : Fin t`; the source's `m_i` are the
entries of `m` at `Fin.succ i`, so `t` is the source's `k`. The auxiliary slot `m 0` is unused
because `splitProduct` only reads the entries `m (Fin.succ i)`.

For (2), `2G` is mathlib's `AddSubgroup.even G`, the subgroup of even elements (the image of
multiplication by `2`), and `G{n/2}` is the kernel of `zsmulAddGroupHom (Fintype.card G / 2)`,
the subgroup killed by `n/2` since an abelian group has order dividing its cardinality. Part (1)
enters (2) through the additive equivalence of `G` with an explicitly ordered cyclic product whose
first factor is `Z_{2^e}`; cyclic multiplication is additive scalar multiplication, so the source's
`m G` is mathlib's double subgroup. The cardinality `n` is expressed with `Fintype.card`, so `G`
carries the canonical `Fintype` instance alongside `Finite`, and the cardinality coherence
`Fintype.card G = 2 ^ e * ∏ i, m (Fin.succ i)` records that the split factors really are the
cyclicity data of `G`, not an unrelated product.
-/

public section

universe u

namespace Ch6

section

variable {G : Type u} [AddCommGroup G] [Finite G] [Fintype G]

/-- Exercise 6.6.4 (1): a finite abelian group `G` of even order containing a unique element `y`
of order `2` is isomorphic to `Z_{2^e} × Z_{m_1} × ⋯ × Z_{m_k}` with `e > 0` and all `m_i` odd,
and the cardinality satisfies `Fintype.card G = 2 ^ e * ∏ i, m (Fin.succ i)`. Here `Z_{2^e}` is
the distinguished `Fin 1` summand of `splitProduct t e m`, `t` is the source's `k`, and
`m (Fin.succ i)` is `m_i`. -/
theorem exercise_6_6_4_uniqueOrderTwo_product (h_even : Even (Fintype.card G))
    (h_unique : ∃ y : G, addOrderOf y = 2 ∧ ∀ x : G, addOrderOf x = 2 → x = y) :
    ∃ (t e : ℕ) (m : Fin (t + 1) → ℕ),
      0 < e ∧ (∀ i : Fin t, Odd (m (Fin.succ i))) ∧ Nonempty (G ≃+ splitProduct t e m) ∧
        Fintype.card G = 2 ^ e * ∏ i : Fin t, m (Fin.succ i) := sorry

/-- Exercise 6.6.4 (2): using the decomposition of clause (1) of `G` as
`G ≃+ splitProduct t e m` with distinguished factor `Z_{2^e}`, `0 < e`, odd remaining
factors `m (Fin.succ i)`, and cardinality coherence
`Fintype.card G = 2 ^ e * ∏ i, m (Fin.succ i)`, the double subgroup `2G` equals the subgroup
`G{n/2}` killed by `n/2`, where `n = Fintype.card G`. In Lean, `2G` is `AddSubgroup.even G` and
`G{n/2}` is the kernel of `zsmulAddGroupHom (Fintype.card G / 2)`. -/
theorem exercise_6_6_4_uniqueOrderTwo_subgroup (h_even : Even (Fintype.card G))
    (h_unique : ∃ y : G, addOrderOf y = 2 ∧ ∀ x : G, addOrderOf x = 2 → x = y)
    {t e : ℕ} (m : Fin (t + 1) → ℕ)
    (he : 0 < e) (hodd : ∀ i : Fin t, Odd (m (Fin.succ i)))
    (hsplit : Nonempty (G ≃+ splitProduct t e m))
    (hcard : Fintype.card G = 2 ^ e * ∏ i : Fin t, m (Fin.succ i)) :
    AddSubgroup.even G = (zsmulAddGroupHom (Fintype.card G / 2) : G →+ G).ker := sorry


/-- Under the source hypotheses, the doubled subgroup is exactly the indicated kernel. -/
theorem exercise_6_6_4_doubling_eq_kernel (h_even : Even (Fintype.card G))
    (h_unique : ∃! y : G, addOrderOf y = 2) :
    AddSubgroup.even G = (zsmulAddGroupHom (Fintype.card G / 2) : G →+ G).ker :=
  sorry

end

section

variable {G : Type u} [AddCommGroup G]

/-- Membership form of the identification `2G = {x | ∃ g, 2 • g = x}`: an element of `G` lies in
the double subgroup exactly when it is twice another element. -/
theorem mem_even_iff_exists_two_smul {x : G} :
    x ∈ AddSubgroup.even G ↔ ∃ g : G, 2 • g = x := sorry

/-- Membership form of `G{n/2}`: an element of `G` lies in the kernel of multiplication by
`n/2` exactly when `n/2` kills it. -/
theorem mem_multiplicationKernel_iff {k : ℕ} {x : G} :
    x ∈ (zsmulAddGroupHom k : G →+ G).ker ↔ k • x = 0 := sorry

end

end Ch6

end
