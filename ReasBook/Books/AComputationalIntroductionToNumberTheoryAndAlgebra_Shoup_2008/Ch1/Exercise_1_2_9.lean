/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.ModMul

/-!
# Exercise 1.2.9

For each positive integer `m`, let `I_m` denote `{0, …, m - 1}`, the type `Fin m`. For positive
integers `a` and `b`, the mixed-radix residue map

`τ : I_b × I_a → I_{a * b}`, `(s, t) ↦ (a * s + b * t) % (a * b)`,

is a bijection if and only if `gcd(a, b) = 1`. The reusable owner of `τ`, its value rule, and the
bijectivity criterion is `ReasLib.NumberTheory.ModMul`.
-/

/-
Exercise 1.2.9

For each positive integer `m`, let `{I}_{m}` denote `{0, …, m - 1}`. Let `a`, `b` be positive
integers, and consider the map

`τ : I_b × I_a → I_{a * b}`, `(s, t) ↦ (a * s + b * t) mod (a * b)`.

Then `τ` is a bijection if and only if `gcd(a, b) = 1`.
-/
#check (Nat.coprime_iff_bijective_modMulMap :
  ∀ {a b : ℕ} (ha : 0 < a) (hb : 0 < b),
    (Function.Bijective (Nat.modMulMap a b ha hb) ↔ a.Coprime b))
#check @Nat.modMulMap
#check @Nat.modMulMap_apply
