/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.Bitwise
public import Mathlib.Data.Int.DivMod

/-!
# Word-level C/Java bit operations on sign-extended two's-complement values

The book's C/Java-programmer exercise asks to evaluate `(-17) & 3` and `(-17) >> 2` and to
compare them with `(-17) mod 4` and `⌊-17/4⌋`. The C/Java operators act on two's-complement
bit patterns, sign-extending a negative operand across all higher bits.

* `signBits m x` is the infinite two's-complement word whose low `m` bits agree with the integer
  and whose higher bits all equal the sign bit of that integer.
* `sarWord _m x k` is the sign-extending arithmetic right shift `Int.shiftRight x k` of `x`
  itself by `k` bits; the first argument `_m` is retained only as an inert reading parameter for
  the width named in the source and does not affect the operation.
* `bandWord m x y` is the bitwise AND of the `m`-bit words `signBits m x` and `signBits m y`,
  sign-extended.
* `lowMask k` is the C/Java mask `2 ^ k - 1`, whose low `k` bits are set.

The comparison lemmas record that the sign-extending word shift is exactly the floor quotient,
while the word AND keeps only the low bits of the value, so it agrees with the nonnegative floor
remainder and disagrees with the truncating C/Java remainder of a negative dividend.
-/

public section

namespace Ch3.SignedShift

open Int

/-- The `m`-bit two's-complement word of `x`, sign-extended to an infinite bit pattern and read
back as an integer: the low `m` bits are the residue of `x` modulo `2 ^ m`, the high bits are all
equal to that residue's sign bit. -/
def signBits (m : ℕ) (x : ℤ) : ℤ :=
  let r := Int.emod x (2 ^ m)
  if 0 ≤ r then r else r - 2 ^ m

/-- The C/Java arithmetic right shift `x >> k`: `sarWord _m x k` shifts `x` itself right by `k`
bits with sign extension, via `Int.shiftRight x k`. Since `Int.shiftRight` already sign-extends,
the operation does not depend on `_m`, which is retained only as an inert reading parameter for the
word width named in the source. -/
def sarWord (_m : ℕ) (x : ℤ) (k : ℕ) : ℤ :=
  Int.shiftRight x k

/-- The C/Java bitwise AND `x & y` on `m`-bit two's-complement words of `x` and `y`,
sign-extended back to an integer. -/
def bandWord (m : ℕ) (x y : ℤ) : ℤ :=
  Int.land (signBits m x) (signBits m y)

/-- The C/Java mask `2 ^ k - 1`: the low `k` bits are set, all higher bits are cleared. -/
def lowMask (k : ℕ) : ℤ :=
  (2 ^ k : ℤ) - 1

/-- For a positive shift amount `k`, the sign-extending arithmetic shift is the floor quotient:
shifting `x` right by `k` bits divides by `2 ^ k` and rounds down, matching `⌊x / 2 ^ k⌋`. -/
theorem sarWord_eq_fdiv (x : ℤ) (k : ℕ) (hk0 : 0 < k) :
    sarWord 64 x k = Int.fdiv x ((2 : ℤ) ^ k) :=
  sorry

/-- For a positive shift amount `k`, the sign-extending shift agrees with the chapter's floor
quotient `⌊x / 2 ^ k⌋`, i.e. with Lean's `Int.ediv`; the inert width parameter `m` plays no role in
the identity. -/
theorem sarWord_eq_ediv (m : ℕ) (hm : 64 ≤ m) (x : ℤ) (k : ℕ) (hk0 : 0 < k) :
    sarWord m x k = Int.ediv x ((2 : ℤ) ^ k) :=
  sorry

/-- The C/Java AND with the low-`k`-bit mask keeps only the low bits of the sign-extended word, so
it equals the nonnegative residue `x mod 2 ^ k`; this is why `(-17) & 3` is `3`. -/
theorem bandWord_lowMask_eq_emod (m : ℕ) (x : ℤ) (k : ℕ) (hk : k ≤ m) :
    bandWord m x (lowMask k) = Int.emod x ((2 : ℤ) ^ k) :=
  sorry

/-- The C/Java AND with the low-`k`-bit mask differs from the truncating C/Java remainder when the
dividend is negative (and not the distinguished value `-(2 ^ k)`) and the mask fits in the word
(`k < m`): both have modulus `2 ^ k`, but `Int.tmod` carries the sign of the dividend. -/
theorem bandWord_lowMask_ne_tmod_of_neg (m : ℕ) (x : ℤ) (k : ℕ) (hmk : k < m) (hk0 : 0 < k)
    (hx : x < 0) (hx_ne : x ≠ -(2 : ℤ) ^ k) :
    bandWord m x (lowMask k) ≠ Int.tmod x ((2 : ℤ) ^ k) :=
  sorry

end Ch3.SignedShift

end
