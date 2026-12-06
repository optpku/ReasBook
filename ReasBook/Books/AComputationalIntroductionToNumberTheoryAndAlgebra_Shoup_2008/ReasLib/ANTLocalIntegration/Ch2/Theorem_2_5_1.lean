/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Theorem_2_2_3_Representative
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Int.Interval

/-!
# Theorem 2.5.1: residue classes, interval representatives, and the ring dictionary

For a positive integer `n`, the residue ring `Z_n` is mathlib's `ZMod n`. It has exactly `n`
elements, namely the classes of `0, …, n - 1`; every class has a unique integer representative in
each half-open interval `[x, x + n)`; and addition and multiplication of classes are the ring
operations of `ZMod n`, with the dictionary `[a] + [b] = [a + b]`, `[a] * [b] = [a * b]`, and
`[a] + [b] = [c] ↔ a + b ≡ c (mod n)`, `[a] * [b] = [c] ↔ a * b ≡ c (mod n)`.

The balanced listings of the source are the image of `[-n/2, n/2)` under the cast into `ZMod n`:
for odd `n = 2 * m + 1` these are `-m, … , m`, and for even `n = 2 * m` they are
`-m, … , m - 1`. The integer interval is written using floor division and the two parity-indexed listings are
recovered by `balanceInterval_odd` and `balanceInterval_even`.

Translations used below: `[a]` is `(a : ZMod n)`, `Z_n` is `ZMod n`, and the uniqueness clause is
stated for the class `a : ZMod n` itself, with the existential integer `z` required to cast to that
class. The canonical witness is `Int.ModEq.residue n (ZMod.cast a) x`; classes have no bundled
carrier of their own. Added `ZMod` declarations live in the project owner namespace `Ch2.ZMod`
rather than extending mathlib's `ZMod` namespace.
-/

public section

open Int

namespace Ch2.ZMod

/-- Every residue class has exactly one integer representative in any real interval [x,x+n). -/
theorem existsUnique_intCast_mem_real_Ico {n : ℕ} [NeZero n]
    (hn : 0 < n) (a : ZMod n) (x : ℝ) :
    ∃! z : ℤ, (z : ℝ) ∈ Set.Ico x (x + n) ∧ (z : ZMod n) = a := by
  have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
  refine ⟨Int.ModEq.residue n (ZMod.cast a) x, ⟨Int.ModEq.residue_mem_interval _ _ _ hn', ?_⟩, ?_⟩
  · exact ((ZMod.intCast_eq_intCast_iff _ _ n).mpr
        (Int.ModEq.residue_modEq _ _ _ hn')).trans (ZMod.intCast_zmod_cast a)
  · intro z hz
    apply Int.ModEq.eq_residue_of_mem_interval_and_modEq _ _ _ hn' hz.1
    apply (ZMod.intCast_eq_intCast_iff _ _ n).mp
    simpa only [ZMod.intCast_zmod_cast] using hz.2

/-- Theorem 2.5.1. For `0 < n`, every residue class `a : ZMod n` and every integer origin
`x`, there is a unique integer `z` in `[x, x + n)` whose class is `a`; with the standard
listing `0, 1, …, n - 1`, this says that `Z_n` consists of the `n` distinct classes
`[0], [1], …, [n - 1]`, each of which meets every interval `[x, x + n)` exactly once. -/
theorem existsUnique_intCast_mem_Ico {n : ℕ} [NeZero n] (hn : 0 < n) (a : ZMod n) (x : ℤ) :
    ∃! z : ℤ, z ∈ Set.Ico x (x + n) ∧ (z : ZMod n) = a := by
  obtain ⟨z, hz, hu⟩ := existsUnique_intCast_mem_real_Ico hn a (x : ℝ)
  have aux (y : ℤ) : (y : ℝ) ∈ Set.Ico (x : ℝ) ((x : ℝ) + n) ↔ y ∈ Set.Ico x (x + n) := by
    simp only [Set.mem_Ico]
    norm_cast
  exact ⟨z, ⟨(aux z).mp hz.1, hz.2⟩, fun y hy ↦ hu y ⟨(aux y).mpr hy.1, hy.2⟩⟩

/-- Theorem 2.5.1 (2). For `0 < n`, every class `a : ZMod n` and every integer origin `x`, the
canonical integer `Int.ModEq.residue n (ZMod.cast a) x` lies in the interval `[x, x + n)`. -/
theorem residue_mem_Ico {n : ℕ} [NeZero n] (hn : 0 < n) (a : ZMod n) (x : ℤ) :
    Int.ModEq.residue n (ZMod.cast a) (x : ℝ) ∈ Set.Ico x (x + n) := by
  have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
  have h := Int.ModEq.residue_mem_interval (n : ℤ) (ZMod.cast a) (x : ℝ) hn'
  simp only [Set.mem_Ico] at h ⊢
  exact_mod_cast h

/-- Theorem 2.5.1 (3). For `0 < n`, the canonical integer
`Int.ModEq.residue n (ZMod.cast a) x` is congruent to the chosen integer representative
`ZMod.cast a` of the class `a : ZMod n` modulo `n`. -/
theorem residue_modEq {n : ℕ} [NeZero n] (hn : 0 < n) (a : ZMod n) (x : ℤ) :
    Int.ModEq.residue n (ZMod.cast a) (x : ℝ) ≡ (ZMod.cast a : ℤ) [ZMOD n] := by
  exact Int.ModEq.residue_modEq _ _ _ (by exact_mod_cast hn)

/-- Theorem 2.5.1 (4). For `0 < n`, the canonical interval representative
`Int.ModEq.residue n (ZMod.cast a) x` casts back to the residue class `a : ZMod n`. -/
theorem residue_cast {n : ℕ} [NeZero n] (hn : 0 < n) (a : ZMod n) (x : ℤ) :
    ((Int.ModEq.residue n (ZMod.cast a) (x : ℝ) : ℤ) : ZMod n) = a := by
  exact ((ZMod.intCast_eq_intCast_iff _ _ n).mpr (residue_modEq hn a x)).trans
    (ZMod.intCast_zmod_cast a)

/-- Theorem 2.5.1 (5). For `0 < n`, the canonical interval representative is unique: every
class `a : ZMod n`, integer origin `x`, and integer `z` in `[x, x + n)` whose class is `a`
satisfies `z = Int.ModEq.residue n (ZMod.cast a) x`. -/
theorem eq_residue_cast_of_mem_Ico {n : ℕ} [NeZero n] (hn : 0 < n) (a : ZMod n) (x : ℤ)
    {z : ℤ} (hz : z ∈ Set.Ico x (x + n)) (hz_cast : (z : ZMod n) = a) :
    z = Int.ModEq.residue n (ZMod.cast a) (x : ℝ) := by
  apply Int.ModEq.eq_residue_of_mem_interval_and_modEq _ _ _ (by exact_mod_cast hn)
  · simp only [Set.mem_Ico] at hz ⊢
    exact_mod_cast hz
  · exact (ZMod.intCast_eq_intCast_iff _ _ n).mp (by simpa only [ZMod.intCast_zmod_cast])

/-- Theorem 2.5.1 (6). The standard representatives `0, 1, …, n - 1` of the residue classes
modulo `n`, as a finite set of residue classes; the finite-set owner behind the exhaustiveness
clause. -/
def standardClasses (n : ℕ) : Finset (ZMod n) :=
  Finset.image (fun i : ℕ ↦ (i : ZMod n)) (Finset.range n)

/-- The defining equation of `standardClasses`: it is the image of `{0, …, n - 1}` under the
natural cast into `ZMod n`. -/
theorem standardClasses_def (n : ℕ) :
    standardClasses n = Finset.image (fun i : ℕ ↦ (i : ZMod n)) (Finset.range n) := by
  unfold standardClasses
  rfl

/-- The standard representatives `0, 1, …, n - 1` exhaust the residue classes modulo `n`, so
they are `n` distinct classes. -/
theorem standardClasses_eq_univ {n : ℕ} [NeZero n] :
    standardClasses n = Finset.univ := by
  classical
  ext a
  simp only [standardClasses_def, Finset.mem_image, Finset.mem_range, Finset.mem_univ, iff_true]
  exact ⟨a.val, ZMod.val_lt a, ZMod.natCast_zmod_val a⟩

/-- The standard listing exhibits `n` distinct residue classes. -/
theorem standardClasses_card (n : ℕ) : (standardClasses n).card = n := by
  by_cases hn : n = 0
  · simp [hn, standardClasses_def]
  · letI : NeZero n := ⟨hn⟩
    rw [standardClasses_eq_univ, Finset.card_univ, ZMod.card]

/-- Theorem 2.5.1 (7). The balanced listing of the residue classes modulo `n` for odd
`n = 2 * m + 1`, as the image of `{-m, …, m}` under the cast into `ZMod n`; this is the source
list `-(n - 1)/2, …, -1, 0, 1, …, (n - 1)/2`. -/
def balancedClassesOdd (m n : ℕ) : Finset (ZMod n) :=
  Finset.image (fun k : ℤ ↦ (k : ZMod n)) (Finset.Icc (-(m : ℤ)) (m : ℤ))

/-- Theorem 2.5.1 (8). The balanced listing of the residue classes modulo `n` for even
`n = 2 * m`, as the image of `{-m, …, m - 1}` under the cast into `ZMod n`; this is the source
list `-n/2, …, -1, 0, 1, …, n/2 - 1`. -/
def balancedClassesEven (m n : ℕ) : Finset (ZMod n) :=
  Finset.image (fun k : ℤ ↦ (k : ZMod n)) (Finset.Ico (-(m : ℤ)) (m : ℤ))

/-- Theorem 2.5.1 (9). The balanced representatives of the residue classes modulo `n`, as the
integer representatives in the single half-open interval `[-n/2, n/2)` cast into `ZMod n`. -/
def balanceInterval (n : ℕ) : Finset (ZMod n) :=
  Finset.image (fun k : ℤ ↦ (k : ZMod n)) (Finset.Ico (-((n : ℤ) / 2)) (((n : ℤ) + 1) / 2))

/-- The defining equation of `balanceInterval`. -/
theorem balanceInterval_def (n : ℕ) :
    balanceInterval n =
      Finset.image (fun k : ℤ ↦ (k : ZMod n)) (Finset.Ico (-((n : ℤ) / 2)) (((n : ℤ) + 1) / 2)) := by
  unfold balanceInterval
  rfl

/-- For odd `n = 2 * m + 1`, the interval `[-n/2, n/2)` is `[-m, m + 1)`, whose integer points are
`-m, …, m`; hence `balanceInterval` is the odd balanced listing for `0 < m`. -/
theorem balanceInterval_odd (m : ℕ) :
    balanceInterval (2 * m + 1) =
      Finset.image (fun k : ℤ ↦ (k : ZMod (2 * m + 1))) (Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
  rw [balanceInterval_def]
  congr 1
  have hm : (((2 * m + 1 : ℕ) : ℤ) / 2) = m := by
    push_cast
    omega
  have hm' : ((((2 * m + 1 : ℕ) : ℤ) + 1) / 2) = (m : ℤ) + 1 := by
    push_cast
    omega
  rw [hm, hm']
  ext i
  simp only [Finset.mem_Ico, Finset.mem_Icc]
  omega

/-- For even `n = 2 * m`, the interval `[-n/2, n/2)` is exactly `[-m, m)`; hence
`balanceInterval` is the even balanced listing. -/
theorem balanceInterval_even (m : ℕ) :
    balanceInterval (2 * m) =
      Finset.image (fun k : ℤ ↦ (k : ZMod (2 * m))) (Finset.Ico (-(m : ℤ)) (m : ℤ)) := by
  rw [balanceInterval_def]
  have hm : (((2 * m : ℕ) : ℤ) / 2) = m := by
    push_cast
    omega
  have hm' : ((((2 * m : ℕ) : ℤ) + 1) / 2) = m := by
    push_cast
    omega
  rw [hm, hm']

/-- The defining equation of `balancedClassesOdd`. -/
theorem balancedClassesOdd_def (m n : ℕ) :
    balancedClassesOdd m n =
      Finset.image (fun k : ℤ ↦ (k : ZMod n)) (Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
  unfold balancedClassesOdd
  rfl

/-- The defining equation of `balancedClassesEven`. -/
theorem balancedClassesEven_def (m n : ℕ) :
    balancedClassesEven m n =
      Finset.image (fun k : ℤ ↦ (k : ZMod n)) (Finset.Ico (-(m : ℤ)) (m : ℤ)) := by
  unfold balancedClassesEven
  rfl

/-- Theorem 2.5.1 (10). For odd `n = 2 * m + 1` with `0 < m`, the balanced representatives of the
residue classes modulo `n` are the odd balanced listing `balancedClassesOdd m n`. -/
theorem balancedClasses_odd (m : ℕ) {n : ℕ} [NeZero n] (hn : n = 2 * m + 1) :
    (Finset.univ : Finset (ZMod n)) = balancedClassesOdd m n := by
  subst n
  classical
  ext a
  simp only [balancedClassesOdd_def, Finset.mem_image, Finset.mem_univ, true_iff, Finset.mem_Icc]
  obtain ⟨z, hz, _⟩ := existsUnique_intCast_mem_Ico (by omega : 0 < 2 * m + 1) a (-(m : ℤ))
  refine ⟨z, ⟨hz.1.1, ?_⟩, hz.2⟩
  have hz' := hz.1.2
  push_cast at hz'
  omega

/-- Theorem 2.5.1 (11). For even `n = 2 * m` with `0 < m`, the balanced representatives of the
residue classes modulo `n` are the even balanced listing `balancedClassesEven m n`. -/
theorem balancedClasses_even (m : ℕ) (hm : 0 < m) {n : ℕ} [NeZero n] (hn : n = 2 * m) :
    (Finset.univ : Finset (ZMod n)) = balancedClassesEven m n := by
  subst n
  classical
  ext a
  simp only [balancedClassesEven_def, Finset.mem_image, Finset.mem_univ, true_iff, Finset.mem_Ico]
  obtain ⟨z, hz, _⟩ := existsUnique_intCast_mem_Ico (by omega : 0 < 2 * m) a (-(m : ℤ))
  refine ⟨z, ⟨hz.1.1, ?_⟩, hz.2⟩
  have hz' := hz.1.2
  push_cast at hz'
  omega

/-- Theorem 2.5.1 (12). For even `n = 2 * m`, the even balanced listing and the standard listing
represent the same set of residue classes modulo `n`; the parity formulas `[k]` and `[k + n]`
identify `-m, …, m - 1` with `0, …, n - 1`. -/
theorem even_balancedClasses_eq_standard (m : ℕ) {n : ℕ} [NeZero n] (hn : n = 2 * m) :
    balancedClassesEven m n = standardClasses n := by
  have hm : 0 < m := by
    have hp := Nat.pos_of_ne_zero (NeZero.ne n)
    omega
  rw [standardClasses_eq_univ]
  exact (balancedClasses_even m hm hn).symm

/-- The residues of the canonical integer representatives are the ring operations of `ZMod n`:
`[a] + [b] = [a + b]`. -/
theorem intCast_add {n : ℕ} (a b : ℤ) :
    ((a + b : ℤ) : ZMod n) = (a : ZMod n) + (b : ZMod n) :=
  Int.cast_add a b

/-- The residues of the canonical integer representatives are the ring operations of `ZMod n`:
`[a] * [b] = [a * b]`. -/
theorem intCast_mul {n : ℕ} (a b : ℤ) :
    ((a * b : ℤ) : ZMod n) = (a : ZMod n) * (b : ZMod n) :=
  Int.cast_mul a b

/-- Theorem 2.5.1 (13). Addition of residue classes is well defined: the class `[a + b]` of the
sum, and the sum of the classes `[a]` and `[b]`, agree; hence replacing `a`, `b` by congruent
integers `a'`, `b'` leaves `[a + b] = [a' + b']` unchanged. -/
theorem add_wellDefined {n : ℕ} {a a' b b' : ℤ} (ha : (a : ZMod n) = (a' : ZMod n))
    (hb : (b : ZMod n) = (b' : ZMod n)) :
    ((a + b : ℤ) : ZMod n) = ((a' + b' : ℤ) : ZMod n) := by
  rw [intCast_add, intCast_add, ha, hb]

/-- Theorem 2.5.1 (14). Multiplication of residue classes is well defined: the class `[a * b]`
of the product, and the product of the classes `[a]` and `[b]`, agree; hence replacing `a`, `b` by
congruent integers `a'`, `b'` leaves `[a * b] = [a' * b']` unchanged. -/
theorem mul_wellDefined {n : ℕ} {a a' b b' : ℤ} (ha : (a : ZMod n) = (a' : ZMod n))
    (hb : (b : ZMod n) = (b' : ZMod n)) :
    ((a * b : ℤ) : ZMod n) = ((a' * b' : ℤ) : ZMod n) := by
  rw [intCast_mul, intCast_mul, ha, hb]

/-- Theorem 2.5.1 (15). The addition dictionary for residue classes: `[a] + [b] = [c]` if and
only if `a + b ≡ c (mod n)`. -/
theorem add_eq_iff_modEq {n : ℕ} (a b c : ℤ) :
    (a : ZMod n) + (b : ZMod n) = (c : ZMod n) ↔ a + b ≡ c [ZMOD n] := by
  rw [← intCast_add]
  exact ZMod.intCast_eq_intCast_iff _ _ _

/-- Theorem 2.5.1 (16). The multiplication dictionary for residue classes: `[a] * [b] = [c]` if
and only if `a * b ≡ c (mod n)`. -/
theorem mul_eq_iff_modEq {n : ℕ} (a b c : ℤ) :
    (a : ZMod n) * (b : ZMod n) = (c : ZMod n) ↔ a * b ≡ c [ZMOD n] := by
  rw [← intCast_mul]
  exact ZMod.intCast_eq_intCast_iff _ _ _

end Ch2.ZMod

/-! Canonical mathlib facts underlying Theorem 2.5.1: the cardinality of `ZMod n`, its class
representatives, and the cast dictionary. -/
#check (ZMod.card : ∀ (n : ℕ) [Fintype (ZMod n)], Fintype.card (ZMod n) = n)
#check (ZMod.natCast_zmod_val : ∀ {n : ℕ} [NeZero n] (a : ZMod n), (a.val : ZMod n) = a)
#check (ZMod.val_lt : ∀ {n : ℕ} [NeZero n] (a : ZMod n), a.val < n)
