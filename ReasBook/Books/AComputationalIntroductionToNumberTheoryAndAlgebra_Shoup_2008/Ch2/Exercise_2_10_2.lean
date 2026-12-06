/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Finset.Sym

/-!
# Exercise 2.10.2: the sets `C` and `D` for `p = 11`, `α = -1`

Source (Shoup, Exercise 2.34 / item label `Exercise 2.10.2`). In the proof of Euler's criterion
(Theorem 2.21) the source groups the units of `Z_p^*` into pairs `{κ, λ}` of distinct elements
and defines

`C := {{κ, λ} ∈ P : κ * λ = α}` and `D := {{κ, λ} ∈ P : κ * λ = 1}`,

where `P := {S ⊆ Z_p^* : |S| = 2}`. This file computes both sets for `p = 11` and `α = -1`.
Unordered pairs are represented by `Sym2 (ZMod 11)ˣ` with `Sym2.mk κ λ` for `{κ, λ}`.

For `p = 11` the units are `[±1], [±2], [±3], [±4], [±5]`, and pairing `κ` with
`α / κ = -κ⁻¹` for `α = -1` gives the five pairs of `C`, while pairing `κ` with `κ⁻¹` for
`κ ∉ {[±1]}` gives the four pairs of `D`.
-/

public section

namespace ZMod.Eleven

/-- The ten units `[1], …, [10]` of `Z_11^*`, indexed by `k : Fin 10` with value `k + 1`. -/
def unit (k : Fin 10) : (ZMod 11)ˣ :=
  ZMod.unitOfCoprime (k.val + 1) (by revert k; decide)

/-- The unit `[1]` modulo `11`. -/
def one : (ZMod 11)ˣ := unit ⟨0, by decide⟩

/-- The unit `[2]` modulo `11`. -/
def two : (ZMod 11)ˣ := unit ⟨1, by decide⟩

/-- The unit `[3]` modulo `11`. -/
def three : (ZMod 11)ˣ := unit ⟨2, by decide⟩

/-- The unit `[4]` modulo `11`. -/
def four : (ZMod 11)ˣ := unit ⟨3, by decide⟩

/-- The unit `[5]` modulo `11`. -/
def five : (ZMod 11)ˣ := unit ⟨4, by decide⟩

/-- The unit `[6]` modulo `11`. -/
def six : (ZMod 11)ˣ := unit ⟨5, by decide⟩

/-- The unit `[7]` modulo `11`. -/
def seven : (ZMod 11)ˣ := unit ⟨6, by decide⟩

/-- The unit `[8]` modulo `11`. -/
def eight : (ZMod 11)ˣ := unit ⟨7, by decide⟩

/-- The unit `[9]` modulo `11`. -/
def nine : (ZMod 11)ˣ := unit ⟨8, by decide⟩

/-- The unit `[10] = [-1]` modulo `11`. -/
def ten : (ZMod 11)ˣ := unit ⟨9, by decide⟩

/-- The underlying residue of `unit k` is `k + 1` modulo `11`. -/
theorem unit_coe (k : Fin 10) : ((unit k : (ZMod 11)ˣ) : ZMod 11) = (k.val + 1 : ℕ) :=
  sorry

/-- The source set `P := {S ⊆ Z_11^* : |S| = 2}` of unordered pairs of distinct units,
presented as the `Sym2` elements of the unit group that are not on the diagonal. -/
def P : Finset (Sym2 (ZMod 11)ˣ) :=
  Finset.univ.filter fun p ↦ ¬ Sym2.IsDiag p

/-- The predicate `{κ, λ} ↦ κ * λ = α` on unordered pairs of units, well defined by
commutativity of multiplication. -/
def prodEq (α : (ZMod 11)ˣ) : Sym2 (ZMod 11)ˣ → Prop :=
  Sym2.lift ⟨fun κ μ ↦ κ * μ = α,
    fun κ μ ↦ propext (by simpa using congrArg (fun t ↦ t = α) (mul_comm κ μ))⟩

/-- The predicate `prodEq α` holds of `Sym2.mk κ λ` exactly when `κ * λ = α`. -/
theorem prodEq_mk {α κ μ : (ZMod 11)ˣ} : prodEq α (Sym2.mk κ μ) ↔ κ * μ = α :=
  Iff.rfl

/-- The predicate `{κ, λ} ↦ κ ≠ λ` on unordered pairs of units, well defined because
equality is symmetric. -/
def isPair : Sym2 (ZMod 11)ˣ → Prop :=
  Sym2.lift ⟨fun κ μ ↦ κ ≠ μ, fun _ _ ↦ propext (ne_comm)⟩

/-- The predicate `isPair` holds of `Sym2.mk κ μ` exactly when `κ ≠ μ`. -/
theorem isPair_mk (κ μ : (ZMod 11)ˣ) : isPair (Sym2.mk κ μ) ↔ κ ≠ μ :=
  Iff.rfl

/-- For an explicit target `α`, the product predicate on pairs is decidable. -/
instance prodEq_decidablePred (α : (ZMod 11)ˣ) : DecidablePred (prodEq α) :=
  fun p ↦ p.recOnSubsingleton fun κ μ ↦ decidable_of_iff' (κ * μ = α) prodEq_mk

/-- A `Sym2` element of the unit group is a source pair `P`-member exactly when it is
`Sym2.mk κ λ` for distinct units `κ ≠ λ`. -/
theorem mem_P_iff {p : Sym2 (ZMod 11)ˣ} : p ∈ P ↔ isPair p :=
  sorry

/-- Exercise 2.10.2 (1): the set `C := {{κ, λ} ∈ P : κ * λ = -1}` in `Z_11^*`. -/
def C : Finset (Sym2 (ZMod 11)ˣ) :=
  P.filter fun p ↦ prodEq (-1) p

/-- Exercise 2.10.2 (2): the set `D := {{κ, λ} ∈ P : κ * λ = 1}` in `Z_11^*`. -/
def D : Finset (Sym2 (ZMod 11)ˣ) :=
  P.filter fun p ↦ prodEq 1 p

/-- Exercise 2.10.2 (1): `C` consists of the pairs `{[1], [10]}`, `{[2], [5]}`, `{[3], [7]}`,
`{[4], [8]}`, `{[6], [9]}` modulo `11`, the pairs `{κ, -κ⁻¹}`. -/
theorem C_eq : C =
    {Sym2.mk one ten, Sym2.mk two five, Sym2.mk three seven, Sym2.mk four eight,
      Sym2.mk six nine} :=
  sorry

/-- Exercise 2.10.2 (2): `D` consists of the pairs `{[2], [6]}`, `{[3], [4]}`, `{[5], [9]}`,
`{[7], [8]}`, the pairs `{κ, κ⁻¹}` of distinct inverse units. -/
theorem D_eq : D =
    {Sym2.mk two six, Sym2.mk three four, Sym2.mk five nine, Sym2.mk seven eight} :=
  sorry

/-- Exercise 2.10.2 (1): the unordered-pair membership characterization of `C`: a unit
pair lies in `C` exactly when its two members are distinct and multiply to `-1`. -/
theorem mem_C_iff {p : Sym2 (ZMod 11)ˣ} :
    p ∈ C ↔ prodEq (-1) p ∧ isPair p :=
  sorry

/-- Exercise 2.10.2 (2): the unordered-pair membership characterization of `D`: a unit
pair lies in `D` exactly when its two members are distinct and multiply to `1`. -/
theorem mem_D_iff {p : Sym2 (ZMod 11)ˣ} :
    p ∈ D ↔ prodEq 1 p ∧ isPair p :=
  sorry

/-- Exercise 2.10.2 (1): the set `C` has five elements. -/
theorem C_card : C.card = 5 :=
  sorry

/-- Exercise 2.10.2 (2): the set `D` has four elements. -/
theorem D_card : D.card = 4 :=
  sorry

end ZMod.Eleven
