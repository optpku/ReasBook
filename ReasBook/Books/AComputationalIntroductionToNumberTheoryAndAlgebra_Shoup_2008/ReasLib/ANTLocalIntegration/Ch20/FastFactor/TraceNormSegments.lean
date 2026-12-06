/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.BlockEvaluation
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Exercise_20_5_6
import Mathlib.Data.Nat.Size
import Mathlib.Tactic

/-! Binary trace and norm accumulation for Shoup, Exercises 20.8–20.9.
A doubling shares its input segment. Each merge performs two modular
compositions and one polynomial addition or multiplication with reduction. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial

inductive SegmentKind
  | trace | norm

namespace SegmentKind
variable {F : Type*} [Field F]

def join {R : Type*} [CommRing R] : SegmentKind → R → R → R
  | .trace => (· + ·)
  | .norm => (· * ·)

def start {R : Type*} [CommRing R] : SegmentKind → R
  | .trace => 0
  | .norm => 1

noncomputable def value {R : Type*} [CommRing R] : SegmentKind → ℕ → ℕ → R → R
  | .trace => traceAt
  | .norm => normAt

private theorem frob_pow [Fintype F] (f : F[X]) (i : ℕ) (a : AdjoinRoot f) :
    (FiniteField.frobeniusAlgHom F (AdjoinRoot f) ^ i) a = a ^ (Fintype.card F ^ i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', AlgHom.mul_apply, ih]
    change (a ^ (Fintype.card F ^ i)) ^ Fintype.card F = _
    rw [← pow_mul, pow_succ]

private theorem value_append [Fintype F] (kind : SegmentKind) (f : F[X])
    (a : AdjoinRoot f) (m n : ℕ) :
    kind.value (Fintype.card F) (m+n) a =
      kind.join (kind.value (Fintype.card F) m a)
        ((kind.value (Fintype.card F) n a) ^ (Fintype.card F ^ m)) := by
  rw [← frob_pow]
  have term (i : ℕ) :
      (FiniteField.frobeniusAlgHom F (AdjoinRoot f) ^ m) (a ^ (Fintype.card F ^ i)) =
        a ^ (Fintype.card F ^ (m+i)) := by
    rw [frob_pow, ← pow_mul, pow_add, mul_comm (Fintype.card F ^ m)]
  cases kind with
  | trace => simp only [value, join, traceAt, Finset.sum_range_add, map_sum, term]
  | norm => simp only [value, join, normAt, Finset.prod_range_add, map_prod, term]

/-- The first component advances X under Frobenius. The second carries the
trace or norm of the segment. Both components have reduced representatives. -/
noncomputable def merge (k : SegmentKind) (f : F[X]) (left right : F[X] × F[X]) :
    F[X] × F[X] :=
  (((right.1.comp left.1) %ₘ f), (k.join left.2 ((right.2.comp left.1) %ₘ f)) %ₘ f)

def Represents [Fintype F] (k : SegmentKind) (f : F[X]) (a : AdjoinRoot f)
    (m : ℕ) (s : F[X] × F[X]) : Prop :=
  s.1.degree < f.degree ∧ s.2.degree < f.degree ∧
    AdjoinRoot.mk f s.1 = AdjoinRoot.root f ^ (Fintype.card F ^ m) ∧
    AdjoinRoot.mk f s.2 = k.value (Fintype.card F) m a

theorem merge_spec [Fintype F] (k : SegmentKind) {f : F[X]} (hm : f.Monic)
    {a : AdjoinRoot f} {m n : ℕ} {l r : F[X] × F[X]}
    (hl : k.Represents f a m l) (hr : k.Represents f a n r) :
    k.Represents f a (m+n) (k.merge f l r) := by
  rcases hl with ⟨_, _, xl, vl⟩
  rcases hr with ⟨_, _, xr, vr⟩
  refine ⟨degree_modByMonic_lt _ hm, degree_modByMonic_lt _ hm, ?_, ?_⟩
  · change AdjoinRoot.mk f ((r.1.comp l.1) %ₘ f) = _
    rw [frobenius_composition _ _ _ _ xl, xr, ← pow_mul, pow_add, mul_comm]
  · change AdjoinRoot.mk f (_ %ₘ f) = _
    rw [AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub _ _), value_append]
    cases k <;> simp only [join, map_add, map_mul, frobenius_composition _ _ _ _ xl, vl, vr]

/-- Read the low-order bit last in the recursion. Only the left argument of the
doubling is computed, so each bit uses either one or two merges. -/
noncomputable def fromBits (k : SegmentKind) (f : F[X]) (one : F[X] × F[X]) :
    List Bool → F[X] × F[X]
  | [] => (X %ₘ f, k.start %ₘ f)
  | b :: bs =>
    let prev := k.fromBits f one bs
    let double := k.merge f prev prev
    if b then k.merge f double one else double

theorem fromBits_spec [Fintype F] (k : SegmentKind) (f xq u : F[X]) (hm : f.Monic)
    (hx : AdjoinRoot.mk f xq = AdjoinRoot.root f ^ Fintype.card F) (n : ℕ) :
    k.Represents f (AdjoinRoot.mk f u) n
      (k.fromBits f (xq %ₘ f, u %ₘ f) n.bits) := by
  have red (p : F[X]) := AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub p f)
  have single : k.Represents f (AdjoinRoot.mk f u) 1 (xq %ₘ f, u %ₘ f) := by
    refine ⟨degree_modByMonic_lt _ hm, degree_modByMonic_lt _ hm, ?_, ?_⟩
    · simpa only [red, pow_one] using hx
    · cases k <;> simp [value, traceAt, normAt, red]
  induction n using Nat.binaryRec' with
  | zero =>
    refine ⟨degree_modByMonic_lt _ hm, degree_modByMonic_lt _ hm, ?_, ?_⟩
    · simp [fromBits, red]
    · cases k <;> simp [fromBits, start, value, traceAt, normAt, red]
  | bit b n hb ih =>
    rw [Nat.bits_append_bit _ _ hb, fromBits]
    have dbl := k.merge_spec hm ih ih
    cases b with
    | false => simpa [Nat.bit_val, two_mul] using dbl
    | true => simpa [Nat.bit_val, two_mul] using k.merge_spec hm dbl single

/-- Number of merge calls made by the shared doubling recursion. -/
def mergeCount : List Bool → ℕ
  | [] => 0
  | b :: bs => mergeCount bs + (if b then 2 else 1)

theorem mergeCount_bits_le (n : ℕ) : mergeCount n.bits ≤ 2*n.size := by
  have count (bs : List Bool) : mergeCount bs ≤ 2*bs.length := by
    induction bs with
    | nil => simp [mergeCount]
    | cons b bs ih => cases b <;> simp only [mergeCount, List.length_cons, Bool.false_eq_true,
        if_false, if_true] <;> omega
  simpa only [Nat.size_eq_bits_len] using count n.bits

end SegmentKind
end ANTLocal.Ch20.FastFactor
