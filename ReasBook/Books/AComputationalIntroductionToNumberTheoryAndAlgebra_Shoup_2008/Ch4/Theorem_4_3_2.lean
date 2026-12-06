/-
Authors: Yankun Wang
-/

module
import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.OfFn

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch4.Theorem_4_3_2
import Mathlib.Data.Nat.GCD.BigOperators
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_2_2
public import Mathlib.Data.List.GetD
public import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch4.Theorem_4_3_1
import Mathlib.Tactic.NormNum

/-! # Theorem 4.3.2: effective Chinese remaindering on the integer RAM. -/

#check @CRT.existsUnique_effective_chineseRemainder
#check @CRT.sourceReconstruct

@[expose] public section

namespace CRT
open ANTLocal.IntRAM

/-- For the moduli of the effective CRT algorithm the sum of the operand
widths is at most twice the width of their product. This includes the empty
input family, whose product is one. -/
theorem source_modulus_widths {k : ℕ} (m : Fin k → ℕ) (hm : ∀ i, 1<m i) :
    (∑ i, (m i).size) ≤ 2*(∏ i, m i).size := by
  have each (i : Fin k) : 2 ≤ (m i).size := Nat.lt_size.mpr (by have := hm i;change 2 ≤ m i;omega)
  have lower (i : Fin k) : 2^((m i).size-1) ≤ m i := Nat.lt_size.mp (by have := each i;omega)
  have combined : 2^(∑ i, ((m i).size-1)) ≤ ∏ i, m i := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod' (fun i _ => lower i)
  have L := Nat.lt_size.mpr combined
  calc
    (∑ i, (m i).size) ≤ ∑ i, 2*((m i).size-1) := by
      apply Finset.sum_le_sum
      intro i _
      have := each i
      omega
    _ = 2*(∑ i, ((m i).size-1)) := by rw [Finset.mul_sum]
    _ ≤ _ := by omega

/-- Summing the schoolbook cofactor-division and modular-inverse operand
charges in the book's loop gives a quadratic bound in the product width. -/
theorem source_cofactor_bit_work {k : ℕ} (m : Fin k → ℕ) (hm : ∀ i, 1<m i) :
    let n := ∏ i, m i
    (∑ i, (n.size*(m i).size + (m i).size^2 + (n/m i).size*(m i).size)) ≤ 6*n.size^2 := by
  let n := ∏ i,m i
  have positive : 0<n := Finset.prod_pos (fun i _ => (hm i).pos)
  have widths := source_modulus_widths m hm
  have each (i : Fin k) : (m i).size ≤ n.size :=
    Nat.size_le_size (Nat.le_of_dvd positive (Finset.dvd_prod_of_mem m (Finset.mem_univ i)))
  calc
    (∑ i, (n.size*(m i).size + (m i).size^2 + (n/m i).size*(m i).size)) ≤ ∑ i, (3*n.size)*(m i).size := by
      apply Finset.sum_le_sum
      intro i _
      have a := Nat.mul_le_mul_right (m i).size (each i)
      have b := Nat.mul_le_mul_right (m i).size (Nat.size_le_size (Nat.div_le_self n (m i)))
      nlinarith
    _ = (3*n.size)*(∑ i,(m i).size) := by rw [Finset.mul_sum]
    _ ≤ 6*n.size^2 := by
      change (∑ i,(m i).size) ≤ 2*n.size at widths
      have b := Nat.mul_le_mul_left (3*n.size) widths
      nlinarith

private theorem sum_reduced_moduli {k : ℕ} (m : Fin k → ℕ) (hm : ∀ i, 1<m i)
    (J : Finset (Fin k)) : (∑ i ∈ J, (m i-1))+1 ≤ ∏ i ∈ J,m i := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J out ih =>
    rw [Finset.sum_insert out,Finset.prod_insert out]
    have a : 0<m i := (hm i).pos
    have b : 0<∏ j∈J,m j := Finset.prod_pos (fun j _ => (hm j).pos)
    have A := Nat.sub_add_cancel (show 1 ≤ m i by omega)
    have B := Nat.sub_add_cancel (show 1 ≤ ∏ j∈J,m j by omega)
    nlinarith [Nat.zero_le ((m i-1)*((∏ j∈J,m j)-1))]

/-- Even before its final modular reduction, every partial sum accumulated
by the CRT formula lies in [0,n²). Thus it fits two product-width words. -/
theorem source_partial_sum_fits {k : ℕ} (m a : Fin k → ℕ)
    (bounds : ∀ i, 1<m i ∧ a i<m i) (J : Finset (Fin k)) :
    let n := ∏ i,m i
    let total : ℤ := ∑ i ∈ J, (a i:ℤ)*(n/m i:ℕ)*ANT.Ch4.inverseMod (m i) ((n/m i)%m i)
    0 ≤ total ∧ total<(n:ℤ)^2 ∧ total.toNat<2^(2*n.size) := by
  let n := ∏ i,m i
  let e (i : Fin k) := (n/m i:ℕ)
  let term (i : Fin k) : ℤ := (a i:ℤ)*(e i:ℤ)*ANT.Ch4.inverseMod (m i) (e i%m i)
  have hp : 0<n := Finset.prod_pos (fun i _ => (bounds i).1.pos)
  have step (i : Fin k) : 0 ≤ term i ∧ term i ≤ ((m i-1:ℕ):ℤ)*n := by
    let inv := ANT.Ch4.inverseMod (m i) (e i%m i)
    have pos : (0:ℤ)<m i := by exact_mod_cast (bounds i).1.pos
    have il : 0 ≤ inv := Int.emod_nonneg _ pos.ne'
    have ih : inv ≤ (m i:ℤ) := (Int.emod_lt_of_pos _ pos).le
    have ae : (a i:ℤ) ≤ ((m i-1:ℕ):ℤ) := by exact_mod_cast (show a i ≤ m i-1 by have := bounds i;omega)
    have ec : e i*m i=n := Nat.div_mul_cancel (Finset.dvd_prod_of_mem m (Finset.mem_univ i))
    have ei : (e i:ℤ)*inv ≤ (n:ℤ) := by
      calc (e i:ℤ)*inv ≤ (e i:ℤ)*(m i:ℤ) := by gcongr
           _ = (n:ℤ) := by exact_mod_cast ec
    change 0 ≤ (a i:ℤ)*(e i:ℤ)*inv ∧ (a i:ℤ)*(e i:ℤ)*inv ≤ _
    refine ⟨by positivity,?_⟩
    rw [mul_assoc]
    exact mul_le_mul ae ei (by positivity) (by positivity)
  let z := ∑ i ∈ J,term i
  have lhs : 0 ≤ z := Finset.sum_nonneg (fun i _ => (step i).1)
  have ub : z ≤ ↑(∑ i ∈ J, (m i-1))*(n:ℤ) := by
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => (step i).2)
  have sub : (∑ i ∈ J, (m i-1)) ≤ ∑ i, (m i-1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) (fun _ _ _ => Nat.zero_le _)
  have small : (∑ i ∈ J, (m i-1)) < n :=
    lt_of_le_of_lt sub (sum_reduced_moduli m (fun i => (bounds i).1) Finset.univ)
  have strict : z<(n:ℤ)^2 := by
    rw [pow_two]
    exact ub.trans_lt (mul_lt_mul_of_pos_right (by exact_mod_cast small) (by exact_mod_cast hp))
  refine ⟨lhs,strict,?_⟩
  have smaller : z.toNat<n^2 := (Int.toNat_lt lhs).2 (by exact_mod_cast strict)
  calc z.toNat<n^2 := smaller
       _ < (2^n.size)^2 := by gcongr;exact Nat.lt_size_self n
       _ = 2^(2*n.size) := by rw [← pow_mul,Nat.mul_comm]

end CRT

namespace CRT
open ANTLocal.IntRAM

private theorem crt_digit_count (m : ℕ) : (binaryDigits m).length=max 1 m.size := by
  by_cases h : m=0
  · simp [h,binaryDigits]
  · have w : 1 ≤ m.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero h)
    simp [binaryDigits,h,Nat.digits_two_eq_bits,Nat.size_eq_bits_len,max_eq_right w]

private theorem crt_payload {k : ℕ} (m a : Fin k → ℕ) :
    (((List.ofFn fun i => [(m i:ℤ),(a i:ℤ)]).flatten).flatMap serializeInteger).length =
      ∑ i, (4+(binaryDigits (m i)).length+(binaryDigits (a i)).length) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ,List.flatten_cons,List.flatMap_append,List.length_append,Fin.sum_univ_succ]
    have u := ih (fun i => m i.succ) (fun i => a i.succ)
    rw [←u]
    simp [serializeInteger]
    omega

/-- All count, sign, digit-length and magnitude cells in the canonical
interleaved input for effective CRT occupy linear space in the product width. -/
theorem source_serialized_width {k : ℕ} (m a : Fin k → ℕ)
    (H : ∀ i, 1<m i ∧ a i<m i) :
    (serialize ((List.ofFn fun i => [(m i:ℤ),(a i:ℤ)]).flatten)).length ≤
      1+8*(∏ i,m i).size := by
  let n := ∏ i,m i
  have wid := source_modulus_widths m (fun i => (H i).1)
  have two : 2^k ≤ n := by
    have prod := Finset.prod_le_prod' (s:=Finset.univ) (f:=fun _ : Fin k => 2) (g:=m)
      (fun i _ => show 2 ≤ m i by have := H i;omega)
    simpa [n] using prod
  have ct : k<n.size := Nat.lt_size.mpr two
  have digi (i : Fin k) : (binaryDigits (m i)).length=(m i).size :=
    (crt_digit_count _).trans (max_eq_right (Nat.size_pos.mpr (H i).1.pos))
  have digA (i : Fin k) : (binaryDigits (a i)).length ≤ (m i).size := by
    rw [crt_digit_count]
    exact max_le (Nat.size_pos.mpr (H i).1.pos) (Nat.size_le_size (H i).2.le)
  have su : (∑ i, (4+(binaryDigits (m i)).length+(binaryDigits (a i)).length)) ≤
      4*k+2*(∑ i, (m i).size) := by
    calc _ ≤ ∑ i, (4+2*(m i).size) := by
           apply Finset.sum_le_sum
           intro i _
           rw [digi i];have := digA i;omega
         _ = _ := by rw [Finset.sum_add_distrib,←Finset.mul_sum];simp [Nat.mul_comm]
  change _ + 1 ≤ _
  rw [crt_payload]
  change (∑ i,(m i).size) ≤ 2*n.size at wid
  change _ ≤ 1+8*n.size
  omega

end CRT

namespace CRT.ScalarReconstruction

open ANTLocal ANTLocal.IntRAM

/-- One CRT term in the compact scalar input array. -/
structure Term where
  residue : ℕ
  modulus : ℕ
  inverse : ℕ

/-- Integer contribution to the cofactor sum. -/
def Term.value (n : ℕ) (t : Term) : ℤ :=
  (t.residue : ℤ) * (n / t.modulus : ℕ) * t.inverse

/-- The decoded scalar array starts at a caller-supplied address. Its
triples are the residue, modulus and cofactor inverse, in that order. -/
def Records (m : Memory) : ℕ → List Term → Prop
  | _, [] => True
  | index, t :: ts => m index = t.residue ∧ m (index + 1) = t.modulus ∧
      m (index + 2) = t.inverse ∧ Records m (index + 3) ts

private theorem records_preserved (m out : Memory) (index : ℕ) (records : List Term)
    (room : 8 ≤ index) (frozen : ∀ i, 8 ≤ i → out i = m i)
    (h : Records m index records) : Records out index records := by
  induction records generalizing index with
  | nil => trivial
  | cons t ts ih =>
    obtain ⟨a, n, u, rest⟩ := h
    exact ⟨(frozen _ room).trans a, (frozen _ (by omega)).trans n,
      (frozen _ (by omega)).trans u, ih (index+3) (by omega) rest⟩

/-- Actual CRT cofactor summation and final modular reduction on the
already decoded scalar records. Register 3 returns the representative. -/
def code : Program :=
  [.branch .eq (.direct 1) (.constant 0) 10,
   .arithmetic .add (.direct 2) (.constant 1) (.direct 4),
   .arithmetic .add (.direct 2) (.constant 2) (.direct 5),
   .arithmetic .div (.direct 0) (.indirect 4) (.direct 6),
   .arithmetic .mul (.indirect 2) (.direct 6) (.direct 6),
   .arithmetic .mul (.direct 6) (.indirect 5) (.direct 7),
   .arithmetic .add (.direct 3) (.direct 7) (.direct 3),
   .arithmetic .add (.direct 2) (.constant 3) (.direct 2),
   .arithmetic .sub (.direct 1) (.constant 1) (.direct 1),
   .branch .eq (.constant 0) (.constant 0) 0,
   .arithmetic .div (.direct 3) (.direct 0) (.direct 6),
   .arithmetic .mul (.direct 6) (.direct 0) (.direct 6),
   .arithmetic .sub (.direct 3) (.direct 6) (.direct 3),
   .halt]

private theorem add_run (P : Program) (s : State) (t u : ℕ) :
    run P s (t+u) = (run P s t).bind (fun x => run P x u) := by
  induction u with
  | zero => cases run P s t <;> rfl
  | succ u ih => rw [Nat.add_succ, run, ih]; simp [run, Option.bind_assoc]

private theorem next_step {s u v : State} {t : ℕ}
    (h : run code s t = some u) (e : step code u = some v) :
    run code s (t+1) = some v := by simp [run, h, e]

set_option linter.unusedSimpArgs false in
private theorem nonempty_run (m : Memory) (k n index : ℕ)
    (a modulus inv : ℕ) (acc : ℤ) (room : 8 ≤ index) (posA : 0 < modulus)
    (r0 : m 0 = n) (r1 : m 1 = (k+1:ℕ)) (r2 : m 2 = index) (r3 : m 3 = acc)
    (hR : m index = a) (hA : m (index + 1) = modulus) (hI : m (index + 2) = inv) :
    ∃ out, run code ⟨0, m⟩ 10 = some ⟨0, out⟩ ∧
      out 0 = n ∧ out 1 = k ∧ out 2 = (index + 3 : ℕ) ∧
      out 3 = acc + (a : ℤ) * (n / modulus : ℕ) * inv ∧
      ∀ i, 8 ≤ i → out i = m i := by
  let q := n / modulus
  have qZ : (n : ℤ).fdiv modulus = q := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _), ← Int.natCast_ediv]
  have ctr : (k : ℤ) + 1 ≠ 0 := by omega
  have i1 : 0 ≤ (index : ℤ) + 1 := by omega
  have i2 : 0 ≤ (index : ℤ) + 2 := by omega
  have asNat2 : ((index : ℤ)+2).toNat = index+2 := by omega
  have itemPos : modulus ≠ 0 := posA.ne'
  have R1 : run code ⟨0, m⟩ 1 = some ⟨1, m⟩ := by
    change step code ⟨0, m⟩ = _
    simp [step, code, IntRAM.read, comparison, r1, ctr]
  let m1 := Function.update m 4 (((index + 1 : ℕ) : ℤ))
  have R2 : run code ⟨0, m⟩ 2 = some ⟨2, m1⟩ := by
    apply next_step R1
    have pcR : (⟨1, m⟩ : State).pc = 1 := rfl
    simp [step, pcR, code, IntRAM.read, address, arithmetic, List.getD,
      m1, r2, Int.natCast_add,
      Function.update_of_ne (show index ≠ 4 by omega), Function.update_of_ne (show index ≠ 5 by omega), Function.update_of_ne (show index ≠ 6 by omega), Function.update_of_ne (show index ≠ 7 by omega), Function.update_of_ne (show index + 1 ≠ 4 by omega), Function.update_of_ne (show index + 1 ≠ 5 by omega), Function.update_of_ne (show index + 1 ≠ 6 by omega), Function.update_of_ne (show index + 1 ≠ 7 by omega), Function.update_of_ne (show index + 2 ≠ 4 by omega), Function.update_of_ne (show index + 2 ≠ 5 by omega), Function.update_of_ne (show index + 2 ≠ 6 by omega), Function.update_of_ne (show index + 2 ≠ 7 by omega)]
  let m2 := Function.update m1 5 (((index + 2 : ℕ) : ℤ))
  have R3 : run code ⟨0, m⟩ 3 = some ⟨3, m2⟩ := by
    apply next_step R2
    have pcR : (⟨2, m1⟩ : State).pc = 2 := rfl
    simp [step, pcR, code, IntRAM.read, address, arithmetic, List.getD,
      m1, m2, r2, Int.natCast_add,
      Function.update_of_ne (show index ≠ 4 by omega), Function.update_of_ne (show index ≠ 5 by omega), Function.update_of_ne (show index ≠ 6 by omega), Function.update_of_ne (show index ≠ 7 by omega), Function.update_of_ne (show index + 1 ≠ 4 by omega), Function.update_of_ne (show index + 1 ≠ 5 by omega), Function.update_of_ne (show index + 1 ≠ 6 by omega), Function.update_of_ne (show index + 1 ≠ 7 by omega), Function.update_of_ne (show index + 2 ≠ 4 by omega), Function.update_of_ne (show index + 2 ≠ 5 by omega), Function.update_of_ne (show index + 2 ≠ 6 by omega), Function.update_of_ne (show index + 2 ≠ 7 by omega)]
  let m3 := Function.update m2 6 ((q : ℤ))
  have R4 : run code ⟨0, m⟩ 4 = some ⟨4, m3⟩ := by
    apply next_step R3
    have pcR : (⟨3, m2⟩ : State).pc = 3 := rfl
    simp [step, pcR, code, IntRAM.read, address, arithmetic, List.getD,
      m1, m2, m3, r0, hA, posA, itemPos, qZ, i1,
      Function.update_of_ne (show index ≠ 4 by omega), Function.update_of_ne (show index ≠ 5 by omega), Function.update_of_ne (show index ≠ 6 by omega), Function.update_of_ne (show index ≠ 7 by omega), Function.update_of_ne (show index + 1 ≠ 4 by omega), Function.update_of_ne (show index + 1 ≠ 5 by omega), Function.update_of_ne (show index + 1 ≠ 6 by omega), Function.update_of_ne (show index + 1 ≠ 7 by omega), Function.update_of_ne (show index + 2 ≠ 4 by omega), Function.update_of_ne (show index + 2 ≠ 5 by omega), Function.update_of_ne (show index + 2 ≠ 6 by omega), Function.update_of_ne (show index + 2 ≠ 7 by omega)]
  let m4 := Function.update m3 6 ((a : ℤ) * q)
  have R5 : run code ⟨0, m⟩ 5 = some ⟨5, m4⟩ := by
    apply next_step R4
    have pcR : (⟨4, m3⟩ : State).pc = 4 := rfl
    simp [step, pcR, code, IntRAM.read, address, arithmetic, List.getD,
      m1, m2, m3, m4, r2, hR,
      Function.update_of_ne (show index ≠ 4 by omega), Function.update_of_ne (show index ≠ 5 by omega), Function.update_of_ne (show index ≠ 6 by omega), Function.update_of_ne (show index ≠ 7 by omega), Function.update_of_ne (show index + 1 ≠ 4 by omega), Function.update_of_ne (show index + 1 ≠ 5 by omega), Function.update_of_ne (show index + 1 ≠ 6 by omega), Function.update_of_ne (show index + 1 ≠ 7 by omega), Function.update_of_ne (show index + 2 ≠ 4 by omega), Function.update_of_ne (show index + 2 ≠ 5 by omega), Function.update_of_ne (show index + 2 ≠ 6 by omega), Function.update_of_ne (show index + 2 ≠ 7 by omega)]
  let m5 := Function.update m4 7 ((a : ℤ) * q * inv)
  have R6 : run code ⟨0, m⟩ 6 = some ⟨6, m5⟩ := by
    apply next_step R5
    have pcR : (⟨5, m4⟩ : State).pc = 5 := rfl
    simp [step, pcR, code, IntRAM.read, address, arithmetic, List.getD,
      m1, m2, m3, m4, m5, hI, i2, asNat2,
      Function.update_of_ne (show index ≠ 4 by omega), Function.update_of_ne (show index ≠ 5 by omega), Function.update_of_ne (show index ≠ 6 by omega), Function.update_of_ne (show index ≠ 7 by omega), Function.update_of_ne (show index + 1 ≠ 4 by omega), Function.update_of_ne (show index + 1 ≠ 5 by omega), Function.update_of_ne (show index + 1 ≠ 6 by omega), Function.update_of_ne (show index + 1 ≠ 7 by omega), Function.update_of_ne (show index + 2 ≠ 4 by omega), Function.update_of_ne (show index + 2 ≠ 5 by omega), Function.update_of_ne (show index + 2 ≠ 6 by omega), Function.update_of_ne (show index + 2 ≠ 7 by omega)]
  let m6 := Function.update m5 3 ((acc + (a : ℤ) * q * inv))
  have R7 : run code ⟨0, m⟩ 7 = some ⟨7, m6⟩ := by
    apply next_step R6
    have pcR : (⟨6, m5⟩ : State).pc = 6 := rfl
    simp [step, pcR, code, IntRAM.read, address, arithmetic, List.getD,
      m1, m2, m3, m4, m5, m6, r3,
      Function.update_of_ne (show index ≠ 4 by omega), Function.update_of_ne (show index ≠ 5 by omega), Function.update_of_ne (show index ≠ 6 by omega), Function.update_of_ne (show index ≠ 7 by omega), Function.update_of_ne (show index + 1 ≠ 4 by omega), Function.update_of_ne (show index + 1 ≠ 5 by omega), Function.update_of_ne (show index + 1 ≠ 6 by omega), Function.update_of_ne (show index + 1 ≠ 7 by omega), Function.update_of_ne (show index + 2 ≠ 4 by omega), Function.update_of_ne (show index + 2 ≠ 5 by omega), Function.update_of_ne (show index + 2 ≠ 6 by omega), Function.update_of_ne (show index + 2 ≠ 7 by omega)]
  let m7 := Function.update m6 2 (((index + 3 : ℕ) : ℤ))
  have R8 : run code ⟨0, m⟩ 8 = some ⟨8, m7⟩ := by
    apply next_step R7
    have pcR : (⟨7, m6⟩ : State).pc = 7 := rfl
    simp [step, pcR, code, IntRAM.read, address, arithmetic, List.getD,
      m1, m2, m3, m4, m5, m6, m7, r2, Int.natCast_add,
      Function.update_of_ne (show index ≠ 4 by omega), Function.update_of_ne (show index ≠ 5 by omega), Function.update_of_ne (show index ≠ 6 by omega), Function.update_of_ne (show index ≠ 7 by omega), Function.update_of_ne (show index + 1 ≠ 4 by omega), Function.update_of_ne (show index + 1 ≠ 5 by omega), Function.update_of_ne (show index + 1 ≠ 6 by omega), Function.update_of_ne (show index + 1 ≠ 7 by omega), Function.update_of_ne (show index + 2 ≠ 4 by omega), Function.update_of_ne (show index + 2 ≠ 5 by omega), Function.update_of_ne (show index + 2 ≠ 6 by omega), Function.update_of_ne (show index + 2 ≠ 7 by omega)]
  let m8 := Function.update m7 1 ((k : ℤ))
  have R9 : run code ⟨0, m⟩ 9 = some ⟨9, m8⟩ := by
    apply next_step R8
    have pcR : (⟨8, m7⟩ : State).pc = 8 := rfl
    simp [step, pcR, code, IntRAM.read, address, arithmetic, List.getD,
      m1, m2, m3, m4, m5, m6, m7, m8, r1, Int.natCast_succ,
      Function.update_of_ne (show index ≠ 4 by omega), Function.update_of_ne (show index ≠ 5 by omega), Function.update_of_ne (show index ≠ 6 by omega), Function.update_of_ne (show index ≠ 7 by omega), Function.update_of_ne (show index + 1 ≠ 4 by omega), Function.update_of_ne (show index + 1 ≠ 5 by omega), Function.update_of_ne (show index + 1 ≠ 6 by omega), Function.update_of_ne (show index + 1 ≠ 7 by omega), Function.update_of_ne (show index + 2 ≠ 4 by omega), Function.update_of_ne (show index + 2 ≠ 5 by omega), Function.update_of_ne (show index + 2 ≠ 6 by omega), Function.update_of_ne (show index + 2 ≠ 7 by omega)]
  have R10 : run code ⟨0, m⟩ 10 = some ⟨0, m8⟩ := by
    apply next_step R9
    rfl
  refine ⟨m8, R10, ?_, ?_, ?_, ?_, ?_⟩
  · simp [m1, m2, m3, m4, m5, m6, m7, m8, r0]
  · simp [m8]
  · simp [m7, m8]
  · simp [m6, m7, m8, q]
  · intro i hi
    simp [m1, m2, m3, m4, m5, m6, m7, m8,
      Function.update_of_ne (show i ≠ 1 by omega),
      Function.update_of_ne (show i ≠ 2 by omega),
      Function.update_of_ne (show i ≠ 3 by omega),
      Function.update_of_ne (show i ≠ 4 by omega),
      Function.update_of_ne (show i ≠ 5 by omega),
      Function.update_of_ne (show i ≠ 6 by omega),
      Function.update_of_ne (show i ≠ 7 by omega)]

private theorem run_empty (m : Memory) (n : ℕ) (acc : ℤ)
    (positive : 0 < n) (r0 : m 0 = n) (r1 : m 1 = 0) (r3 : m 3 = acc) :
    ∃ out, run code ⟨0, m⟩ 4 = some ⟨13, out⟩ ∧ out 3 = acc % (n : ℤ) ∧
      (∀ i, 8 ≤ i → out i = m i) := by
  have posZ : (0 : ℤ) < n := by exact_mod_cast positive
  have qZ : acc.fdiv n = acc / (n : ℤ) :=
    Int.fdiv_eq_ediv_of_nonneg _ posZ.le
  let m1 := Function.update m 6 (acc / (n : ℤ))
  let m2 := Function.update m1 6 ((acc / (n : ℤ)) * n)
  let m3 := Function.update m2 3 (acc % (n : ℤ))
  have R1 : run code ⟨0, m⟩ 1 = some ⟨10, m⟩ := by
    change step code ⟨0, m⟩ = _
    simp [step, code, List.getD, IntRAM.read, comparison, r1]
  have R2 : run code ⟨0, m⟩ 2 = some ⟨11, m1⟩ := by
    apply next_step R1
    simp [step, code, List.getD, IntRAM.read, arithmetic, address, r0, r3, m1, positive.ne', qZ]
  have R3 : run code ⟨0, m⟩ 3 = some ⟨12, m2⟩ := by
    apply next_step R2
    simp [step, code, List.getD, IntRAM.read, arithmetic, address, r0, m1, m2]
  have rem : acc - acc / (n : ℤ) * n = acc % (n : ℤ) := by
    have h := Int.emod_add_ediv_mul acc (n : ℤ)
    omega
  have R4 : run code ⟨0, m⟩ 4 = some ⟨13, m3⟩ := by
    apply next_step R3
    simp [step, code, List.getD, IntRAM.read, arithmetic, address, r3, m1, m2, m3, rem]
  refine ⟨m3, R4, by simp [m3], ?_⟩
  intro i hi
  simp [m1, m2, m3, Function.update_of_ne (show i ≠ 6 by omega),
    Function.update_of_ne (show i ≠ 3 by omega)]

private theorem traverse (n : ℕ) (positive : 0 < n) (terms : List Term) :
    (∀ t ∈ terms, 0 < t.modulus) →
    ∀ (m : Memory) (index : ℕ) (acc : ℤ), 8 ≤ index →
      m 0 = n → m 1 = terms.length → m 2 = index → m 3 = acc → Records m index terms →
      ∃ out, run code ⟨0,m⟩ (10 * terms.length + 4) = some ⟨13,out⟩ ∧
        out 3 = (acc + (terms.map (Term.value n)).sum) % (n : ℤ) ∧
        (∀ i, 8 ≤ i → out i = m i) := by
  induction terms with
  | nil =>
    intro _ m index acc _ r0 r1 _ r3 _
    convert run_empty m n acc positive r0 (by simpa using r1) r3 using 2
    simp
  | cons t ts ih =>
    intro pos m index acc room r0 r1 r2 r3 records
    obtain ⟨hr, hmod, hinv, rest⟩ := records
    obtain ⟨mid, localRun, hm0, hm1, hm2, hm3, frozen⟩ :=
      nonempty_run m ts.length n index t.residue t.modulus t.inverse acc
        room (pos t (by simp)) r0 r1 r2 r3 hr hmod hinv
    change mid 3 = acc + t.value n at hm3
    obtain ⟨out, finalRun, value, same⟩ :=
      ih (fun t ht ↦ pos t (List.mem_cons_of_mem _ ht))
        mid (index+3) (acc+t.value n) (by omega) hm0 hm1 hm2 hm3
        (records_preserved m mid (index+3) ts (by omega) frozen rest)
    refine ⟨out, ?_, ?_, fun i hi ↦ (same i hi).trans (frozen i hi)⟩
    · have time : 10 * (t :: ts).length + 4 = 10 + (10 * ts.length + 4) := by
        simp only [List.length_cons]
        omega
      rw [time, add_run, localRun]
      exact finalRun
    · simpa [add_assoc] using value

/-- The actual scalar reconstruction iterates through the supplied cofactor
inverses, reads the residue and modulus for every term, and halts with the
reduced cofactor sum. Only the eight designated scratch registers can change. -/
theorem executes (n : ℕ) (terms : List Term) (m : Memory) (index : ℕ)
    (positive : 0 < n) (posTerms : ∀ t ∈ terms, 0 < t.modulus)
    (room : 8 ≤ index) (r0 : m 0 = n) (r1 : m 1 = terms.length)
    (r2 : m 2 = index) (r3 : m 3 = 0) (input : Records m index terms) :
    ∃ out, run code ⟨0,m⟩ (10 * terms.length + 4) = some ⟨13,out⟩ ∧
      step code ⟨13,out⟩ = none ∧
      out 3 = ((terms.map (Term.value n)).sum) % (n : ℤ) ∧
      (∀ i, 8 ≤ i → out i = m i) := by
  obtain ⟨out, path, value, preserved⟩ :=
    traverse n positive terms posTerms m index 0 room r0 r1 r2 r3 input
  exact ⟨out, path, rfl, by simpa using value, preserved⟩

/-- The scalar records specializing reconstruction to the original
cofactor-inverse formula. Inputs and inverses have already been decoded. -/
def sourceTerms {k : ℕ} (m a : Fin k → ℕ) : List Term :=
  let n := ∏ i, m i
  List.ofFn (fun i ↦ ⟨a i, m i, (ANT.Ch4.inverseMod (m i) ((n / m i) % m i)).toNat⟩)

/-- On the source's legal inputs with precomputed cofactor inverses,
the actual cofactor loop returns the unique canonical CRT solution. -/
theorem reconstructs {k : ℕ} (m a : Fin k → ℕ) (mem : Memory) (index : ℕ)
    (valid : ∀ i, 1 < m i ∧ a i < m i)
    (coprime : Pairwise (fun i j ↦ Nat.Coprime (m i) (m j)))
    (room : 8 ≤ index) (nReg : mem 0 = (∏ i, m i : ℕ)) (count : mem 1 = k)
    (address : mem 2 = index) (zero : mem 3 = 0)
    (input : Records mem index (sourceTerms m a)) :
    ∃ out, run code ⟨0,mem⟩ (10 * k + 4) = some ⟨13,out⟩ ∧
      step code ⟨13,out⟩ = none ∧ out 3 = sourceReconstruct m a ∧
      0 ≤ out 3 ∧ out 3 < ((∏ i, m i : ℕ) : ℤ) ∧
      (∀ i, Int.ModEq (m i) (out 3) (a i)) ∧
      (∀ i, 8 ≤ i → out i = mem i) := by
  let n := ∏ i, m i
  have positive : 0 < n := Finset.prod_pos (fun i _ ↦ (valid i).1.pos)
  have tpos : ∀ t ∈ sourceTerms m a, 0 < t.modulus := by
    intro t ht
    change t ∈ List.ofFn _ at ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact (valid i).1.pos
  have len : (sourceTerms m a).length = k := by simp [sourceTerms]
  obtain ⟨out, path, stop, value, preserved⟩ :=
    executes n (sourceTerms m a) mem index positive tpos room nReg (by simpa only [len] using count)
      address zero input
  let u (i : Fin k) := ANT.Ch4.inverseMod (m i) ((n / m i) % m i)
  have unonneg (i : Fin k) : 0 ≤ u i := by
    apply Int.emod_nonneg
    exact_mod_cast (valid i).1.pos.ne'
  have formula :
      ((sourceTerms m a).map (Term.value n)).sum = ∑ i, (a i : ℤ) * (n / m i : ℕ) * u i := by
    rw [sourceTerms, List.map_ofFn, List.sum_ofFn]
    apply Finset.sum_congr rfl
    intro i _
    simp [Term.value, Int.toNat_of_nonneg (unonneg i), u, n]
  have nonneg : 0 ≤ (∑ i, (a i : ℤ) * (n / m i : ℕ) * u i) % (n : ℤ) := by
    apply Int.emod_nonneg
    exact_mod_cast positive.ne'
  have hanswer : out 3 = sourceReconstruct m a := by
    rw [value, formula]
    change _ = (((∑ i, (a i : ℤ) * (n / m i : ℕ) * u i) % (n : ℤ)).toNat : ℤ)
    exact (Int.toNat_of_nonneg nonneg).symm
  obtain ⟨hlt, hcongr, _⟩ := sourceReconstruct_spec m a valid coprime
  refine ⟨out, by simpa only [len] using path, stop, hanswer, ?_, ?_, ?_, preserved⟩
  · rw [hanswer]; positivity
  · rw [hanswer]; exact_mod_cast hlt
  · intro i
    rw [hanswer]
    exact Int.natCast_modEq_iff.mpr (hcongr i)

end CRT.ScalarReconstruction

namespace CRT.ScalarMerge

open ANTLocal ANTLocal.IntRAM
open ANT.Ch4

/-- Merge a representative modulo `n` and a representative modulo `m`
using the scalar cofactor inverse from the extended Euclidean algorithm. -/
def answer (n m a b : ℕ) : ℤ :=
  (a:ℤ) + n * (((b:ℤ)-a)*inverseMod m (n%m) % (m:ℤ))

private theorem reduced_coprime (n m : ℕ) (cop : n.Coprime m) :
    (n%m).Coprime m := by
  unfold Nat.Coprime
  rw [← Nat.gcd_rec, Nat.gcd_comm]
  exact cop

/-- The merge lies in the canonical interval and satisfies both congruences. -/
theorem answer_spec (n m a b : ℕ) (ha : a < n) (hb : b < m)
    (hm : 1 < m) (cop : n.Coprime m) :
    0 ≤ answer n m a b ∧ answer n m a b < (n:ℤ)*m ∧
      Int.ModEq (n:ℤ) (answer n m a b) (a:ℤ) ∧
      Int.ModEq (m:ℤ) (answer n m a b) (b:ℤ) := by
  let iv := inverseMod m (n%m)
  let l := ((b:ℤ)-a)*iv % m
  have mz : 0 < (m:ℤ) := by exact_mod_cast hm.pos
  have nz : 0 < (n:ℤ) := by exact_mod_cast Nat.zero_lt_of_lt ha
  have alo : (0:ℤ) ≤ a := Int.natCast_nonneg _
  have al : (a:ℤ) < n := by exact_mod_cast ha
  have lo : 0 ≤ l := Int.emod_nonneg _ mz.ne'
  have hi : l < (m:ℤ) := Int.emod_lt_of_pos _ mz
  have iw := (inverseMod_spec m (n%m) hm.pos (Nat.mod_lt _ hm.pos)
    (reduced_coprime n m cop)).2.2
  have reduce : Int.ModEq (m:ℤ) (↑(n%m:ℕ)) (n:ℤ) :=
    Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
  have ni : Int.ModEq (m:ℤ) ((n:ℤ)*iv) 1 := (reduce.mul_right iv).symm.trans iw
  have diff : Int.ModEq (m:ℤ) ((n:ℤ)*l) ((b:ℤ)-a) := by
    calc
      _ ≡ (n:ℤ)*(((b:ℤ)-a)*iv) [ZMOD (m:ℤ)] := (Int.mod_modEq _ _).mul_left _
      _ ≡ ((b:ℤ)-a) [ZMOD (m:ℤ)] := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using ni.mul_left ((b:ℤ)-a)
  change 0 ≤ (a:ℤ)+n*l ∧ (a:ℤ)+n*l < (n:ℤ)*m ∧ _ ∧ _
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · calc
      (a:ℤ)+n*l < (n:ℤ)+n*l := Int.add_lt_add_right al _
      _ = (n:ℤ)*(l+1) := by ring
      _ ≤ (n:ℤ)*m := mul_le_mul_of_nonneg_left (by omega) nz.le
  · change ((a:ℤ)+n*l) % n = (a:ℤ) % n
    simp [Int.add_emod, Int.mul_emod]
  · change Int.ModEq (m:ℤ) ((a:ℤ)+n*l) (b:ℤ)
    have e := (Int.ModEq.refl (a:ℤ)).add diff
    convert e using 1
    ring

private def Bounded (m : Memory) (B : ℕ) : Prop :=
  ∀ i, (m i).natAbs ≤ B

private def Between (P : Program) (s : State) (t B : ℕ) : Prop :=
  ∀ e ≤ t, ∀ w, run P s e = some w → Bounded w.memory B

private theorem bound_update {m : Memory} {i B : ℕ} {z : ℤ}
    (safe : Bounded m B) (hz : z.natAbs ≤ B) :
    Bounded (Function.update m i z) B := by
  intro j
  by_cases eq : j = i
  · subst j; simpa using hz
  · simpa [Function.update_of_ne eq] using safe j

private theorem add_run (P : Program) (s : State) (t u : ℕ) :
    run P s (t+u) = (run P s t).bind (fun x ↦ run P x u) := by
  induction u with
  | zero => cases run P s t <;> rfl
  | succ u ih => rw [Nat.add_succ, run, ih]; simp [run, Option.bind_assoc]

private theorem run_join {P : Program} {s v w : State} {t u : ℕ}
    (h : run P s t = some v) (k : run P v u = some w) :
    run P s (t+u) = some w := by rw [add_run, h]; exact k

private theorem bound_join {P : Program} {s v : State} {t u B : ℕ}
    (h : run P s t = some v) (first : Between P s t B) (last : Between P v u B) :
    Between P s (t+u) B := by
  intro e he w path
  by_cases front : e ≤ t
  · exact first e front w path
  · have split : e=t+(e-t) := by omega
    rw [split, add_run, h] at path
    exact last _ (by omega) _ path

private theorem one_step {P : Program} {s u v : State} {t : ℕ}
    (h : run P s t = some u) (e : step P u = some v) :
    run P s (t+1) = some v := by simp [run, h, e]


/-- The physical CRT merge. Cells 9–12 retain the two residues and moduli
while the scratch bank evaluates the cofactor inverse and reconstruction. -/
def mergeCode : Program :=
  [.arithmetic .add (.direct 12) (.constant 0) (.direct 0),
   .arithmetic .div (.direct 11) (.direct 12) (.direct 1),
   .arithmetic .mul (.direct 1) (.direct 12) (.direct 1),
   .arithmetic .sub (.direct 11) (.direct 1) (.direct 1),
   .arithmetic .add (.constant 1) (.constant 0) (.direct 2),
   .arithmetic .add (.constant 0) (.constant 0) (.direct 3),
   .arithmetic .add (.constant 0) (.constant 0) (.direct 4),
   .arithmetic .add (.constant 1) (.constant 0) (.direct 5),
   .arithmetic .add (.direct 12) (.constant 0) (.direct 8)] ++
  ScalarExtendedEuclid.code 9 ++
  [.arithmetic .add (.direct 4) (.constant 0) (.direct 5),
   .arithmetic .add (.direct 0) (.constant 0) (.direct 6),
   .arithmetic .add (.direct 8) (.constant 0) (.direct 4)] ++
  InverseReadout.code 27 ++
  [.arithmetic .sub (.direct 10) (.direct 9) (.direct 13),
   .arithmetic .mul (.direct 13) (.direct 8) (.direct 13),
   .arithmetic .div (.direct 13) (.direct 12) (.direct 14),
   .arithmetic .mul (.direct 14) (.direct 12) (.direct 14),
   .arithmetic .sub (.direct 13) (.direct 14) (.direct 13),
   .arithmetic .mul (.direct 13) (.direct 11) (.direct 13),
   .arithmetic .add (.direct 13) (.direct 9) (.direct 13)] ++ [.halt]


set_option linter.unusedSimpArgs false in
private theorem initialize_merge (n m B : ℕ) (u : Memory) (hm : 0 < m)
    (m11 : u 11 = n) (m12 : u 12 = m) (safe : Bounded u B) :
    ∃ out, run mergeCode ⟨0, u⟩ 9 = some ⟨9, out⟩ ∧
      ScalarExtendedEuclid.StateRows out ⟨m, 1, 0⟩ ⟨n%m, 0, 1⟩ ∧
      out 8 = m ∧ (∀ i, 9 ≤ i → out i = u i) ∧ Between mergeCode ⟨0, u⟩ 9 B := by
  let q := n/m
  let product := q*m
  let residue := n%m
  have qZ : (n:ℤ).fdiv m = (q:ℤ) := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.natCast_nonneg _), ← Int.natCast_ediv]
  have eq : residue + product = n := by simpa [residue, product, q, mul_comm] using Nat.mod_add_div n m
  have rem : (n:ℤ) - product = (residue:ℤ) := by
    have h : (residue:ℤ)+(product:ℤ)=(n:ℤ) := by exact_mod_cast eq
    omega
  have bn : n ≤ B := by simpa [m11] using safe 11
  have bm : (m:ℤ).natAbs ≤ B := by simpa [m12] using safe 12
  have bq : (q:ℤ).natAbs ≤ B := by simpa using (Nat.div_le_self n m).trans bn
  have bp : (product:ℤ).natAbs ≤ B := by simp; omega
  have br : (residue:ℤ).natAbs ≤ B := by simp; omega
  have b1 : (1:ℤ).natAbs ≤ B := by simp at bm ⊢; omega
  have b0 : (0:ℤ).natAbs ≤ B := by simp
  let u1 := Function.update u 0 (m : ℤ)
  have R1 : run mergeCode ⟨0, u⟩ 1 = some ⟨1, u1⟩ := by
    change step mergeCode ⟨0, u⟩ = _
    rw [step, show mergeCode.getD 0 .halt = .arithmetic .add (.direct 12) (.constant 0) (.direct 0) by rfl]
    simp [ANTLocal.IntRAM.read, address, arithmetic, u1, m12]
  let u2 := Function.update u1 1 (q : ℤ)
  have R2 : run mergeCode ⟨0, u⟩ 2 = some ⟨2, u2⟩ := by
    apply one_step R1
    rw [step, show mergeCode.getD 1 .halt = .arithmetic .div (.direct 11) (.direct 12) (.direct 1) by rfl]
    simp [ANTLocal.IntRAM.read, address, arithmetic, u1, u2, m11, m12, hm.ne', qZ]
  let u3 := Function.update u2 1 (product : ℤ)
  have R3 : run mergeCode ⟨0, u⟩ 3 = some ⟨3, u3⟩ := by
    apply one_step R2
    rw [step, show mergeCode.getD 2 .halt = .arithmetic .mul (.direct 1) (.direct 12) (.direct 1) by rfl]
    simp [ANTLocal.IntRAM.read, address, arithmetic, u1, u2, u3, m12, product, Int.natCast_mul]
  let u4 := Function.update u3 1 (residue : ℤ)
  have R4 : run mergeCode ⟨0, u⟩ 4 = some ⟨4, u4⟩ := by
    apply one_step R3
    rw [step, show mergeCode.getD 3 .halt = .arithmetic .sub (.direct 11) (.direct 1) (.direct 1) by rfl]
    simp [ANTLocal.IntRAM.read, address, arithmetic, u1, u2, u3, u4, m11, rem]
  let u5 := Function.update u4 2 ((1:ℤ) : ℤ)
  have R5 : run mergeCode ⟨0, u⟩ 5 = some ⟨5, u5⟩ := by
    apply one_step R4
    rw [step, show mergeCode.getD 4 .halt = .arithmetic .add (.constant 1) (.constant 0) (.direct 2) by rfl]
    simp [ANTLocal.IntRAM.read, address, arithmetic, u1, u2, u3, u4, u5]
  let u6 := Function.update u5 3 ((0:ℤ) : ℤ)
  have R6 : run mergeCode ⟨0, u⟩ 6 = some ⟨6, u6⟩ := by
    apply one_step R5
    rw [step, show mergeCode.getD 5 .halt = .arithmetic .add (.constant 0) (.constant 0) (.direct 3) by rfl]
    simp [ANTLocal.IntRAM.read, address, arithmetic, u1, u2, u3, u4, u5, u6]
  let u7 := Function.update u6 4 ((0:ℤ) : ℤ)
  have R7 : run mergeCode ⟨0, u⟩ 7 = some ⟨7, u7⟩ := by
    apply one_step R6
    rw [step, show mergeCode.getD 6 .halt = .arithmetic .add (.constant 0) (.constant 0) (.direct 4) by rfl]
    simp [ANTLocal.IntRAM.read, address, arithmetic, u1, u2, u3, u4, u5, u6, u7]
  let u8 := Function.update u7 5 ((1:ℤ) : ℤ)
  have R8 : run mergeCode ⟨0, u⟩ 8 = some ⟨8, u8⟩ := by
    apply one_step R7
    rw [step, show mergeCode.getD 7 .halt = .arithmetic .add (.constant 1) (.constant 0) (.direct 5) by rfl]
    simp [ANTLocal.IntRAM.read, address, arithmetic, u1, u2, u3, u4, u5, u6, u7, u8]
  let u9 := Function.update u8 8 (m : ℤ)
  have R9 : run mergeCode ⟨0, u⟩ 9 = some ⟨9, u9⟩ := by
    apply one_step R8
    rw [step, show mergeCode.getD 8 .halt = .arithmetic .add (.direct 12) (.constant 0) (.direct 8) by rfl]
    simp [ANTLocal.IntRAM.read, address, arithmetic, u1, u2, u3, u4, u5, u6, u7, u8, u9, m12]
  have B1 : Bounded u1 B := bound_update safe (bm)
  have B2 : Bounded u2 B := bound_update B1 (bq)
  have B3 : Bounded u3 B := bound_update B2 (bp)
  have B4 : Bounded u4 B := bound_update B3 (br)
  have B5 : Bounded u5 B := bound_update B4 (b1)
  have B6 : Bounded u6 B := bound_update B5 (b0)
  have B7 : Bounded u7 B := bound_update B6 (b0)
  have B8 : Bounded u8 B := bound_update B7 (b1)
  have B9 : Bounded u9 B := bound_update B8 (bm)
  refine ⟨u9, R9, ?_, by simp [u9], ?_, ?_⟩
  · constructor <;> simp [u9, u8, u7, u6, u5, u4, u3, u2, u1, residue]
  · intro i hi
    simp [u9, u8, u7, u6, u5, u4, u3, u2, u1,
      Function.update_of_ne (show i ≠ 0 by omega), Function.update_of_ne (show i ≠ 1 by omega),
      Function.update_of_ne (show i ≠ 2 by omega), Function.update_of_ne (show i ≠ 3 by omega),
      Function.update_of_ne (show i ≠ 4 by omega), Function.update_of_ne (show i ≠ 5 by omega),
      Function.update_of_ne (show i ≠ 8 by omega)]
  · intro e he w path
    interval_cases e
    · cases path; exact safe
    · rw [R1] at path; cases path; exact B1
    · rw [R2] at path; cases path; exact B2
    · rw [R3] at path; cases path; exact B3
    · rw [R4] at path; cases path; exact B4
    · rw [R5] at path; cases path; exact B5
    · rw [R6] at path; cases path; exact B6
    · rw [R7] at path; cases path; exact B7
    · rw [R8] at path; cases path; exact B8
    · rw [R9] at path; cases path; exact B9


private theorem setup_readout (B : ℕ) (u : Memory) (safe : Bounded u B) :
    ∃ out, run mergeCode ⟨24, u⟩ 3 = some ⟨27, out⟩ ∧
      out 4 = u 8 ∧ out 5 = u 4 ∧ out 6 = u 0 ∧
      (∀ i, 9 ≤ i → out i = u i) ∧ Between mergeCode ⟨24, u⟩ 3 B := by
  let u1 := Function.update u 5 ((u 4) : ℤ)
  have R1 : run mergeCode ⟨24, u⟩ 1 = some ⟨25, u1⟩ := by
    change step mergeCode ⟨24, u⟩ = _
    rw [step, show mergeCode.getD 24 .halt = .arithmetic .add (.direct 4) (.constant 0) (.direct 5) by rfl]
    simp [ANTLocal.IntRAM.read, address, arithmetic, u1]
  let u2 := Function.update u1 6 ((u 0) : ℤ)
  have R2 : run mergeCode ⟨24, u⟩ 2 = some ⟨26, u2⟩ := by
    apply one_step R1
    rw [step, show mergeCode.getD 25 .halt = .arithmetic .add (.direct 0) (.constant 0) (.direct 6) by rfl]
    simp [ANTLocal.IntRAM.read, address, arithmetic, u1, u2]
  let u3 := Function.update u2 4 ((u 8) : ℤ)
  have R3 : run mergeCode ⟨24, u⟩ 3 = some ⟨27, u3⟩ := by
    apply one_step R2
    rw [step, show mergeCode.getD 26 .halt = .arithmetic .add (.direct 8) (.constant 0) (.direct 4) by rfl]
    simp [ANTLocal.IntRAM.read, address, arithmetic, u1, u2, u3]
  have B1 : Bounded u1 B := bound_update safe (safe 4)
  have B2 : Bounded u2 B := bound_update B1 (safe 0)
  have B3 : Bounded u3 B := bound_update B2 (safe 8)
  refine ⟨u3, R3, by simp [u3], by simp [u1, u2, u3], by simp [u2, u3], ?_, ?_⟩
  · intro i hi
    simp [u1, u2, u3, Function.update_of_ne (show i ≠ 4 by omega),
      Function.update_of_ne (show i ≠ 5 by omega), Function.update_of_ne (show i ≠ 6 by omega)]
  · intro e he w path
    interval_cases e
    · cases path; exact safe
    · rw [R1] at path; cases path; exact B1
    · rw [R2] at path; cases path; exact B2
    · rw [R3] at path; cases path; exact B3

set_option linter.unusedSimpArgs false in
private theorem finalize (n m a b B : ℕ) (u : Memory)
    (ha : a < n) (hb : b < m) (hm : 1 < m) (cop : n.Coprime m)
    (fits : 2*(n+m+1)*(n+m+1) ≤ B)
    (m8 : u 8 = inverseMod m (n%m)) (m9 : u 9 = a) (m10 : u 10 = b)
    (m11 : u 11 = n) (m12 : u 12 = m) (safe : Bounded u B) :
    ∃ out, run mergeCode ⟨33, u⟩ 7 = some ⟨40, out⟩ ∧
      out 13 = answer n m a b ∧ (∀ i, i≠13 → i≠14 → out i=u i) ∧
      Between mergeCode ⟨33, u⟩ 7 B := by
  let iv := inverseMod m (n%m)
  let delta := (b:ℤ)-(a:ℤ)
  let weighted := delta*iv
  let quotient := weighted / (m:ℤ)
  let back := quotient*m
  let rho := weighted % (m:ℤ)
  let combined := rho*(n:ℤ)
  let result := (a:ℤ)+combined
  let M := n+m+1
  have mPos : 0 < (m:ℤ) := by exact_mod_cast hm.pos
  have boundA : a ≤ M := by dsimp [M]; omega
  have boundM : m ≤ M := by dsimp [M]; omega
  have boundN : n ≤ M := by dsimp [M]; omega
  have room : 2*M*M ≤ B := fits
  have boundI : iv.natAbs ≤ M := by
    obtain ⟨il, iu, _⟩ := inverseMod_spec m (n%m) hm.pos (Nat.mod_lt _ hm.pos)
      (reduced_coprime n m cop)
    change 0 ≤ iv at il
    change iv < (m:ℤ) at iu
    omega
  have square : M*M ≤ B := by
    have twice : 2*(M*M) ≤ B := by simpa only [Nat.mul_assoc] using room
    omega
  have d0 : delta.natAbs ≤ M := by
    dsimp [delta, M]
    omega
  have r0 : rho.natAbs ≤ M := by
    have lo : 0 ≤ rho := Int.emod_nonneg _ mPos.ne'
    have hi : rho < m := Int.emod_lt_of_pos _ mPos
    omega
  have wt : weighted.natAbs ≤ M*M := by
    rw [show weighted = delta*iv by rfl, Int.natAbs_mul]
    exact Nat.mul_le_mul d0 boundI
  have bigM : M ≤ M*M := Nat.le_mul_of_pos_right _ (by dsimp [M];omega)
  have decomp : rho+back=weighted := Int.emod_add_ediv_mul _ _
  have rem : weighted-back=rho := by omega
  have bt : back.natAbs ≤ 2*M*M := by
    rw [show back = weighted + (-rho) by omega]
    calc
      _ ≤ weighted.natAbs + (-rho).natAbs := Int.natAbs_add_le _ _
      _ ≤ 2*M*M := by rw [Int.natAbs_neg, Nat.mul_assoc]; omega
  have q0 : quotient.natAbs ≤ back.natAbs := by
    rw [show back=quotient*m by rfl, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_right _ hm.pos
  have qZ : weighted.fdiv m = quotient := Int.fdiv_eq_ediv_of_nonneg _ mPos.le
  have bd : delta.natAbs ≤ B := d0.trans (bigM.trans square)
  have bw : weighted.natAbs ≤ B := wt.trans square
  have bq : quotient.natAbs ≤ B := q0.trans (bt.trans room)
  have bb : back.natAbs ≤ B := bt.trans room
  have br : rho.natAbs ≤ B := r0.trans (bigM.trans square)
  have bc : combined.natAbs ≤ B := by
    rw [show combined=rho*n by rfl, Int.natAbs_mul, Int.natAbs_natCast]
    exact (Nat.mul_le_mul r0 boundN).trans square
  have outEq : result = answer n m a b := by
    simp [result, combined, rho, weighted, delta, iv, answer, mul_comm]
  have be : result.natAbs ≤ B := by
    have old : (answer n m a b).natAbs ≤ n*m := by
      obtain ⟨nonneg, small, _, _⟩ := answer_spec n m a b ha hb hm cop
      have p : ((answer n m a b).natAbs:ℤ) ≤ ((n*m:ℕ):ℤ) := by
        rw [Int.natAbs_of_nonneg nonneg, Int.natCast_mul]
        exact small.le
      exact_mod_cast p
    have nn := Nat.mul_le_mul boundN boundM
    rw [outEq]
    exact old.trans (nn.trans square)
  let u1 := Function.update u 13 (delta : ℤ)
  have R1 : run mergeCode ⟨33, u⟩ 1 = some ⟨34, u1⟩ := by
    change step mergeCode ⟨33, u⟩ = _
    rw [step, show mergeCode.getD 33 .halt = .arithmetic .sub (.direct 10) (.direct 9) (.direct 13) by rfl]
    simp [ANTLocal.IntRAM.read, address, arithmetic, u1, m9, m10, delta]
  let u2 := Function.update u1 13 (weighted : ℤ)
  have R2 : run mergeCode ⟨33, u⟩ 2 = some ⟨35, u2⟩ := by
    apply one_step R1
    rw [step, show mergeCode.getD 34 .halt = .arithmetic .mul (.direct 13) (.direct 8) (.direct 13) by rfl]
    simp [ANTLocal.IntRAM.read, address, arithmetic, u1, u2, m8, weighted, iv]
  let u3 := Function.update u2 14 (quotient : ℤ)
  have R3 : run mergeCode ⟨33, u⟩ 3 = some ⟨36, u3⟩ := by
    apply one_step R2
    rw [step, show mergeCode.getD 35 .halt = .arithmetic .div (.direct 13) (.direct 12) (.direct 14) by rfl]
    simp [ANTLocal.IntRAM.read, address, arithmetic, u1, u2, u3, m12, hm.pos.ne', qZ]
  let u4 := Function.update u3 14 (back : ℤ)
  have R4 : run mergeCode ⟨33, u⟩ 4 = some ⟨37, u4⟩ := by
    apply one_step R3
    rw [step, show mergeCode.getD 36 .halt = .arithmetic .mul (.direct 14) (.direct 12) (.direct 14) by rfl]
    simp [ANTLocal.IntRAM.read, address, arithmetic, u1, u2, u3, u4, m12, back]
  let u5 := Function.update u4 13 (rho : ℤ)
  have R5 : run mergeCode ⟨33, u⟩ 5 = some ⟨38, u5⟩ := by
    apply one_step R4
    rw [step, show mergeCode.getD 37 .halt = .arithmetic .sub (.direct 13) (.direct 14) (.direct 13) by rfl]
    simp [ANTLocal.IntRAM.read, address, arithmetic, u1, u2, u3, u4, u5, rem]
  let u6 := Function.update u5 13 (combined : ℤ)
  have R6 : run mergeCode ⟨33, u⟩ 6 = some ⟨39, u6⟩ := by
    apply one_step R5
    rw [step, show mergeCode.getD 38 .halt = .arithmetic .mul (.direct 13) (.direct 11) (.direct 13) by rfl]
    simp [ANTLocal.IntRAM.read, address, arithmetic, u1, u2, u3, u4, u5, u6, m11, combined]
  let u7 := Function.update u6 13 (result : ℤ)
  have R7 : run mergeCode ⟨33, u⟩ 7 = some ⟨40, u7⟩ := by
    apply one_step R6
    rw [step, show mergeCode.getD 39 .halt = .arithmetic .add (.direct 13) (.direct 9) (.direct 13) by rfl]
    simp [ANTLocal.IntRAM.read, address, arithmetic, u1, u2, u3, u4, u5, u6, u7, m9, result, add_comm]
  have B1 : Bounded u1 B := bound_update safe (bd)
  have B2 : Bounded u2 B := bound_update B1 (bw)
  have B3 : Bounded u3 B := bound_update B2 (bq)
  have B4 : Bounded u4 B := bound_update B3 (bb)
  have B5 : Bounded u5 B := bound_update B4 (br)
  have B6 : Bounded u6 B := bound_update B5 (bc)
  have B7 : Bounded u7 B := bound_update B6 (be)
  refine ⟨u7, R7, by simpa [u7] using outEq, ?_, ?_⟩
  · intro i h13 h14
    simp [u1, u2, u3, u4, u5, u6, u7, Function.update_of_ne h13, Function.update_of_ne h14]
  · intro e he w path
    interval_cases e
    · cases path; exact safe
    · rw [R1] at path; cases path; exact B1
    · rw [R2] at path; cases path; exact B2
    · rw [R3] at path; cases path; exact B3
    · rw [R4] at path; cases path; exact B4
    · rw [R5] at path; cases path; exact B5
    · rw [R6] at path; cases path; exact B6
    · rw [R7] at path; cases path; exact B7

/-- Actual scalar CRT step. It computes the cofactor residue and its inverse
with the verified Euclidean and inverse programs, reconstructs the combined
representative, and halts. All four original data cells are preserved. -/
theorem merge_executes (n m a b B : ℕ) (u : Memory)
    (ha : a<n) (hb : b<m) (hm : 1<m) (cop : n.Coprime m)
    (fits : 2*(n+m+1)*(n+m+1)≤B)
    (m9 : u 9 = a) (m10 : u 10 = b) (m11 : u 11 = n) (m12 : u 12 = m)
    (safe : ∀ i, (u i).natAbs≤B) :
    ∃ ticks ≤ 30*(n%m).size+41, ∃ out,
      run mergeCode ⟨0, u⟩ ticks = some ⟨40, out⟩ ∧ step mergeCode ⟨40, out⟩=none ∧
      out 13 = answer n m a b ∧ 0 ≤ out 13 ∧ out 13 < (n:ℤ)*m ∧
      Int.ModEq (n:ℤ) (out 13) (a:ℤ) ∧ Int.ModEq (m:ℤ) (out 13) (b:ℤ) ∧
      (∀ i, 9 ≤ i → i ≤ 12 → out i=u i) ∧
      ∀ elapsed ≤ ticks, ∀ w, run mergeCode ⟨0, u⟩ elapsed=some w →
        ∀ j, (w.memory j).natAbs≤B := by
  let x := n%m
  let te := 15*Euclid.divisions m x+1
  have hx : x<m := Nat.mod_lt _ hm.pos
  have copX : x.Coprime m := reduced_coprime n m cop
  have capacity : (max 1 m)*(max 1 m) ≤ B := by
    rw [max_eq_right hm.le]
    have h : m*m ≤ (n+m+1)*(n+m+1) := Nat.mul_le_mul (by omega) (by omega)
    have twice : 2*((n+m+1)*(n+m+1)) ≤ B := by simpa only [Nat.mul_assoc] using fits
    omega
  have enough : 1 ≤ B := (Nat.succ_le_of_lt (show 0 < 2*(n+m+1)*(n+m+1) by positivity)).trans fits
  have at9 : ∀ i < (ScalarExtendedEuclid.code 9).length,
      mergeCode.getD (9+i) .halt = (ScalarExtendedEuclid.code 9).getD i .halt := by
    intro i hi
    change i < 15 at hi
    interval_cases i <;> rfl
  have at27 : ∀ i < (InverseReadout.code 27).length,
      mergeCode.getD (27+i) .halt = (InverseReadout.code 27).getD i .halt := by
    intro i hi
    change i < 6 at hi
    interval_cases i <;> rfl
  obtain ⟨start, Rs, rows, m8, keepS, Bs⟩ := initialize_merge n m B u hm.pos m11 m12 safe
  obtain ⟨euclid, _, Re, finalRows, _, _, _, keepE, Be⟩ :=
    ScalarExtendedEuclid.executes mergeCode 9 m x B start at9 hx.le capacity rows (Bs _ le_rfl _ Rs)
  change run mergeCode ⟨9, start⟩ te = some ⟨24, euclid⟩ at Re
  obtain ⟨prep, Rp, p4, p5, p6, keepP, Bp⟩ := setup_readout B euclid (Be _ le_rfl _ Re)
  obtain ⟨time, tr, inv, Ri, matchInv, keepI, Bi⟩ :=
    InverseReadout.inverse_readout_run mergeCode 27 m x B prep hm.pos hx at27
      (p4.trans ((keepE _ le_rfl).trans m8)) (p5.trans finalRows.prevT) (p6.trans finalRows.prevR)
      (Bp _ le_rfl _ Rp) enough
  have inv8 : inv 8 = inverseMod m x := by
    rw [if_pos copX] at matchInv
    exact matchInv.2
  have same (i : ℕ) (hi : 9 ≤ i) : inv i = u i :=
    (keepI i (by omega) (by omega)).trans ((keepP i hi).trans
      ((keepE i (by omega)).trans (keepS i hi)))
  obtain ⟨out, Ro, out13, keepO, Bo⟩ := finalize n m a b B inv ha hb hm cop fits inv8
    ((same 9 le_rfl).trans m9) ((same 10 (by decide)).trans m10)
    ((same 11 (by decide)).trans m11) ((same 12 (by decide)).trans m12) (Bi _ le_rfl _ Ri)
  have Rse := run_join Rs Re
  have Bse := bound_join Rs Bs Be
  have Rsep := run_join Rse Rp
  have Bsep := bound_join Rse Bse Bp
  have Rsepi := run_join Rsep Ri
  have Bsepi := bound_join Rsep Bsep Bi
  have hte := ScalarExtendedEuclid.instruction_count_le m x hx.le
  obtain ⟨nonneg, small, modn, modm⟩ := answer_spec n m a b ha hb hm cop
  refine ⟨(((9+te)+3)+time)+7, by change _≤30*x.size+41;omega, out,
    run_join Rsepi Ro, rfl, out13, ?_, ?_, ?_, ?_, ?_, bound_join Rsepi Bsepi Bo⟩
  · simpa [out13] using nonneg
  · simpa [out13] using small
  · simpa [out13] using modn
  · simpa [out13] using modm
  · intro i hi hj
    exact (keepO i (by omega) (by omega)).trans (same i hi)

end CRT.ScalarMerge

end

@[expose] public section
namespace CRT.BinaryMerge
open ANTLocal.IntRAM

/-- A modulus followed by its canonical representative. -/
abbrev Row := ℕ × ℕ

def rowsProduct (rows : List Row) : ℕ := (rows.map Prod.fst).prod

def ValidRow (r : Row) : Prop := 1 < r.1 ∧ r.2 < r.1

def CoprimeRows (rows : List Row) : Prop :=
  rows.Pairwise (fun x y => Nat.Coprime x.1 y.1)

def merge (s r : Row) : Row := (s.1*r.1, (CRT.ScalarMerge.answer s.1 r.1 s.2 r.2).toNat)

/-- The natural-valued correction used by the binary implementation. -/
def correction (n m a b : ℕ) : ℕ :=
  (((b+m-a%m)%m) * (ANT.Ch4.inverseMod m (n%m)).toNat)%m

theorem correction_lt (n m a b : ℕ) (hm : 0 < m) : correction n m a b < m :=
  Nat.mod_lt _ hm

/-- The binary calculation only subtracts the reduced representative from
a residue increased by the positive modulus. -/
theorem merge_correction (s r : Row) (h : ValidRow r) :
    merge s r = (s.1*r.1, s.2 + s.1*correction s.1 r.1 s.2 r.2) := by
  rcases s with ⟨n,a⟩
  rcases r with ⟨m,b⟩
  have hm : 0 < m := h.1.pos
  have hmz : (0:ℤ) < m := by exact_mod_cast hm
  let iv : ℤ := ANT.Ch4.inverseMod m (n%m)
  have iv0 : 0 ≤ iv := Int.emod_nonneg _ hmz.ne'
  have hsub : a%m ≤ b+m := by have := Nat.mod_lt a hm; omega
  have reduce : ((a%m:ℕ):ℤ) ≡ (a:ℤ) [ZMOD (m:ℤ)] :=
    Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
  have plus : ((b:ℤ)+(m:ℤ)) ≡ (b:ℤ) [ZMOD (m:ℤ)] := by
    simp [Int.ModEq, Int.add_emod]
  have sub : (((b+m-a%m:ℕ):ℤ)) ≡ ((b:ℤ)-a) [ZMOD (m:ℤ)] := by
    rw [Int.natCast_sub hsub, Int.natCast_add]
    exact plus.sub reduce
  have diff : (((b+m-a%m)%m:ℕ):ℤ) ≡ ((b:ℤ)-a) [ZMOD (m:ℤ)] :=
    (Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)).trans sub
  have same : ((correction n m a b:ℕ):ℤ) = ((b:ℤ)-a)*iv%(m:ℤ) := by
    simp only [correction,Int.natCast_mod,Int.natCast_mul,Int.toNat_of_nonneg iv0,iv]
    exact diff.mul_right iv
  have original : CRT.ScalarMerge.answer n m a b = ((a+n*correction n m a b:ℕ):ℤ) := by
    change (a:ℤ)+n*(((b:ℤ)-a)*iv%(m:ℤ)) = ((a+n*correction n m a b:ℕ):ℤ)
    rw [← same, Int.natCast_add, Int.natCast_mul]
  change (n*m,(CRT.ScalarMerge.answer n m a b).toNat) = _
  rw [original, Int.toNat_natCast]

theorem merge_spec (s r : Row) (hs : s.2 < s.1) (hr : ValidRow r)
    (hc : s.1.Coprime r.1) :
    (merge s r).2 < (merge s r).1 ∧
    (merge s r).2 ≡ s.2 [MOD s.1] ∧
    (merge s r).2 ≡ r.2 [MOD r.1] := by
  obtain ⟨nn,lt,modS,modR⟩ :=
    CRT.ScalarMerge.answer_spec s.1 r.1 s.2 r.2 hs hr.2 hr.1 hc
  have nat : (((merge s r).2:ℕ):ℤ) = CRT.ScalarMerge.answer s.1 r.1 s.2 r.2 :=
    Int.toNat_of_nonneg nn
  refine ⟨?_,Int.natCast_modEq_iff.mp (nat ▸ modS),Int.natCast_modEq_iff.mp (nat ▸ modR)⟩
  have h : (((merge s r).2:ℕ):ℤ) < (((merge s r).1:ℕ):ℤ) := by
    rw [nat]
    simpa [merge] using lt
  exact_mod_cast h

theorem rowsProduct_cons (r : Row) (rs : List Row) :
    rowsProduct (r::rs)=r.1*rowsProduct rs := rfl

theorem rowsProduct_pos (rows : List Row) (h : ∀ r ∈ rows, ValidRow r) :
    0 < rowsProduct rows := by
  induction rows with
  | nil => decide
  | cons r rs ih =>
    rw [rowsProduct_cons]
    exact Nat.mul_pos (h _ (by simp)).1.pos (ih (fun d hd => h d (by simp [hd])))

theorem fold_spec (rows : List Row) (s : Row)
    (hs : s.2 < s.1) (h : ∀ r ∈ rows, ValidRow r)
    (pairwise : CoprimeRows rows) (cop : ∀ r ∈ rows, s.1.Coprime r.1) :
    let t := rows.foldl merge s
    t.1 = s.1*rowsProduct rows ∧
    t.2 < t.1 ∧
    t.2 ≡ s.2 [MOD s.1] ∧
    ∀ r ∈ rows, t.2 ≡ r.2 [MOD r.1] := by
  induction rows generalizing s with
  | nil => simp [rowsProduct]
           exact ⟨hs,Nat.ModEq.refl _⟩
  | cons r rs ih =>
    obtain ⟨hrc, pairwise'⟩ := List.pairwise_cons.mp pairwise
    have hrc' : ∀ d ∈ rs, r.1.Coprime d.1 := hrc
    have h' : ∀ d ∈ rs, ValidRow d := fun d hd => h d (by simp [hd])
    have hcop : ∀ d ∈ rs, (merge s r).1.Coprime d.1 :=
      fun d hd => Nat.coprime_mul_iff_left.mpr ⟨cop d (by simp [hd]),hrc' d hd⟩
    obtain ⟨less, modS, modR⟩ := merge_spec s r hs (h r (by simp)) (cop r (by simp))
    obtain ⟨modulus, range, modT, modRows⟩ := ih (merge s r) less h' pairwise' hcop
    change
      (rs.foldl merge (merge s r)).1 = s.1 * rowsProduct (r::rs) ∧
      (rs.foldl merge (merge s r)).2 < (rs.foldl merge (merge s r)).1 ∧
      (rs.foldl merge (merge s r)).2 ≡ s.2 [MOD s.1] ∧
      ∀ d ∈ r::rs, (rs.foldl merge (merge s r)).2 ≡ d.2 [MOD d.1]
    have preserve : s.1 ∣ (merge s r).1 := dvd_mul_right _ _
    have head : r.1 ∣ (merge s r).1 := dvd_mul_left _ _
    refine ⟨?_, range, (modT.of_dvd preserve).trans modS, ?_⟩
    · rw [modulus,rowsProduct_cons]
      exact Nat.mul_assoc _ _ _
    · intro d hd
      rcases List.mem_cons.mp hd with e|here
      · subst d
        exact (modT.of_dvd head).trans modR
      · exact modRows d here

def inputRows {k : ℕ} (m a : Fin k → ℕ) : List Row := List.ofFn fun i => (m i,a i)

theorem inputRows_valid {k : ℕ} (m a : Fin k → ℕ)
    (h : ∀ i, 1 < m i ∧ a i < m i) :
    ∀ r ∈ inputRows m a, ValidRow r := by
  intro r hr
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
  exact h i

theorem inputRows_pairwise {k : ℕ} (m a : Fin k → ℕ)
    (h : Pairwise (fun i j => Nat.Coprime (m i) (m j))) :
    CoprimeRows (inputRows m a) := by
  apply List.pairwise_ofFn.mpr
  intro i j hi
  exact h (ne_of_lt hi)

theorem inputRows_product {k : ℕ} (m a : Fin k → ℕ) :
    rowsProduct (inputRows m a)=∏ i,m i := by
  induction k with
  | zero => simp [rowsProduct,inputRows]
  | succ k ih =>
    simp only [inputRows,List.ofFn_succ] at ih ⊢
    rw [rowsProduct_cons,Fin.prod_univ_succ]
    exact congrArg (fun n : ℕ => m 0*n) (ih (fun i => m i.succ) (fun i => a i.succ))

theorem inputRows_reconstruction {k : ℕ} (m a : Fin k → ℕ)
    (h : ∀ i, 1 < m i ∧ a i < m i)
    (c : Pairwise (fun i j => Nat.Coprime (m i) (m j))) :
    (inputRows m a).foldl merge (1,0) = (∏ i,m i, CRT.sourceReconstruct m a) := by
  obtain ⟨prod,range,_,mods⟩ := fold_spec (inputRows m a) (1,0) (by decide)
    (inputRows_valid m a h) (inputRows_pairwise m a c) (by simp)
  rw [Nat.one_mul,inputRows_product] at prod
  apply Prod.ext prod
  exact (CRT.sourceReconstruct_spec m a h c).2.2 _ (prod ▸ range) (fun i =>
    mods (m i,a i) (List.mem_ofFn.mpr ⟨i,rfl⟩))

end CRT.BinaryMerge
end

@[expose] public section
namespace CRT.BinaryMerge
open ANTLocal.IntRAM

theorem inputRows_length {k : ℕ} (m a : Fin k → ℕ) :
    (inputRows m a).length=k := by simp [inputRows]

def rowsInput (rows : List Row) : List ℤ := rows.flatMap fun r => [(r.1:ℤ),(r.2:ℤ)]

def rowsPayload (rows : List Row) : List ℤ :=
  rows.flatMap fun r => serializeInteger (r.1:ℤ) ++ serializeInteger (r.2:ℤ)

theorem inputRows_input {k : ℕ} (m a : Fin k → ℕ) :
    rowsInput (inputRows m a)=(List.ofFn fun i => [(m i:ℤ),(a i:ℤ)]).flatten := by
  induction k with
  | zero => simp [inputRows, rowsInput]
  | succ k ih =>
    simp only [inputRows, rowsInput, List.ofFn_succ, List.flatMap_cons, List.flatten_cons] at ih ⊢
    rw [ih]

theorem rowsInput_length (rows : List Row) : (rowsInput rows).length=2*rows.length := by
  induction rows with
  | nil => simp [rowsInput]
  | cons r rows ih =>
    simp only [rowsInput,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at ih ⊢
    omega

theorem serialize_rowsInput (rows : List Row) :
    serialize (rowsInput rows)=((2*rows.length:ℕ):ℤ)::rowsPayload rows := by
  unfold serialize
  rw [rowsInput_length]
  congr 1
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    simp only [rowsInput,rowsPayload,List.flatMap_cons,List.flatMap_append,List.cons_append,
      List.nil_append] at ih ⊢
    rw [ih,List.append_assoc]

/-- In a genuine pairwise-coprime merge, the positive inverse routine sees
a nonzero reduced first operand, even when the old product is shorter than
the current modulus. -/
theorem merge_reduced_coprime (n m : ℕ) (hc : n.Coprime m) :
    (n%m).Coprime m := by
  unfold Nat.Coprime
  rw [←Nat.gcd_rec, Nat.gcd_comm]
  exact hc

theorem merge_reduced_positive (n m : ℕ) (large : 1 < m) (hc : n.Coprime m) :
    0 < n%m := by
  have cop := merge_reduced_coprime n m hc
  by_contra! hn
  have z : n%m=0 := by omega
  rw [z] at cop
  simp [Nat.Coprime] at cop
  omega

/-- Fixed width arrays can represent every temporary in the modular
correction: subtraction itself is nonnegative, the difference is below
twice the current modulus, and the reduced product is below its square. -/
theorem correction_operands_fit (n m a b : ℕ) (hlarge : 1 < m) (hb : b < m) :
    a%m ≤ b+m ∧ b+m-a%m < 2^(m.size+1) ∧
    (ANT.Ch4.inverseMod m (n%m)).toNat < m ∧
    ((b+m-a%m)%m) * (ANT.Ch4.inverseMod m (n%m)).toNat < 2^(2*m.size) := by
  have hm := hlarge.pos
  have mPos : (0:ℤ)<m := by exact_mod_cast hm
  let inv := ANT.Ch4.inverseMod m (n%m)
  have inv0 : 0 ≤ inv := Int.emod_nonneg _ mPos.ne'
  have invm : inv.toNat < m := by
    have lt : inv < (m:ℤ) := Int.emod_lt_of_pos _ mPos
    exact (Int.toNat_lt inv0).mpr lt
  have hw := Nat.lt_size_self m
  refine ⟨by have := Nat.mod_lt a hm; omega, ?_, invm, ?_⟩
  · rw [pow_succ]
    omega
  · rw [Nat.two_mul, pow_add]
    have mul := Nat.mul_le_mul (Nat.mod_lt (b+m-a%m) hm).le invm.le
    apply mul.trans_lt
    gcongr

theorem small_modulus_width (r : Row) (h : ValidRow r) :
    2 ≤ r.1.size := Nat.lt_size.mpr (by have := h.1; change 2≤r.1; omega)

theorem pair_product_le_total (rows : List Row) (s r : Row)
    (valid : ∀ d ∈ rows, ValidRow d) :
    s.1*r.1 ≤ s.1*rowsProduct (r::rows) := by
  rw [rowsProduct_cons, ←Nat.mul_assoc]
  have h := rowsProduct_pos rows valid
  exact Nat.le_mul_of_pos_right _ h

theorem merge_component_widths (s r : Row) (hs : s.2 < s.1) (hr : ValidRow r)
    (cop : s.1.Coprime r.1) (n : ℕ) (h : s.1*r.1 ≤ n) :
    s.1.size ≤ n.size ∧ s.2.size ≤ n.size ∧
    r.1.size ≤ n.size ∧ r.2.size ≤ n.size ∧
    (merge s r).1.size ≤ n.size ∧ (merge s r).2.size ≤ n.size := by
  have left := (Nat.le_mul_of_pos_right s.1 hr.1.pos).trans h
  have right := (Nat.le_mul_of_pos_left r.1 (Nat.zero_lt_of_lt hs)).trans h
  have out₁ : (merge s r).1 ≤ n := h
  have out₂ := ((merge_spec s r hs hr cop).1.le).trans out₁
  exact ⟨Nat.size_le_size left, Nat.size_le_size (hs.le.trans left), Nat.size_le_size right,
    Nat.size_le_size (hr.2.le.trans right), Nat.size_le_size out₁, Nat.size_le_size out₂⟩

def rowWidths (rows : List Row) : ℕ := (rows.map fun r => r.1.size).sum

theorem inputRows_widths_eq {k : ℕ} (m a : Fin k → ℕ) :
    rowWidths (inputRows m a) = ∑ i,(m i).size := by
  simp only [rowWidths,inputRows,List.map_ofFn,List.sum_ofFn]
  rfl

theorem inputRows_widths_le {k : ℕ} (m a : Fin k → ℕ)
    (h : ∀ i, 1<m i) : rowWidths (inputRows m a) ≤ 2*(∏ i,m i).size := by
  rw [inputRows_widths_eq]; exact CRT.source_modulus_widths m h

/-- In the left-to-right merge, each multiplication/division can be
charged as a full allocated width times just the new modulus width.
The narrower inverse costs no more than this same charge. -/
theorem elementary_charge_le (n p m : ℕ) (hp : p.size ≤ n.size) (hm : m.size ≤ n.size)
    (mPos : 0 < m) : p.size*m.size + m.size^2 + p.size ≤ 3*n.size*m.size := by
  have w := Nat.size_pos.mpr mPos
  have a := Nat.mul_le_mul_right m.size hp
  have b := Nat.mul_le_mul_right m.size hm
  have d : p.size ≤ n.size*m.size :=
    hp.trans (Nat.le_mul_of_pos_right _ w)
  rw [pow_two]
  nlinarith

def foldClock (phase : Row → Row → ℕ) (s : Row) : List Row → ℕ
  | [] => 0
  | r::rs => phase s r + foldClock phase (merge s r) rs

/-- Sum an actual implementation's per-merge charge. The invariant ties
the preceding product and all unprocessed moduli to the original product. -/
theorem foldClock_le (phase : Row → Row → ℕ) (K n : ℕ) (rows : List Row) (s : Row)
    (sRange : s.2 < s.1) (valid : ∀ r ∈ rows, ValidRow r)
    (pairwise : CoprimeRows rows) (cop : ∀ r ∈ rows, s.1.Coprime r.1)
    (cap : s.1*rowsProduct rows ≤ n)
    (step : ∀ (a b : Row), a.2 < a.1 → ValidRow b → a.1.Coprime b.1 → a.1*b.1 ≤ n →
      phase a b ≤ K*n.size*b.1.size) :
    foldClock phase s rows ≤ K*n.size*rowWidths rows := by
  induction rows generalizing s with
  | nil => simp [foldClock,rowWidths]
  | cons r rs ih =>
    obtain ⟨headCop, tailPairwise⟩ := List.pairwise_cons.mp pairwise
    have vr := valid r (by simp)
    have vrs : ∀ d ∈ rs, ValidRow d := fun d hd => valid d (by simp [hd])
    have cr := cop r (by simp)
    have bound := (pair_product_le_total rs s r vrs).trans cap
    have phaseBound := step s r sRange vr cr bound
    have recurCop : ∀ d ∈ rs, (merge s r).1.Coprime d.1 :=
      fun d hd => (cop d (by simp [hd])).mul_left (headCop d hd)
    have recurCap : (merge s r).1*rowsProduct rs ≤ n := by
      change (s.1*r.1)*rowsProduct rs ≤ n
      simpa only [Nat.mul_assoc, rowsProduct_cons] using cap
    have recur := ih (merge s r) (merge_spec s r sRange vr cr).1 vrs tailPairwise recurCop recurCap
    change phase s r + foldClock phase (merge s r) rs ≤ K*n.size*(r.1.size+rowWidths rs)
    rw [Nat.mul_add]
    exact Nat.add_le_add phaseBound recur

theorem sourceFold_clock (phase : Row → Row → ℕ) (K T : ℕ) {k : ℕ} (m a : Fin k → ℕ)
    (valid : ∀ i, 1<m i ∧ a i<m i)
    (pairwise : Pairwise (fun i j => Nat.Coprime (m i) (m j))) :
    let n := ∏ i,m i
    (∀ (a b : Row), a.2 < a.1 → ValidRow b → a.1.Coprime b.1 → a.1*b.1 ≤ n →
      phase a b ≤ K*n.size*b.1.size) →
    T*n.size + foldClock phase (1,0) (inputRows m a) ≤ (T+2*K)*bitLength n^2 := by
  intro n step
  have cap : (1,0).1 * rowsProduct (inputRows m a) ≤ n := by
    simpa [inputRows_product,n]
  have h := foldClock_le phase K n (inputRows m a) (1,0) (by decide)
    (inputRows_valid m a valid) (inputRows_pairwise m a pairwise) (by simp) cap step
  have h' := Nat.mul_le_mul_left (K*n.size) (inputRows_widths_le m a (fun i => (valid i).1))
  have bound := h.trans h'
  have hsize : n.size ≤ bitLength n := by simp [bitLength]
  have one : 1 ≤ bitLength n := by simp [bitLength]
  have base : n.size ≤ bitLength n ^ 2 := by
    rw [pow_two]
    exact hsize.trans (Nat.le_mul_of_pos_right _ (by omega))
  have square : n.size*n.size≤bitLength n^2 := by
    rw [pow_two]; exact Nat.mul_le_mul hsize hsize
  rw [Nat.add_mul]
  have scale : foldClock phase (1,0) (inputRows m a) ≤ (2*K)*bitLength n^2 := by
    have mul := Nat.mul_le_mul_left (2*K) square
    calc
      _ ≤ K*n.size*(2*n.size) := bound
      _ = 2*K*(n.size*n.size) := by ring
      _ ≤ _ := mul
  exact Nat.add_le_add (Nat.mul_le_mul_left _ base) scale

end CRT.BinaryMerge
end

@[expose] public section

namespace CRT.BitRAM
open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (deterministicCode)
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (registerWrite_path boundedPath_final)
open ANT.Ch4.ExtendedEuclid (idleBounded)

abbrev cpFrom := 121
abbrev cpTo := 122
abbrev cpLeft := 123

/-- Forward transfer, also usable with zero as the source. The cursor
registers are separate from both arrays. -/
def transfer (clear : Bool) : Block :=
  loopUntil .eq (reg cpLeft) (imm 0)
    (blocks [storeAt cpTo (if clear then imm 0 else ind cpFrom),
      bump cpFrom, bump cpTo, bump cpLeft (-1)])

structure TransferPlacement (P : Program) (pc : ℕ) (clear : Bool) : Prop where
  test : P.getD pc .halt = .branch .eq (reg cpLeft) (imm 0) (pc+6)
  write : P.getD (pc+1) .halt = .arithmetic .add (if clear then imm 0 else ind cpFrom) (imm 0) (.indirect cpTo)
  source : P.getD (pc+2) .halt = .arithmetic .add (reg cpFrom) (imm 1) (.direct cpFrom)
  target : P.getD (pc+3) .halt = .arithmetic .add (reg cpTo) (imm 1) (.direct cpTo)
  count : P.getD (pc+4) .halt = .arithmetic .add (reg cpLeft) (imm (-1)) (.direct cpLeft)
  back : P.getD (pc+5) .halt = .branch .eq (imm 0) (imm 0) pc

theorem transfer_placement {P : Program} {pc : ℕ} {clear : Bool} (loc : Occurs P pc (transfer clear)) :
    TransferPlacement P pc clear := by
  have head : P.getD (pc+0) .halt = .branch .eq (reg cpLeft) (imm 0) (pc+6) := by
    cases clear
    · exact loc ⟨0,by decide⟩
    · exact loc ⟨0,by decide⟩
  exact ⟨by simpa only [Nat.add_zero] using head, loc ⟨1,by cases clear <;> decide⟩,
    loc ⟨2,by cases clear <;> decide⟩,loc ⟨3,by cases clear <;> decide⟩,
    loc ⟨4,by cases clear <;> decide⟩,loc ⟨5,by cases clear <;> decide⟩⟩

private theorem safe_update {m : Memory} {i cap : ℕ} {x : ℤ}
    (M : StoreBound cap m) (X : x.natAbs ≤ cap) : StoreBound cap (Function.update m i x) := by
  intro j
  by_cases h : j=i
  · simpa [h] using X
  · simpa only [Function.update_of_ne h] using M j

private theorem transfer_cycle (P : Program) (pc src dst n cap : ℕ) (mem : Memory)
    (clear : Bool) (loc : TransferPlacement P pc clear) (positive : 0 < n)
    (srcIn : 259 ≤ src) (dstIn : 259 ≤ dst)
    (roomSrc : src+n ≤ cap) (roomDst : dst+n ≤ cap)
    (s : mem cpFrom = (src:ℤ)) (d : mem cpTo = (dst:ℤ)) (k : mem cpLeft = (n:ℤ))
    (safe : StoreBound cap mem) :
    let val := if clear then 0 else mem src
    let one := Function.update mem dst val
    let two := Function.update one cpFrom ((src+1:ℕ):ℤ)
    let three := Function.update two cpTo ((dst+1:ℕ):ℤ)
    let out := Function.update three cpLeft ((n-1:ℕ):ℤ)
    BoundedPath P ⟨pc,mem⟩ ⟨pc,out⟩ 6 cap := by
  let val := if clear then 0 else mem src
  let one := Function.update mem dst val
  let two := Function.update one cpFrom ((src+1:ℕ):ℤ)
  let three := Function.update two cpTo ((dst+1:ℕ):ℤ)
  let out := Function.update three cpLeft ((n-1:ℕ):ℤ)
  have sk (j : ℕ) (small : j<259) : one j = mem j := Function.update_of_ne (by omega) ..
  have start : step P ⟨pc,mem⟩ = some ⟨pc+1,mem⟩ := by
    unfold step
    rw [loc.test]
    simp [ANTLocal.IntRAM.read,k,comparison,positive.ne']
  have valBound : val.natAbs ≤ cap := by cases clear <;> simp [val,safe src]
  have dest : address mem (.indirect cpTo) = some dst := by
    simp [address,d]
  have operand : ANTLocal.IntRAM.read mem (if clear then imm 0 else ind cpFrom) = some val := by
    cases clear <;> simp [ANTLocal.IntRAM.read,s,val]
  have first : BoundedPath P ⟨pc+1,mem⟩ ⟨pc+2,one⟩ 1 cap :=
    registerWrite_path loc.write operand rfl (by simp [arithmetic]) dest safe valBound
  have toSrc : BoundedPath P ⟨pc+2,one⟩ ⟨pc+3,two⟩ 1 cap := by
    apply registerWrite_path loc.source (m:=one) (x:=(src:ℤ)) (y:=1)
    · simp [ANTLocal.IntRAM.read,sk cpFrom (by decide),s]
    · rfl
    · simp [arithmetic]
    · rfl
    · exact safe_update safe valBound
    · simpa only [Int.natAbs_natCast] using (show src+1 ≤ cap by omega)
  have toDst : BoundedPath P ⟨pc+3,two⟩ ⟨pc+4,three⟩ 1 cap := by
    apply registerWrite_path loc.target (m:=two) (x:=(dst:ℤ)) (y:=1)
    · simp [ANTLocal.IntRAM.read,two,sk cpTo (by decide),d]
    · rfl
    · simp [arithmetic]
    · rfl
    · exact boundedPath_final toSrc
    · simpa only [Int.natAbs_natCast] using (show dst+1 ≤ cap by omega)
  have dec : BoundedPath P ⟨pc+4,three⟩ ⟨pc+5,out⟩ 1 cap := by
    apply registerWrite_path loc.count (m:=three) (x:=(n:ℤ)) (y:=-1)
    · simp [ANTLocal.IntRAM.read,three,two,sk cpLeft (by decide),k]
    · rfl
    · simp [arithmetic,Int.natCast_sub (show 1 ≤ n by omega),sub_eq_add_neg]
    · rfl
    · exact boundedPath_final toDst
    · simpa only [Int.natAbs_natCast] using (show n-1 ≤ cap by omega)
  have jump : step P ⟨pc+5,out⟩ = some ⟨pc,out⟩ := by
    unfold step
    rw [loc.back]
    rfl
  exact boundedPath_trans (unchangedStep start safe) (boundedPath_trans first
    (boundedPath_trans toSrc (boundedPath_trans toDst
      (boundedPath_trans dec (unchangedStep jump (boundedPath_final dec))))))

set_option maxHeartbeats 1200000 in
theorem transfer_run (P : Program) (pc src dst n cap : ℕ) (mem : Memory) (clear : Bool)
    (loc : Occurs P pc (transfer clear)) (srcIn : 259 ≤ src) (dstIn : 259 ≤ dst)
    (roomSrc : src+n ≤ cap) (roomDst : dst+n ≤ cap) (order : dst ≤ src ∨ src+n ≤ dst)
    (s : mem cpFrom = (src:ℤ)) (d : mem cpTo = (dst:ℤ)) (k : mem cpLeft = (n:ℤ))
    (safe : StoreBound cap mem) :
    ∃ out, BoundedPath P ⟨pc,mem⟩ ⟨pc+6,out⟩ (1+6*n) cap ∧
      out cpFrom=((src+n:ℕ):ℤ) ∧ out cpTo=((dst+n:ℕ):ℤ) ∧ out cpLeft=0 ∧
      (∀ i < n, out (dst+i)=if clear then 0 else mem (src+i)) ∧
      ∀ i, i ≠ cpFrom → i ≠ cpTo → i ≠ cpLeft → (i < dst ∨ dst+n ≤ i) → out i = mem i := by
  have places := transfer_placement loc
  induction n generalizing src dst mem with
  | zero =>
    have stop : step P ⟨pc,mem⟩=some ⟨pc+6,mem⟩ := by
      unfold step
      rw [places.test]
      simp [ANTLocal.IntRAM.read,k,comparison]
    exact ⟨mem,unchangedStep stop safe,by simpa using s,by simpa using d,by simpa using k,
      by omega,fun _ _ _ _ _ => rfl⟩
  | succ n ih =>
    let val := if clear then 0 else mem src
    let one := Function.update mem dst val
    let two := Function.update one cpFrom ((src+1:ℕ):ℤ)
    let three := Function.update two cpTo ((dst+1:ℕ):ℤ)
    let next := Function.update three cpLeft (n:ℤ)
    have path : BoundedPath P ⟨pc,mem⟩ ⟨pc,next⟩ 6 cap :=
      transfer_cycle P pc src dst (n+1) cap mem clear places (by omega) srcIn dstIn roomSrc roomDst s d k safe
    have nextFrom : next cpFrom=((src+1:ℕ):ℤ) := by simp [next,three,two]
    have nextTo : next cpTo=((dst+1:ℕ):ℤ) := by simp [next,three]
    have nextCount : next cpLeft=(n:ℤ) := by simp [next]
    have same (i : ℕ) (x : i ≠ cpFrom) (y : i ≠ cpTo) (z : i ≠ cpLeft) (h : i ≠ dst) :
        next i=mem i := by
      simp only [next,three,two,one,Function.update_of_ne x,Function.update_of_ne y,
        Function.update_of_ne z,Function.update_of_ne h]
    have first : next dst = val := by
      simp only [next,three,two,one,Function.update_of_ne (show dst ≠ cpFrom by change dst ≠ 121; omega),
        Function.update_of_ne (show dst ≠ cpTo by change dst ≠ 122; omega),Function.update_of_ne (show dst ≠ cpLeft by change dst ≠ 123; omega),
        Function.update_self]
    have separated : dst+1 ≤ src+1 ∨ src+1+n ≤ dst+1 := by omega
    obtain ⟨out,r,p₀,p₁,p₂,a,f⟩ := ih (src+1) (dst+1) next (by omega) (by omega)
      (by omega) (by omega) separated nextFrom nextTo nextCount (boundedPath_final path)
    have combined := boundedPath_trans path r
    refine ⟨out, boundedPath_mono combined (by omega), ?_, ?_, p₂, ?_, ?_⟩
    · simpa only [show src+1+n=src+(n+1) by omega] using p₀
    · simpa only [show dst+1+n=dst+(n+1) by omega] using p₁
    · intro i hi
      cases i with
      | zero => simpa [val] using (f dst (by change dst ≠ 121; omega) (by change dst ≠ 122; omega) (by change dst ≠ 123; omega) (.inl (by omega))).trans first
      | succ i =>
        have addrS : src+1+i=src+(i+1) := by omega
        have addrD : dst+1+i=dst+(i+1) := by omega
        rw [←addrD,a i (by omega),addrS,same _ (by change src+(i+1) ≠ 121; omega) (by change src+(i+1) ≠ 122; omega) (by change src+(i+1) ≠ 123; omega) (by omega)]
    · intro i x y z outside
      exact (f i x y z (by omega)).trans (same i x y z (by omega))

end CRT.BitRAM
end

@[expose] public section
namespace CRT.BitRAM
open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (deterministicCode)
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final)
open ANT.Ch4.ExtendedEuclid (occurs_loop)
open CRT.BinaryMerge

abbrev nextRowPointer := 200
abbrev endRowPointer := 201

def crtLoop (body : Block) : Block :=
  loopUntil .ge (reg nextRowPointer) (reg endRowPointer) body

def driverRoundCost (capWidth rate : ℕ) (_ : Row) (r : Row) : ℕ :=
  2+rate*capWidth*r.1.size

/-- The counted driver runs precisely the verified merge block. The
induction relates its physical state to the left-to-right source merge. -/
theorem crtLoop_run (P : Program) (pc B cap rate n : ℕ) (body : Block)
    (Live : Memory → Row → List Row → Prop)
    (loc : Occurs P pc (crtLoop body))
    (size : (deterministicCode (body.emit (pc+1))).length=body.length)
    (cursor : ∀ m s rows, Live m s rows → (m nextRowPointer < m endRowPointer ↔ rows ≠ []))
    (mergeRun : ∀ m s r rows,
      Live m s (r::rows) → StoreBound B m → s.2 < s.1 → ValidRow r → s.1.Coprime r.1 →
      s.1*r.1  ≤  n →
      ∃ out, BoundedPath P ⟨pc+1,m⟩ ⟨pc+1+body.length,out⟩ (rate*cap*r.1.size) B ∧
        Live out (merge s r) rows)
    (m : Memory) (s : Row) (rows : List Row)
    (ready : Live m s rows) (safe : StoreBound B m)
    (sRange : s.2 < s.1) (valid : ∀ r ∈ rows, ValidRow r)
    (pairwise : CoprimeRows rows) (cop : ∀ r ∈ rows, s.1.Coprime r.1)
    (whole : s.1*rowsProduct rows  ≤  n) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+body.length+2,out⟩
      (1+foldClock (driverRoundCost cap rate) s rows) B ∧
      Live out (rows.foldl merge s) [] := by
  obtain ⟨atStart,_,atBack⟩ := occurs_loop loc size
  induction rows generalizing s m with
  | nil =>
    have zero : m endRowPointer  ≤  m nextRowPointer := le_of_not_gt (fun h => (cursor m s [] ready).mp h rfl)
    have stop : step P ⟨pc,m⟩=some ⟨pc+body.length+2,m⟩ := by
      unfold step
      rw [atStart]
      simp [ANTLocal.IntRAM.read,comparison,zero]
    exact ⟨m,unchangedStep stop safe,ready⟩
  | cons r rs ih =>
    have live : ¬m endRowPointer  ≤  m nextRowPointer := not_le_of_gt ((cursor m s (r::rs) ready).mpr (by simp))
    have entered : step P ⟨pc,m⟩=some ⟨pc+1,m⟩ := by
      unfold step
      rw [atStart]
      simp [ANTLocal.IntRAM.read,comparison,live]
    obtain ⟨matchHead, tailPairwise⟩ := List.pairwise_cons.mp pairwise
    have vr := valid r (by simp)
    have vt : ∀ x ∈ rs, ValidRow x := fun x hx => valid x (by simp [hx])
    have cr := cop r (by simp)
    have width := (pair_product_le_total rs s r vt).trans whole
    obtain ⟨next,runMerge,present⟩ := mergeRun m s r rs ready safe sRange vr cr width
    have loopBack : step P ⟨pc+1+body.length,next⟩=some ⟨pc,next⟩ := by
      unfold step
      rw [show pc+1+body.length=pc+(body.length+1) by omega,atBack]
      rfl
    have after := boundedPath_final runMerge
    have cop' : ∀ x ∈ rs, (merge s r).1.Coprime x.1 :=
      fun x hx => (cop x (by simp [hx])).mul_left (matchHead x hx)
    have whole' : (merge s r).1*rowsProduct rs  ≤  n := by
      change (s.1*r.1)*rowsProduct rs  ≤  n
      simpa only [Nat.mul_assoc,rowsProduct_cons] using whole
    have range' := (merge_spec s r sRange vr cr).1
    obtain ⟨out,rest,finished⟩ := ih next (merge s r) present after range' vt tailPairwise cop' whole'
    have full := boundedPath_trans (unchangedStep entered safe) (boundedPath_trans runMerge
      (boundedPath_trans (unchangedStep loopBack after) rest))
    refine ⟨out,boundedPath_mono full ?_,finished⟩
    change 1+(rate*cap*r.1.size+(1+(1+foldClock (driverRoundCost cap rate) (merge s r) rs)))  ≤
      1+(2+rate*cap*r.1.size+foldClock (driverRoundCost cap rate) (merge s r) rs)
    omega

end CRT.BitRAM
end

@[expose] public section
namespace CRT.BitRAM
open ANTLocal.IntRAM
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.TwoSquaresMachine.Multiplication
open ANT.Ch4.TwoSquaresMachine.SetupWords (combine_run_with_last)
open ANT.Ch4.AdaptiveDivision (highPrefix_value wordValue_digits)
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (inverseWord_range)

def bit (n i : ℕ) : ℤ := (((n/2^i)%2:ℕ):ℤ)

theorem bit_binary (n i : ℕ) : bit n i=0 ∨ bit n i=1 := by
  unfold bit
  have h := Nat.mod_lt (n/2^i) (by decide : 0 < 2)
  have e : (n/2^i)%2=0 ∨ (n/2^i)%2=1 := by omega
  rcases e with e|e <;> simp [e]

structure NaturalWord (m : Memory) (a w n : ℕ) : Prop where
  fits : n < 2^w
  digits : ∀ i < w, m (a+i)=bit n i

theorem NaturalWord.binary {m : Memory} {a w n : ℕ} (h : NaturalWord m a w n) :
    ∀ i < w, m (a+i)=0 ∨ m (a+i)=1 := by
  intro i hi
  rw [h.digits i hi]
  exact bit_binary _ _

theorem NaturalWord.value {m : Memory} {a w n : ℕ} (h : NaturalWord m a w n) :
    wordValue m a w = (n:ℤ) := by
  have size := highPrefix_value m n a 0 w (by simpa [bit] using h.digits)
  simpa [Nat.mod_eq_of_lt h.fits] using size

theorem NaturalWord.of_value {m : Memory} {a w n : ℕ} (bits : ∀ i < w, m (a+i)=0 ∨ m (a+i)=1)
    (value : wordValue m a w = (n:ℤ)) : NaturalWord m a w n := by
  refine ⟨?_,wordValue_digits m a w n bits value⟩
  have b := (inverseWord_range bits).2
  rw [value] at b
  exact_mod_cast b

theorem NaturalWord.fit_narrow {m : Memory} {a w u n : ℕ} (h : NaturalWord m a w n)
    (short : u  ≤  w) (fit : n < 2^u) : NaturalWord m a u n := ⟨fit,fun i hi => h.digits i (hi.trans_le short)⟩

theorem NaturalWord.transport {m q : Memory} {a b w n : ℕ} (h : NaturalWord m a w n)
    (same : ∀ i < w, q (b+i)=m (a+i)) : NaturalWord q b w n :=
  ⟨h.fits,fun i hi => (same i hi).trans (h.digits i hi)⟩

theorem high_bit_zero {x w i : ℕ} (h : x < 2^w) (hi : w ≤ i) : bit x i = 0 := by
  have bound : x < 2^i := h.trans_le (Nat.pow_le_pow_right (by decide) hi)
  simp [bit,Nat.div_eq_of_lt bound]

theorem NaturalWord.pad {m : Memory} {a w u n : ℕ} (h : NaturalWord m a w n)
    (large : w ≤ u) (zeros : ∀ i, w ≤ i → i < u → m (a+i)=0) : NaturalWord m a u n := by
  refine ⟨h.fits.trans_le (Nat.pow_le_pow_right (by decide) large),?_⟩
  intro i hi
  by_cases small : i < w
  · exact h.digits i small
  · rw [zeros i (by omega) hi,high_bit_zero h.fits (by omega)]

theorem NaturalWord.zero {m : Memory} {a w : ℕ} (h : ∀ i < w, m (a+i)=0) :
    NaturalWord m a w 0 := by
  refine ⟨by positivity,?_⟩
  intro i hi
  simpa [bit] using h i hi

theorem combine_naturals_run (sub : Bool) (P : Program) (pc ar br dr a b d w x y B : ℕ) (m : Memory)
    (loc : Occurs P pc (combine sub ar br dr))
    (ha : 32 ≤ ar) (hb : 32 ≤ br) (hd : 32 ≤ dr) (lA : ar < d) (lB : br < d) (lD : dr < d)
    (a0 : 32 ≤ a) (b0 : 32 ≤ b) (A : m ar=(a:ℤ)) (D : m br=(b:ℤ)) (O : m dr=(d:ℤ)) (W : m span=(w:ℤ))
    (ca : compatibleWords a d w) (cb : compatibleWords b d w)
    (wx : NaturalWord m a w x) (wy : NaturalWord m b w y)
    (small : if sub then y ≤ x else x+y < 2^w)
    (safe : StoreBound B m) (ra : a+w  ≤  B) (rb : b+w  ≤  B) (rd : d+w  ≤  B) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+17,out⟩ (3+15*w) B ∧
      NaturalWord out d w (if sub then x-y else x+y) ∧
      ∀ i, ¬combineWorkRegister i → (i < d ∨ d+w ≤ i) → out i=m i := by
  obtain ⟨time,out,_,bound,path,carryBit,bits,frame,_,_,prefixBound,correct⟩ :=
    combine_run_with_last sub P pc ar br dr a b d w m loc ha hb hd lA lB lD a0 b0 A D O W ca cb
      wx.binary wy.binary
  rw [wx.value,wy.value] at correct
  have complete : BoundedPath P ⟨pc,m⟩ ⟨pc+17,out⟩ (3+15*w) B :=
    ⟨time,bound,path,prefixBound B safe ra rb rd⟩
  refine ⟨out,complete,NaturalWord.of_value bits ?_,frame⟩
  have range := inverseWord_range bits
  cases sub
  · change x+y < 2^w at small
    change wordValue out d w + 2^w*out carry = (x:ℤ)+y at correct
    have smallZ : (x:ℤ)+y < 2^w := by exact_mod_cast small
    have carryZero : out carry=0 := by
      rcases carryBit with z|o
      · exact z
      · rw [o,mul_one] at correct
        omega
    simpa [carryZero] using correct
  · change y ≤ x at small
    change wordValue out d w - 2^w*out carry = (x:ℤ)-y at correct
    have yx : (y:ℤ)  ≤  x := by exact_mod_cast small
    have carryZero : out carry=0 := by
      rcases carryBit with z|o
      · exact z
      · rw [o,mul_one] at correct
        omega
    simpa [carryZero,Int.natCast_sub small] using correct

end CRT.BitRAM
end

@[expose] public section
namespace CRT.BinaryMerge
open ANTLocal.IntRAM

/-- Bit-width of the total product from the wire widths, with one extra cell
also covering the empty product. -/
theorem rowsProduct_le_pow (rows : List Row) :
    rowsProduct rows ≤ 2^(rowWidths rows) := by
  induction rows with
  | nil => decide
  | cons r rs ih =>
    rw [rowsProduct_cons]
    change r.1 * rowsProduct rs ≤ 2^(r.1.size+rowWidths rs)
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.lt_size_self _).le ih

theorem rowsProduct_size_le (rows : List Row) :
    (rowsProduct rows).size ≤ rowWidths rows+1 := by
  apply Nat.size_le.mpr
  have total := rowsProduct_le_pow rows
  have power : 0 < 2^rowWidths rows := Nat.pow_pos (by decide)
  rw [pow_succ]
  omega

theorem rowsPayload_covers (rows : List Row) : rowWidths rows ≤ (rowsPayload rows).length := by
  induction rows with
  | nil => decide
  | cons r rs ih =>
    have field : r.1.size ≤ (serializeInteger (r.1:ℤ)).length := by
      simp only [serializeInteger,Int.natAbs_natCast,List.length_cons,List.length_map,
        ANT.Ch4.AdaptiveDivision.binaryDigits_width]
      have maxLen : r.1.size ≤ max 1 r.1.size := Nat.le_max_right _ _
      omega
    change r.1.size + rowWidths rs ≤
      ((serializeInteger (r.1:ℤ) ++ serializeInteger (r.2:ℤ)) ++ rowsPayload rs).length
    simp only [List.length_append]
    omega

theorem wire_length_ge_product_width {k : ℕ} (m a : Fin k → ℕ) :
    (∏ i,m i).size ≤ (serialize (rowsInput (inputRows m a))).length := by
  rw [serialize_rowsInput,List.length_cons,←inputRows_product m a]
  exact (rowsProduct_size_le _).trans (by have h := rowsPayload_covers (inputRows m a); omega)

/-- Uniform quadratic preparation and drain budget, from any fixed affine
function of the serialized input length. -/
theorem sourceLinear_budget {k : ℕ} (m a : Fin k → ℕ)
    (valid : ∀ i, 1 < m i ∧ a i < m i) (u v : ℕ) :
    let n := ∏ i,m i
    u + v*(serialize (rowsInput (inputRows m a))).length ≤ (u+9*v)*n.size := by
  intro n
  have sizePos : 1 ≤ n.size :=
    Nat.size_pos.mpr (Finset.prod_pos (fun i _ => (valid i).1.pos))
  have wire := CRT.source_serialized_width m a valid
  rw [←inputRows_input] at wire
  change (serialize (rowsInput (inputRows m a))).length ≤ 1+8*n.size at wire
  have wire' : (serialize (rowsInput (inputRows m a))).length ≤ 9*n.size := by omega
  calc
    _ ≤ u*n.size + v*(9*n.size) := by
      apply Nat.add_le_add
      · exact Nat.le_mul_of_pos_right _ (by omega)
      · exact Nat.mul_le_mul_left _ wire'
    _ = _ := by ring

/-- Per-step clocks for fixed control overhead, linear word setup, and a
rectangular bit scan. This handles multiplication and remainder (whose
inner and outer widths are exchanged) with the same arithmetic estimate. -/
theorem rectangular_budget (A C D E t w p q r N l : ℕ)
    (Nh : 0 < N) (lh : 0 < l)
    (span : w≤p*N) (scans : t≤q*N) (rectangle : t*w≤r*(N*l)) :
    A+C*w+t*(D+E*w) ≤ (A+C*p+D*q+E*r)*(N*l) := by
  let M := N*l
  have MPos : 0 < M := Nat.mul_pos Nh lh
  have NM : N≤M := Nat.le_mul_of_pos_right N lh
  have w' := span.trans (Nat.mul_le_mul_left p NM)
  have t' := scans.trans (Nat.mul_le_mul_left q NM)
  have a : A≤A*M := Nat.le_mul_of_pos_right A MPos
  have c : C*w≤C*(p*M) := Nat.mul_le_mul_left C w'
  have d : D*t≤D*(q*M) := Nat.mul_le_mul_left D t'
  have e : E*(t*w)≤E*(r*M) := Nat.mul_le_mul_left E rectangle
  calc
    _ = A+C*w+(D*t+E*(t*w)) := by ring
    _ ≤ A*M+C*(p*M)+(D*(q*M)+E*(r*M)) :=
      Nat.add_le_add (Nat.add_le_add a c) (Nat.add_le_add d e)
    _ = _ := by dsimp [M]; ring

end CRT.BinaryMerge
end

@[expose] public section
namespace CRT.BitRAM

open ANTLocal.IntRAM ANT.Ch4.AdaptiveDivision.StoreSafety
open CRT.BinaryMerge

def widthFor (S : ℕ) : ℕ := 2*S+6
def scanEnvelope (S : ℕ) : ℕ := 64*widthFor S
def heapEnd (S : ℕ) : ℕ := 265+5*scanEnvelope S
def bank (S i : ℕ) : ℕ := 259+(64+i)*widthFor S
def outerBound (S : ℕ) : ℕ := 1048576*(S+1)^2

def inputOffset (S : ℕ) : ℕ := 256+16384*(S+1)

theorem widthFor_pos (S : ℕ) : 0 < widthFor S := by simp [widthFor]

theorem bank_guard (S i : ℕ) (hi : i ≤ 20) :
    259 ≤ bank S i ∧ bank S i ≤ 259+2*scanEnvelope S := by
  refine ⟨Nat.le_add_right _ _,Nat.add_le_add_left ?_ _⟩
  rw [scanEnvelope,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem bank_in_heap (S i : ℕ) (hi : i ≤ 20) :
    bank S i+widthFor S ≤ heapEnd S := by
  have h := (bank_guard S i hi).2
  dsimp only [scanEnvelope] at h
  simp only [heapEnd,scanEnvelope]
  omega

theorem banks_apart (S i j : ℕ) (lt : i < j) :
    bank S i+widthFor S ≤ bank S j := by
  change 259+(64+i)*widthFor S+widthFor S ≤ 259+(64+j)*widthFor S
  have h := Nat.mul_le_mul_right (widthFor S) (show 64+i+1 ≤ 64+j by omega)
  rw [Nat.add_mul,Nat.one_mul] at h
  omega

theorem heap_strict (S : ℕ) : 264+5*scanEnvelope S < heapEnd S := by simp [heapEnd,Nat.add_comm]

theorem heap_before_raw (S : ℕ) :
    heapEnd S+4 ≤ inputOffset S := by
  simp only [heapEnd,scanEnvelope,widthFor,inputOffset]
  omega

theorem inputs_in_bound (S : ℕ) : inputOffset S+S+260 ≤ outerBound S := by
  have h : S+1 ≤ (S+1)^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  simp only [inputOffset,outerBound]
  omega

theorem local_inverse_separated (S h : ℕ) (hm : h ≤ S) :
    264+16*(h+2)+260 < bank S 0 := by
  simp only [bank,widthFor,Nat.add_zero]
  omega

theorem active_widths (S h : ℕ) (hm : h ≤ S) :
    h+1 ≤ widthFor S ∧ h+2 ≤ widthFor S ∧ 2*h+2 ≤ widthFor S ∧
      widthFor S ≤ scanEnvelope S := by
  simp only [scanEnvelope,widthFor]
  omega

theorem one_raw_product_width {m p q : ℕ} (w : m.size ≤ p)
    (a : q < 2^(m.size+1)) (b : ℕ) (hb : b < 2^m.size) :
    q*b < 2^(2*p+2) := by
  have scan : m.size+1+m.size ≤ 2*p+2 := by omega
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) scan)
  rw [pow_add]
  exact Nat.mul_lt_mul'' a hb

theorem widthFor_linear {k : ℕ} (m a : Fin k → ℕ)
    (ok : ∀ i, 1 < m i ∧ a i < m i) :
    widthFor (serialize (BinaryMerge.rowsInput (BinaryMerge.inputRows m a))).length ≤ 24*(∏ i,m i).size := by
  have sz := source_serialized_width m a ok
  rw [BinaryMerge.inputRows_input]
  have np : 0 < ∏ i,m i := Finset.prod_pos (fun i _ => (ok i).1.pos)
  have one : 1 ≤ (∏ i,m i).size := Nat.size_pos.mpr np
  unfold widthFor
  omega

end CRT.BitRAM
end

@[expose] public section
namespace CRT.BinaryMerge
open ANTLocal.IntRAM
open ANT.Ch4
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication
open InverseMachine AdaptiveDivision.StoreSafety

/-- Execute the existing asymmetric multiplier in its fixed control registers,
then add a separate word. The accumulator bank is never rotated. -/
def multiplyAddBlock : Block :=
  seq coefficientLoop (combine false coeffNext coeffPrevious coeffNext)

structure MulAddGeometry (q base acc addend t w B : ℕ) : Prop extends
    CoeffReplayGeometry q base acc t w B where
  addendBase : 259 ≤ addend
  addendRoom : addend+w ≤ B
  addendSeparate : addend+w ≤ acc ∨ acc+w ≤ addend

private theorem mulAdd_locations (P : Program) (pc : ℕ)
    (loc : Occurs P pc multiplyAddBlock) :
    Occurs P pc coefficientLoop ∧
    Occurs P (pc+33) (combine false coeffNext coeffPrevious coeffNext) := by
  obtain ⟨here,later⟩ := ExtendedEuclid.occurs_seq
    (a:=coefficientLoop) (b:=combine false coeffNext coeffPrevious coeffNext) loc rfl
  exact ⟨here,later⟩

private theorem zeroPad (m : Memory) (a w : ℕ) (z : ∀ i<w, m (a+i)=0) :
    wordValue m a w = 0 := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [wordValue,z w (by omega),mul_zero,add_zero,ih (fun i hi => z i (by omega))]

theorem multiplyAdd_run (P : Program) (pc qb base acc addend t w q v d B : ℕ) (m : Memory)
    (loc : Occurs P pc multiplyAddBlock)
    (geom : MulAddGeometry qb base acc addend t w B)
    (source : m coeffQuotient=(qb:ℤ))
    (baseWord : InverseWord m coeffCurrent base w (v:ℤ))
    (accAddr : m coeffNext=(acc:ℤ))
    (addendWord : InverseWord m coeffPrevious addend w (d:ℤ))
    (cursor : m coeffCursor=(t:ℤ)) (width : m span=(w:ℤ))
    (digits : ∀ i < t, m (qb+i)=(((q/2^i)%2:ℕ):ℤ))
    (accZero : ∀ i < w, m (acc+i)=0)
    (qFit : q < 2^t) (sumFit : d+q*v < 2^w) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+50,out⟩
        (4+15*w+t*(12+23*w)) B ∧
      InverseWord out coeffNext acc w ((d+q*v:ℕ):ℤ) ∧ CoeffFrame m out acc w := by
  obtain ⟨replayAt,addAt⟩ := mulAdd_locations P pc loc
  have startVal : wordValue m acc w=(((q/2^t)*v:ℕ):ℤ) := by
    rw [Nat.div_eq_of_lt qFit,Nat.zero_mul,Int.natCast_zero]
    exact zeroPad m acc w accZero
  have ready : CoeffReplayReady m qb base acc t w q v t :=
    ⟨source,baseWord.addr,accAddr,cursor,width,digits,baseWord.bits,baseWord.value_eq,
      fun i hi => .inl (accZero i hi),startVal⟩
  have productFit : q*v < 2^w := by omega
  obtain ⟨mid,ran,result,frame⟩ :=
    coefficientLoop_run P pc qb base acc t w q v t B m replayAt geom.toCoeffReplayGeometry
      ready le_rfl productFit safe
  have temp : InverseWord mid coeffNext acc w ((q*v:ℕ):ℤ) :=
    ⟨result.next,result.accBits,by simpa only [pow_zero,Nat.div_one] using result.accValue⟩
  have accBig := geom.accBig
  have addendBig := geom.addendBase
  have separation (i : ℕ) (hi : i < w) : addend+i < acc ∨ acc+w ≤ addend+i := by
    rcases geom.addendSeparate with a|a <;> omega
  have addendNow : InverseWord mid coeffPrevious addend w (d:ℤ) := by
    apply inverseWord_framed addendWord (frame _ (by decide) (by decide) (.inl (by change 69 < acc; omega)))
    intro i hi
    exact frame _ (by omega) (by change addend+i ≠ 75; omega) (separation i hi)
  have compatibleAddend : compatibleWords addend acc w := by
    rcases geom.addendSeparate with eq|eq
    · exact .inr (.inl eq)
    · exact .inr (.inr eq)
  have lhs : ((q*v:ℕ):ℤ)+(d:ℤ) = ((d+q*v:ℕ):ℤ) := by
    rw [Int.natCast_add, add_comm]
  have hFit : 0 ≤ ((q*v:ℕ):ℤ)+(d:ℤ) ∧ ((q*v:ℕ):ℤ)+(d:ℤ) < (2:ℤ)^w := by
    rw [lhs]
    exact ⟨Int.natCast_nonneg _,by exact_mod_cast sumFit⟩
  obtain ⟨out,resultAdd,word,lastFrame⟩ :=
    inverseWord_combine false P (pc+33) coeffNext coeffPrevious coeffNext acc addend acc w B
      mid ((q*v:ℕ):ℤ) (d:ℤ) addAt (by decide) (by decide) (by decide)
      (by change 93 < acc; omega) (by change 69 < acc; omega)
      (by change 93 < acc; omega) (by omega) (by omega)
      temp addendNow result.next result.width (.inl rfl) compatibleAddend (bound_at_end ran)
      ⟨geom.accRoom,geom.addendRoom,geom.accRoom⟩ hFit
  have all := boundedPath_trans ran resultAdd
  have clock : (1+t*(12+23*w))+(3+15*w)=4+15*w+t*(12+23*w) := by ring
  refine ⟨out,?_,?_,?_⟩
  · rw [←clock]
    simpa only [Nat.add_assoc,Nat.reduceAdd] using all
  · simpa only [Bool.false_eq_true,if_false,lhs] using word
  · intro i large off outside
    have notWork : ¬combineWorkRegister i := by
      change ¬(i=13 ∨ i=19 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18)
      omega
    exact (lastFrame i notWork outside).trans (frame i large off outside)

/-- Multiplication alone, initialized with a cleared accumulator, for cases
where no second source word is available. -/
theorem multiplyReplay_run (P : Program) (pc qb base acc t w q v B : ℕ) (m : Memory)
    (loc : Occurs P pc coefficientLoop) (geom : CoeffReplayGeometry qb base acc t w B)
    (source : m coeffQuotient=(qb:ℤ)) (baseWord : InverseWord m coeffCurrent base w (v:ℤ))
    (accAddr : m coeffNext=(acc:ℤ)) (cursor : m coeffCursor=(t:ℤ)) (width : m span=(w:ℤ))
    (digits : ∀ i < t, m (qb+i)=(((q/2^i)%2:ℕ):ℤ)) (accZero : ∀ i < w, m (acc+i)=0)
    (qFit : q < 2^t) (fit : q*v < 2^w) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+33,out⟩ (1+t*(12+23*w)) B ∧
      InverseWord out coeffNext acc w ((q*v:ℕ):ℤ) ∧ CoeffFrame m out acc w := by
  have start : wordValue m acc w=(((q/2^t)*v:ℕ):ℤ) := by
    rw [Nat.div_eq_of_lt qFit,Nat.zero_mul,Int.natCast_zero]
    exact zeroPad m acc w accZero
  have ready : CoeffReplayReady m qb base acc t w q v t :=
    ⟨source,baseWord.addr,accAddr,cursor,width,digits,baseWord.bits,baseWord.value_eq,
      fun i hi => .inl (accZero i hi),start⟩
  obtain ⟨out,path,result,frame⟩ := coefficientLoop_run P pc qb base acc t w q v t B m loc geom
    ready le_rfl fit safe
  exact ⟨out,path,⟨result.next,result.accBits,by simpa only [pow_zero,Nat.div_one] using result.accValue⟩,frame⟩

end CRT.BinaryMerge
end

@[expose] public section
namespace CRT.BinaryMerge
open ANTLocal.IntRAM
open ANT.Ch4
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication
open InverseMachine AdaptiveDivision.StoreSafety

/-- Install the array span, clear the selected accumulator, then reload the
array span and the exact scanned multiplier width. -/
def multiplyPrelude : Block :=
  blocks [put span (reg coeffWidth), coefficientClear,
    put span (reg coeffWidth), put coeffCursor (reg coeffCount)]

def MultiplyFrame (m out : Memory) (a w : ℕ) : Prop :=
  ∀ i, 32 ≤ i → i ≠ clearSaved → i ≠ coeffCursor →
    (i < a ∨ a+w ≤ i) → out i=m i

theorem multiplyPrelude_run (P : Program) (pc acc t w B : ℕ) (m : Memory)
    (loc : Occurs P pc multiplyPrelude) (large : 259 ≤ acc) (room : acc+w≤B)
    (addr : m coeffNext=(acc:ℤ)) (wReg : m coeffWidth=(w:ℤ))
    (tReg : m coeffCount=(t:ℤ)) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+12,out⟩ (8+5*w) B ∧
      out span=(w:ℤ) ∧ out coeffCursor=(t:ℤ) ∧ (∀ i<w, out (acc+i)=0) ∧
      MultiplyFrame m out acc w := by
  let u := Function.update m span (w:ℤ)
  have p0 : P.getD (pc+0) .halt = .arithmetic .add (reg coeffWidth) (imm 0) (.direct span) :=
    loc ⟨0,by decide⟩
  have f0 : P.getD pc .halt = .arithmetic .add (reg coeffWidth) (imm 0) (.direct span) := by
    simpa only [Nat.add_zero] using p0
  have clearAt : Occurs P (pc+1) coefficientClear :=
    ExtendedEuclid.assembly_slice P pc 1 multiplyPrelude coefficientClear loc rfl rfl (by decide) rfl
  have f10 : P.getD (pc+10) .halt = .arithmetic .add (reg coeffWidth) (imm 0) (.direct span) :=
    loc ⟨10,by decide⟩
  have f11 : P.getD (pc+11) .halt = .arithmetic .add (reg coeffCount) (imm 0) (.direct coeffCursor) :=
    loc ⟨11,by decide⟩
  have start : BoundedPath P ⟨pc,m⟩ ⟨pc+1,u⟩ 1 B := by
    simpa only [wReg] using (directCopyBounded f0 safe)
  obtain ⟨z,cleared,zero,zFrame⟩ :=
    coefficientClear_run P (pc+1) acc w B u clearAt large room
      (by simp [u, coeffNext, span, addr]) (by simp [u]) (bound_at_end start)
  have cleared' : BoundedPath P ⟨pc+1,u⟩ ⟨pc+10,z⟩ (5+5*w) B := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using cleared
  have widthNext : z coeffWidth=(w:ℤ) := by
    rw [zFrame _ (by decide) (by decide) (.inl (by change 82 < acc; omega))]
    simpa only [u, Function.update_of_ne (by decide : coeffWidth ≠ span)] using wReg
  have countNext : z coeffCount=(t:ℤ) := by
    rw [zFrame _ (by decide) (by decide) (.inl (by change 74 < acc; omega))]
    simpa only [u, Function.update_of_ne (by decide : coeffCount ≠ span)] using tReg
  let q := Function.update z span (w:ℤ)
  let out := Function.update q coeffCursor (t:ℤ)
  have reload : BoundedPath P ⟨pc+10,z⟩ ⟨pc+11,q⟩ 1 B := by
    simpa only [widthNext,Nat.add_assoc,Nat.reduceAdd] using (directCopyBounded f10 (bound_at_end cleared'))
  have cReg : q coeffCount=(t:ℤ) := by
    simpa only [q, Function.update_of_ne (by decide : coeffCount ≠ span)] using countNext
  have cursor : BoundedPath P ⟨pc+11,q⟩ ⟨pc+12,out⟩ 1 B := by
    simpa only [cReg,Nat.add_assoc,Nat.reduceAdd] using (directCopyBounded f11 (bound_at_end reload))
  have run := boundedPath_trans start (boundedPath_trans cleared' (boundedPath_trans reload cursor))
  have clock : 1+(5+5*w+(1+1))=8+5*w := by omega
  refine ⟨out,clock ▸ run,by simp [out,q,span,coeffCursor],by simp [out],?_,?_⟩
  · intro i hi
    simpa only [out,q, Function.update_of_ne (by change acc+i ≠ 75; omega),
      Function.update_of_ne (by change acc+i ≠ 5; omega)] using zero i hi
  · intro i high offS offC outside
    simp only [out,q,u,Function.update_of_ne offC,Function.update_of_ne (by change i ≠ 5; omega),
      zFrame i high offS outside]

def preparedMultiplyAdd : Block := seq multiplyPrelude multiplyAddBlock

set_option maxHeartbeats 1200000 in
theorem preparedMultiplyAdd_run (P : Program) (pc qb base acc addend t w q v d B : ℕ) (m : Memory)
    (loc : Occurs P pc preparedMultiplyAdd)
    (geom : MulAddGeometry qb base acc addend t w B)
    (source : m coeffQuotient=(qb:ℤ))
    (baseWord : InverseWord m coeffCurrent base w (v:ℤ))
    (accAddr : m coeffNext=(acc:ℤ))
    (addendWord : InverseWord m coeffPrevious addend w (d:ℤ))
    (wReg : m coeffWidth=(w:ℤ)) (tReg : m coeffCount=(t:ℤ))
    (digits : ∀ i < t, m (qb+i)=(((q/2^i)%2:ℕ):ℤ))
    (qFit : q < 2^t) (sumFit : d+q*v < 2^w) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+62,out⟩
        (12+20*w+t*(12+23*w)) B ∧
      InverseWord out coeffNext acc w ((d+q*v:ℕ):ℤ) ∧ MultiplyFrame m out acc w := by
  obtain ⟨prepAt,mulAt⟩ := ExtendedEuclid.occurs_seq (a:=multiplyPrelude) (b:=multiplyAddBlock)
    loc rfl
  obtain ⟨mid,prep,width,cursor,zero,frame⟩ :=
    multiplyPrelude_run P pc acc t w B m prepAt geom.accBig geom.accRoom accAddr wReg tReg safe
  have accBig := geom.accBig
  have qBig := geom.qBig
  have baseBig := geom.curBig
  have addBig := geom.addendBase
  have qBits (i : ℕ) (hi : i<t) : mid (qb+i)=(((q/2^i)%2:ℕ):ℤ) := by
    rw [frame _ (by omega) (by change qb+i ≠ 95; omega) (by change qb+i ≠ 75; omega)]
    · exact digits i hi
    · rcases geom.qSeparate with left|right <;> omega
  have keepWord {r b : ℕ} {x : ℤ} (hw : InverseWord m r b w x)
      (rLo : 32≤r) (r95 : r≠clearSaved) (r75 : r≠coeffCursor) (rAcc : r<acc) (bLo : 259≤b)
      (apart : b+w≤acc ∨ acc+w≤b) : InverseWord mid r b w x := by
    apply inverseWord_framed hw (frame r rLo r95 r75 (.inl rAcc))
    intro i hi
    apply frame _ (by omega) (by change b+i ≠ 95; omega) (by change b+i ≠ 75; omega)
    rcases apart with left|right <;> omega
  have baseForMul := keepWord baseWord (by decide) (by decide) (by decide)
    (by change 92 < acc; omega) baseBig geom.curSeparate
  have addForMul := keepWord addendWord (by decide) (by decide) (by decide)
    (by change 69 < acc; omega) addBig geom.addendSeparate
  have sourceForMul : mid coeffQuotient=(qb:ℤ) :=
    (frame _ (by decide) (by decide) (by decide) (.inl (by change 73<acc; omega))).trans source
  have accForMul : mid coeffNext=(acc:ℤ) :=
    (frame _ (by decide) (by decide) (by decide) (.inl (by change 93<acc; omega))).trans accAddr
  obtain ⟨out,body,result,last⟩ :=
    multiplyAdd_run P (pc+12) qb base acc addend t w q v d B mid mulAt geom
      sourceForMul baseForMul accForMul addForMul cursor width qBits zero qFit sumFit (bound_at_end prep)
  have summed := boundedPath_trans prep body
  have clock : (8+5*w)+(4+15*w+t*(12+23*w))=12+20*w+t*(12+23*w) := by ring
  refine ⟨out,?_,result,?_⟩
  · rw [←clock]
    simpa only [Nat.add_assoc,Nat.reduceAdd] using summed
  · intro i hi s c outside
    exact (last i hi c outside).trans (frame i hi s c outside)

end CRT.BinaryMerge
end

@[expose] public section
namespace CRT.BinaryMerge
open ANTLocal.IntRAM
open ANT.Ch4
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication
open AdaptiveDivision hiding BoundedPath
open AdaptiveDivision.StoreSafety InverseMachine

/-- Serialize one unsigned binary word in canonical IntRAM input/output
format, trimming high zeros before copying. Zero retains its single digit. -/
def serializeResult (source width : ℕ) : Block :=
  blocks [put scanWidth (reg width), put scanRemainder (reg source),
    trimBlock, put scanNumerator (reg scanRemainder),
    put numeratorWidth (reg trimmedWidth), canonicalGcdOutput]

set_option maxHeartbeats 1400000 in
theorem serializeResult_run (P : Program) (pc source width addr w x B : ℕ) (m : Memory)
    (loc : Occurs P pc (serializeResult source width))
    (registers : source ≠ scanWidth) (addrBig : 64 ≤ addr) (room : addr+w≤B)
    (fit : x.size+2≤w) (word : InverseWord m source addr w (x:ℤ))
    (widthReg : m width=(w:ℤ)) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+25,out⟩ (16+11*w) B ∧
      outputMatches out [(x:ℤ)] := by
  have f0' : P.getD (pc+0) .halt =
      .arithmetic .add (reg width) (imm 0) (.direct scanWidth) :=
    loc ⟨0,by change 0 < 25; decide⟩
  have f0 : P.getD pc .halt =
      .arithmetic .add (reg width) (imm 0) (.direct scanWidth) := by
    simpa only [Nat.add_zero] using f0'
  have f1 : P.getD (pc+1) .halt =
      .arithmetic .add (reg source) (imm 0) (.direct scanRemainder) :=
    loc ⟨1,by change 1 < 25; decide⟩
  have trim : Occurs P (pc+2) trimBlock :=
    ExtendedEuclid.assembly_slice P pc 2 (serializeResult source width) trimBlock loc
      rfl rfl (by change 2+7 ≤ 25; decide) rfl
  have f9 : P.getD (pc+9) .halt =
      .arithmetic .add (reg scanRemainder) (imm 0) (.direct scanNumerator) :=
    loc ⟨9,by change 9 < 25; decide⟩
  have f10 : P.getD (pc+10) .halt =
      .arithmetic .add (reg trimmedWidth) (imm 0) (.direct numeratorWidth) :=
    loc ⟨10,by change 10 < 25; decide⟩
  have emit : Occurs P (pc+11) canonicalGcdOutput :=
    ExtendedEuclid.assembly_slice P pc 11 (serializeResult source width) canonicalGcdOutput loc
      rfl rfl (by change 11+14 ≤ 25; decide) rfl
  let u := Function.update m scanWidth (w:ℤ)
  let v := Function.update u scanRemainder (addr:ℤ)
  have stepWidth : BoundedPath P ⟨pc,m⟩ ⟨pc+1,u⟩ 1 B := by
    simpa only [widthReg] using (directCopyBounded f0 safe)
  have aReg : u source=(addr:ℤ) := by
    simpa only [u,Function.update_of_ne registers] using word.addr
  have stepAddr : BoundedPath P ⟨pc+1,u⟩ ⟨pc+2,v⟩ 1 B := by
    simpa only [aReg,Nat.add_assoc,Nat.reduceAdd] using (directCopyBounded f1 (bound_at_end stepWidth))
  have sameBank (i : ℕ) : v (addr+i)=m (addr+i) := by
    simp only [v,u, Function.update_of_ne (by change addr+i ≠ 32;omega),
      Function.update_of_ne (by change addr+i ≠ 35;omega)]
  have wordV : InverseWord v scanRemainder addr w (x:ℤ) := by
    refine ⟨by simp [v], fun i hi => ?_, ?_⟩
    · rw [sameBank]; exact word.bits i hi
    · have transfer (s : ℕ) : wordValue v addr s = wordValue m addr s := by
        induction s with
        | zero => rfl
        | succ i ih => rw [wordValue,wordValue,sameBank,ih]
      exact (transfer w).trans word.value_eq
  have widthV : v scanWidth=(w:ℤ) := by simp [v,u,scanWidth,scanRemainder]
  obtain ⟨z,cut,xWidth,trimFrame⟩ :=
    InverseReadout.trimBlock_bounded P (pc+2) addr w x B v trim addrBig wordV.addr widthV
      wordV.value_eq wordV.bits (bound_at_end stepAddr) room
  have cut' : BoundedPath P ⟨pc+2,v⟩ ⟨pc+9,z⟩ (2+6*w) B := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using (show BoundedPath P ⟨pc+2,v⟩ ⟨pc+2+7,z⟩ (2+6*w) B from cut)
  have addrZ : z scanRemainder=(addr:ℤ) :=
    (trimFrame _ (by decide) (by decide)).trans wordV.addr
  let loadAddr := Function.update z scanNumerator (addr:ℤ)
  let ready := Function.update loadAddr numeratorWidth (x.size:ℤ)
  have loadAfter : BoundedPath P ⟨pc+9,z⟩ ⟨pc+10,loadAddr⟩ 1 B := by
    simpa only [addrZ,Nat.add_assoc,Nat.reduceAdd] using (directCopyBounded f9 (bound_at_end cut'))
  have widthAfter : loadAddr trimmedWidth=(x.size:ℤ) := by
    simpa only [loadAddr,Function.update_of_ne (by decide : trimmedWidth ≠ scanNumerator)]
      using xWidth
  have readyRun : BoundedPath P ⟨pc+10,loadAddr⟩ ⟨pc+11,ready⟩ 1 B := by
    simpa only [widthAfter,Nat.add_assoc,Nat.reduceAdd] using (directCopyBounded f10 (bound_at_end loadAfter))
  have finalBits : PaddedBits ready addr x := by
    intro i hi
    have both : ready (addr+i)=v (addr+i) := by
      simp only [ready,loadAddr,Function.update_of_ne (by change addr+i ≠ 40;omega),
        Function.update_of_ne (by change addr+i ≠ 34;omega),trimFrame (addr+i)
          (by change addr+i ≠ 19;omega) (by change addr+i ≠ 39;omega)]
    rw [both]
    exact wordValue_digits v addr w x wordV.bits wordV.value_eq i (by omega)
  have wlen : bitLength (x:ℤ) ≤ w := by
    simp only [bitLength,Int.natAbs_natCast]
    exact max_le (by omega) (by omega)
  obtain ⟨out,last,correct⟩ :=
    canonicalGcdOutput_checked P (pc+11) addr x ready emit addrBig
      (by simp [ready,loadAddr,scanNumerator,numeratorWidth]) (by simp [ready]) finalBits B
      (bound_at_end readyRun) (by omega)
  have last' : BoundedPath P ⟨pc+11,ready⟩ ⟨pc+25,out⟩ (10+5*bitLength x) B := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using (show BoundedPath P ⟨pc+11,ready⟩ ⟨pc+11+14,out⟩ (10+5*bitLength x) B from last)
  have joined := boundedPath_trans stepWidth (boundedPath_trans stepAddr (boundedPath_trans cut'
    (boundedPath_trans loadAfter (boundedPath_trans readyRun last'))))
  exact ⟨out,boundedPath_mono joined (by omega),correct⟩

end CRT.BinaryMerge
end

@[expose] public section
namespace CRT.BinaryMerge
open ANTLocal.IntRAM
open ANT.Ch4
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing
open InverseMachine AdaptiveDivision.StoreSafety

/-- A nonbranching instruction with a direct destination. Its operands are
interpreted by the same read and arithmetic operations as the IntRAM. -/
structure ControlWrite where
  dst : ℕ
  op : Arithmetic
  left : Operand
  right : Operand

def ControlWrite.copy (dst src : ℕ) : ControlWrite :=
  ⟨dst,.add,reg src,imm 0⟩

def ControlWrite.literal (dst : ℕ) (x : ℤ) : ControlWrite :=
  ⟨dst,.add,imm x,imm 0⟩

def ControlWrite.instruction (c : ControlWrite) : Instruction :=
  .arithmetic c.op c.left c.right (.direct c.dst)

def controlTape (ws : List ControlWrite) : Block := blocks (ws.map (op ∘ ControlWrite.instruction))

theorem controlTape_length (ws : List ControlWrite) :
    (controlTape ws).length = ws.length := by
  induction ws with
  | nil => rfl
  | cons c cs ih =>
    change 1+(controlTape cs).length=cs.length+1
    rw [ih,Nat.add_comm]

/-- Certify that the sequential writes are defined, and that each computed
value fits the register bound at the exact state when the instruction runs. -/
inductive ControlTrace (B : ℕ) : List ControlWrite → Memory → Memory → Prop
  | empty (m : Memory) : ControlTrace B [] m m
  | next {c : ControlWrite} {cs : List ControlWrite} {m out : Memory} {x y z : ℤ}
      (left : ANTLocal.IntRAM.read m c.left=some x)
      (right : ANTLocal.IntRAM.read m c.right=some y)
      (value : arithmetic c.op x y=some z)
      (fits : z.natAbs≤B)
      (rest : ControlTrace B cs (Function.update m c.dst z) out) :
      ControlTrace B (c::cs) m out

theorem ControlTrace.copy {B dst src : ℕ} {cs : List ControlWrite} {m out : Memory}
    (sz : (m src).natAbs≤B)
    (rest : ControlTrace B cs (Function.update m dst (m src)) out) :
    ControlTrace B (ControlWrite.copy dst src::cs) m out :=
  .next rfl rfl (by simp [ControlWrite.copy,arithmetic]) sz rest

theorem ControlTrace.literal {B dst : ℕ} {z : ℤ} {cs : List ControlWrite} {m out : Memory}
    (sz : z.natAbs≤B) (rest : ControlTrace B cs (Function.update m dst z) out) :
    ControlTrace B (ControlWrite.literal dst z::cs) m out :=
  .next rfl rfl (by simp [ControlWrite.literal,arithmetic]) sz rest

theorem ControlTrace.frame {B : ℕ} {cs : List ControlWrite} {m out : Memory}
    (h : ControlTrace B cs m out) (i : ℕ) (outside : i ∉ cs.map ControlWrite.dst) :
    out i=m i := by
  induction h with
  | empty => rfl
  | @next c cs m out x y z left right value fits rest ih =>
    have off : i ≠ c.dst := fun hi => outside (by simp [hi])
    have inTail : i ∉ cs.map ControlWrite.dst := fun hi => outside (by simp [hi])
    exact (ih inTail).trans (Function.update_of_ne off z m)

theorem controlTape_run (P : Program) (pc B : ℕ) (cs : List ControlWrite) (m out : Memory)
    (loc : Occurs P pc (controlTape cs)) (trace : ControlTrace B cs m out) (safe : StoreBound B m) :
    BoundedPath P ⟨pc,m⟩ ⟨pc+cs.length,out⟩ cs.length B := by
  induction trace generalizing pc with
  | empty m =>
    simp only [List.length_nil,Nat.add_zero]
    refine ⟨0,le_rfl,rfl,?_⟩
    intro n hn v result
    have zero : n=0 := Nat.eq_zero_of_le_zero hn
    subst n
    change some ⟨pc,m⟩=some v at result
    cases result
    exact safe
  | @next c cs m out x y z left right value fits rest ih =>
    have outer : Occurs P pc (seq (op c.instruction) (controlTape cs)) := loc
    obtain ⟨here,tail⟩ := ExtendedEuclid.occurs_seq outer rfl
    have fetched : P.getD (pc+0) .halt = c.instruction := here ⟨0,by change 0 < 1; decide⟩
    have start : P.getD pc .halt = .arithmetic c.op c.left c.right (.direct c.dst) := by
      simpa only [ControlWrite.instruction,Nat.add_zero] using fetched
    have one := registerWrite_path start left right value rfl safe fits
    have later := ih (pc+1) tail (bound_at_end one)
    simpa only [List.length_cons,Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_comm 1 cs.length]
      using boundedPath_trans one later

end CRT.BinaryMerge
end

@[expose] public section
namespace CRT.BinaryMerge
open ANTLocal.IntRAM
open ANT.Ch4
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing
open InverseMachine AdaptiveDivision.StoreSafety

def copyWrites (moves : List (ℕ×ℕ)) : List ControlWrite :=
  moves.map (fun p => ControlWrite.copy p.1 p.2)

def snapshotMemory (origin : Memory) (moves : List (ℕ×ℕ)) (m : Memory) : Memory :=
  moves.foldl (fun cur p => Function.update cur p.1 (origin p.2)) m

/-- Copy from stable high registers without needing to certify each current
source again. The sequential updates agree with reading all the sources
from a snapshot because every destination is below the source region. -/
theorem snapshotCopies_trace (origin m : Memory) (moves : List (ℕ×ℕ)) (cut B : ℕ)
    (shape : ∀ p ∈ moves, p.1 < cut ∧ cut ≤ p.2)
    (unchanged : ∀ i, cut ≤ i → m i=origin i) (safe : StoreBound B m) :
    ControlTrace B (copyWrites moves) m (snapshotMemory origin moves m) := by
  induction moves generalizing m with
  | nil => exact .empty m
  | cons p ps ih =>
    have bounds := shape p (by simp)
    have source := unchanged p.2 bounds.2
    let next := Function.update m p.1 (origin p.2)
    have size : (origin p.2).natAbs ≤ B := by rw [←source]; exact safe p.2
    have live (i : ℕ) (hi : cut ≤ i) : next i=origin i := by
      rw [show next i=m i from Function.update_of_ne (by omega : i ≠ p.1) ..]
      exact unchanged i hi
    have rest := ih next (fun d hd => shape d (by simp [hd])) live (boundedUpdate safe size)
    change ControlTrace B (ControlWrite.copy p.1 p.2::copyWrites ps) m (snapshotMemory origin ps next)
    apply ControlTrace.next (x:=origin p.2) (y:=0) (z:=origin p.2)
    · exact congrArg some source
    · rfl
    · simp [ControlWrite.copy,arithmetic]
    · exact size
    · exact rest

theorem snapshotCopies_run (P : Program) (pc cut B : ℕ) (moves : List (ℕ×ℕ)) (m : Memory)
    (loc : Occurs P pc (controlTape (copyWrites moves)))
    (shape : ∀ p ∈ moves, p.1 < cut ∧ cut ≤ p.2) (safe : StoreBound B m) :
    BoundedPath P ⟨pc,m⟩ ⟨pc+moves.length,snapshotMemory m moves m⟩ moves.length B ∧
    (∀ i, i ∉ moves.map Prod.fst → snapshotMemory m moves m i=m i) := by
  have trace := snapshotCopies_trace m m moves cut B shape (fun _ _ => rfl) safe
  refine ⟨by simpa only [copyWrites,List.length_map] using
    (controlTape_run P pc B _ _ _ loc trace safe),?_⟩
  intro i hi
  apply trace.frame
  simpa only [copyWrites,List.map_map,Function.comp_def,ControlWrite.copy] using hi

structure MultiplyPorts where
  q : ℕ
  base : ℕ
  dest : ℕ
  addend : ℕ
  count : ℕ
  width : ℕ

structure MultiplyPorts.High (p : MultiplyPorts) : Prop where
  q : 128 ≤ p.q
  base : 128 ≤ p.base
  dest : 128 ≤ p.dest
  addend : 128 ≤ p.addend
  count : 128 ≤ p.count
  width : 128 ≤ p.width

def multiplyCopies (p : MultiplyPorts) : List (ℕ×ℕ) :=
  [(coeffQuotient,p.q),(coeffCurrent,p.base),(coeffNext,p.dest),
    (coeffPrevious,p.addend),(coeffCount,p.count),(coeffWidth,p.width)]

def configuredMultiplyAdd (p : MultiplyPorts) : Block :=
  seq (controlTape (copyWrites (multiplyCopies p))) preparedMultiplyAdd

set_option maxHeartbeats 1400000 in
theorem configuredMultiplyAdd_run (P : Program) (pc qb base acc addend t w q v d B : ℕ)
    (m : Memory) (p : MultiplyPorts)
    (loc : Occurs P pc (configuredMultiplyAdd p)) (ports : p.High) (destLow : p.dest < 259)
    (geom : MulAddGeometry qb base acc addend t w B)
    (qAddr : m p.q=(qb:ℤ))
    (baseWord : InverseWord m p.base base w (v:ℤ))
    (accAddr : m p.dest=(acc:ℤ))
    (addendWord : InverseWord m p.addend addend w (d:ℤ))
    (wReg : m p.width=(w:ℤ)) (tReg : m p.count=(t:ℤ))
    (digits : ∀ i < t, m (qb+i)=(((q/2^i)%2:ℕ):ℤ))
    (qFit : q < 2^t) (sumFit : d+q*v < 2^w) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+68,out⟩ (18+20*w+t*(12+23*w)) B ∧
      InverseWord out p.dest acc w ((d+q*v:ℕ):ℤ) ∧
      (∀ i, 128 ≤ i → (i < acc ∨ acc+w ≤ i) → out i=m i) := by
  let moves := multiplyCopies p
  let mid := snapshotMemory m moves m
  have shape : ∀ a ∈ moves, a.1 < 128 ∧ 128 ≤ a.2 := by
    intro a ha
    simp only [moves,multiplyCopies,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨by change 73 < 128;decide,ports.q⟩
    · exact ⟨by change 92 < 128;decide,ports.base⟩
    · exact ⟨by change 93 < 128;decide,ports.dest⟩
    · exact ⟨by change 69 < 128;decide,ports.addend⟩
    · exact ⟨by change 74 < 128;decide,ports.count⟩
    · exact ⟨by change 82 < 128;decide,ports.width⟩
  obtain ⟨cfg,mul⟩ := ExtendedEuclid.occurs_seq
    (a:=controlTape (copyWrites moves)) (b:=preparedMultiplyAdd) loc rfl
  obtain ⟨runConfig,frame⟩ := snapshotCopies_run P pc 128 B moves m cfg shape safe
  have keep (i : ℕ) (hi : 128 ≤ i) : mid i=m i := by
    apply frame
    intro mem
    obtain ⟨a,inside,eq⟩ := List.mem_map.mp mem
    have low := (shape a inside).1
    omega
  have qPtr : mid coeffQuotient=(qb:ℤ) := by
    simpa [mid,moves,snapshotMemory,multiplyCopies,coeffQuotient,coeffCurrent,coeffNext,
      coeffPrevious,coeffCount,coeffWidth] using qAddr
  have basePtr : mid coeffCurrent=(base:ℤ) := by
    simpa [mid,moves,snapshotMemory,multiplyCopies,coeffQuotient,coeffCurrent,coeffNext,
      coeffPrevious,coeffCount,coeffWidth] using baseWord.addr
  have accPtr : mid coeffNext=(acc:ℤ) := by
    simpa [mid,moves,snapshotMemory,multiplyCopies,coeffQuotient,coeffCurrent,coeffNext,
      coeffPrevious,coeffCount,coeffWidth] using accAddr
  have addPtr : mid coeffPrevious=(addend:ℤ) := by
    simpa [mid,moves,snapshotMemory,multiplyCopies,coeffQuotient,coeffCurrent,coeffNext,
      coeffPrevious,coeffCount,coeffWidth] using addendWord.addr
  have widthPtr : mid coeffWidth=(w:ℤ) := by
    simpa [mid,moves,snapshotMemory,multiplyCopies,coeffQuotient,coeffCurrent,coeffNext,
      coeffPrevious,coeffCount,coeffWidth] using wReg
  have countPtr : mid coeffCount=(t:ℤ) := by
    simpa [mid,moves,snapshotMemory,multiplyCopies,coeffQuotient,coeffCurrent,coeffNext,
      coeffPrevious,coeffCount,coeffWidth] using tReg
  have transport {r s a : ℕ} {x : ℤ} (bword : InverseWord m r a w x)
      (ptr : mid s=(a:ℤ)) (high : 259 ≤ a) : InverseWord mid s a w x := by
    have values (i : ℕ) : wordValue mid a i=wordValue m a i := by
      induction i with
      | zero => rfl
      | succ j ih => rw [wordValue,wordValue,keep (a+j) (by omega),ih]
    exact ⟨ptr,fun i hi => (keep (a+i) (by omega)) ▸ bword.bits i hi,
      (values w).trans bword.value_eq⟩
  have qBig := geom.qBig
  have qData (i : ℕ) (hi : i < t) : mid (qb+i)=(((q/2^i)%2:ℕ):ℤ) :=
    (keep _ (by omega)).trans (digits i hi)
  obtain ⟨out,last,result,frameLast⟩ :=
    preparedMultiplyAdd_run P (pc+6) qb base acc addend t w q v d B mid mul geom
      qPtr (transport baseWord basePtr geom.curBig) accPtr
      (transport addendWord addPtr geom.addendBase) widthPtr countPtr qData qFit sumFit
      (bound_at_end runConfig)
  have preserved (i : ℕ) (hi : 128 ≤ i) (apart : i < acc ∨ acc+w ≤ i) : out i=m i :=
    (frameLast i (by omega) (by change i ≠ 95;omega) (by change i ≠ 75;omega) apart).trans (keep i hi)
  have accBig := geom.accBig
  have changedReg : out p.dest=(acc:ℤ) :=
    (preserved p.dest ports.dest (.inl (by omega))).trans accAddr
  refine ⟨out,?_,⟨changedReg,result.bits,result.value_eq⟩,preserved⟩
  have joined := boundedPath_trans runConfig last
  have clock : 6+(12+20*w+t*(12+23*w))=18+20*w+t*(12+23*w) := by ring
  rw [←clock]
  simpa only [show moves.length=6 by rfl,Nat.add_assoc,Nat.reduceAdd] using joined

end CRT.BinaryMerge
end

@[expose] public section
namespace CRT.BinaryDivider

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (deterministicCode)
open ANT.Ch4.TwoSquaresMachine.Assembly
open ANT.Ch4.TwoSquaresMachine.Multiplication
open ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.AdaptiveDivision hiding BoundedPath
open ANT.Ch4.AdaptiveDivision.StoreSafety

/-- Unchanged high registers and data outside the remainder bank. -/
abbrev RemainderFrame := ScanFrame

/-- Both operands stay in their original binary arrays. The restoring scan
needs only the shorter width plus one output/carry digit. -/
abbrev remainderCore : Block := scanBlock

private theorem wordValue_all_zero (m : Memory) (a w : ℕ)
    (zero : ∀ i < w, m (a+i)=0) : wordValue m a w=0 := by
  induction w with
  | zero => rfl
  | succ j ih => rw [wordValue,zero j (by omega),mul_zero,add_zero,ih (fun i hi => zero i (by omega))]

theorem bootstrap {m : Memory} {a b u w t x d : ℕ}
    (remPtr : m scanRemainder = a) (divPtr : m scanDivisor = b)
    (numPtr : m scanNumerator = u) (width : m scanWidth = w) (cursor : m scanCursor = t)
    (nx : x < 2^t) (dd : d < 2^w)
    (numerator : ∀ i < t, m (u+i)=(((x/2^i)%2 : ℕ):ℤ))
    (divisor : ∀ i < w, m (b+i)=(((d/2^i)%2 : ℕ):ℤ))
    (clear : ∀ i < w, m (a+i)=0) :
    ScanReady m a b u w t x d t := by
  refine ⟨remPtr,divPtr,numPtr,width,cursor,fun i h => .inl (clear i h),?_,?_,?_,numerator⟩
  · intro i hi
    rw [divisor i hi]
    have h := Nat.mod_lt (d/2^i) (show 0 < 2 by decide)
    omega
  · rw [wordValue_all_zero m a w clear, Nat.div_eq_of_lt nx]
    simp
  · simpa [Nat.mod_eq_of_lt dd] using highPrefix_value m d b 0 w (fun i hi => by simpa using divisor i hi)

/-- Registers tracked by the existing bounds proof outside the live scan pointers. -/
structure ControlLimits (m : Memory) (L : ℕ) : Prop where
  span : 1 ≤ m 5 ∧ m 5 ≤ 1+L
  lane : 0 ≤ m 13 ∧ m 13 ≤ 1+L
  seed : 260 ≤ m 38 ∧ m 38 ≤ 260+3*(L:ℤ)
  numWidth : 0 ≤ m 40 ∧ m 40 ≤ L
  divWidth : 0 ≤ m 41 ∧ m 41 ≤ L

set_option maxHeartbeats 700000 in
theorem scan_entry {m : Memory} {L stop B a b u w t x d : ℕ}
    (ready : ScanReady m a b u w t x d t)
    (span : 1 ≤ w ∧ w ≤ L+1) (width : t ≤ L+1)
    (ab : 259 ≤ a ∧ a ≤ 259+2*L)
    (bb : 259 ≤ b ∧ b ≤ 259+2*L)
    (ub : 259 ≤ u ∧ u ≤ 259+2*L)
    (ctrl : ControlLimits m L) (heap : BinaryHeap stop m) (safe : StoreBound B m) :
    RoundGood L stop B 13 m := by
  refine ⟨?_,by intro enabled; change false=true at enabled; contradiction,heap,safe⟩
  intro i shape present
  by_cases small : i < 64
  · interval_cases i <;> simp [roundTag,roundSlots,boundedSlot] at present
    all_goals subst shape
    all_goals simp only [Inside,Aff.at,zero_mul,add_zero,zero_add,one_mul]
    · exact ctrl.span
    · exact ctrl.lane
    · rw [ready.remPtr]
      exact_mod_cast ab
    · rw [ready.divPtr]
      exact_mod_cast bb
    · rw [ready.numPtr]
      exact_mod_cast ub
    · rw [ready.activeWidth]
      exact_mod_cast (show 1 ≤ w ∧ w ≤ 1+L by omega)
    · rw [ready.left]
      exact_mod_cast (show 0 ≤ t ∧ t ≤ 1+L by omega)
    · exact ctrl.seed
    · exact ctrl.numWidth
    · exact ctrl.divWidth
  · simp [boundedSlot,small] at present

set_option maxHeartbeats 1500000 in
private theorem scan_section_equal :
    (roundTape.drop 13).take 50 = deterministicCode (remainderCore.emit 13) := by rfl

private theorem scan_section_site :
    Occurs (roundSection 13 63) 13 remainderCore := by
  intro i
  have hi : i.val < 50 := i.isLt
  change (roundSection 13 63).getD (13+i.val) .halt =
    (deterministicCode (remainderCore.emit 13)).getD i.val .halt
  rw [section_fetch _ _ _ (by omega),if_pos (by omega),← scan_section_equal]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hi,List.getElem?_drop]

set_option maxHeartbeats 1800000 in
private theorem relocated_scan_code (base : ℕ) :
    deterministicCode (remainderCore.emit (base+13)) =
      (deterministicCode (remainderCore.emit 13)).map (shiftInstruction base) := by rfl

private theorem scan_placement {P : Program} {base : ℕ}
    (site : Occurs P (base+13) remainderCore) :
    ∀ i < 80, 13 ≤ i → i < 63 →
      P.getD (base+i) .halt = shiftInstruction base (roundTape.getD i .halt) := by
  intro i _ low high
  let j := i-13
  have jlt : j < 50 := by dsimp [j]; omega
  have idx : 13+j=i := by dsimp [j]; omega
  have placed := site ⟨j,jlt⟩
  change P.getD (base+13+j) .halt = (deterministicCode (remainderCore.emit (base+13))).getD j .halt at placed
  rw [relocated_scan_code] at placed
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map] at placed
  have jHas : j < (deterministicCode (remainderCore.emit 13)).length := jlt
  rw [List.getElem?_eq_getElem jHas] at placed
  simp only [Option.map_some,Option.getD_some,Nat.add_assoc,idx] at placed
  have inside : roundTape.getD i .halt = (deterministicCode (remainderCore.emit 13)).getD j .halt := by
    rw [← scan_section_equal]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt jlt,List.getElem?_drop,idx]
  rw [inside]
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem jHas,Option.getD_some] using placed

/-- Run the original restoring tape on CRT's unchanged numerator and divisor
banks. The result, prefix cell bound, and frame refer to one execution. -/
theorem remainder_run (P : Program) (base a b u w t x d L stop B : ℕ) (m : Memory)
    (site : Occurs P (base+13) remainderCore)
    (banks : ScanBanks a b u w t) (ready : ScanReady m a b u w t x d t)
    (positive : 0 < d) (fits : 2*(d:ℤ) ≤ 2^w)
    (sep : 264+5*L < stop) (cap : 264+5*L ≤ B)
    (safe : RoundGood L stop B 13 m) :
    ∃ out, BoundedPath P ⟨base+13,m⟩ ⟨base+63,out⟩ (1+t*(20+32*w)) B ∧
      wordValue out a w=((x%d:ℕ):ℤ) ∧ ScanReady out a b u w t x d 0 ∧
      RemainderFrame m out a w ∧ BinaryHeap stop out := by
  obtain ⟨out,path,rem,final,frame⟩ :=
    scanBlock_run (roundSection 13 63) 13 a b u w t x d m scan_section_site banks ready positive fits
  obtain ⟨bounded,live⟩ := section_bounded_path (scan_placement site) sep cap safe path
  exact ⟨out,bounded,rem,final,frame,live.heap⟩

end CRT.BinaryDivider
end

@[expose] public section
namespace CRT.BitRAM
open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (deterministicCode)
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.AdaptiveDivision hiding BoundedPath
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final)
open ANT.Ch4.ExtendedEuclid (occurs_seq)
open CRT.BinaryMerge CRT.BinaryDivider

abbrev regZero := 240
abbrev regOne := 241
abbrev regSeed := 242

structure ReduceRegisters where
  rem : ℕ
  div : ℕ
  num : ℕ
  width : ℕ
  count : ℕ

def StablePort (i : ℕ) : Prop := 128 ≤ i ∧ i < 259

structure ReduceRegisters.Stable (r : ReduceRegisters) : Prop where
  rem : StablePort r.rem
  div : StablePort r.div
  num : StablePort r.num
  width : StablePort r.width
  count : StablePort r.count

def clearMoves (r : ReduceRegisters) : List (ℕ×ℕ) :=
  [(cpFrom,r.rem),(cpTo,r.rem),(cpLeft,r.width)]

def scanMoves (r : ReduceRegisters) : List (ℕ×ℕ) :=
  [(scanRemainder,r.rem),(scanDivisor,r.div),(scanNumerator,r.num),
    (scanWidth,r.width),(scanCursor,r.count),(5,regOne),(13,regZero),
    (38,regSeed),(40,regZero),(41,regZero)]

def reduce (r : ReduceRegisters) : Block :=
  seq (controlTape (copyWrites (clearMoves r)))
    (seq (transfer true) (seq (controlTape (copyWrites (scanMoves r))) remainderCore))

theorem reduce_length (r : ReduceRegisters) : (reduce r).length=69 := by rfl

private theorem reduce_sites {P : Program} {pc : ℕ} {r : ReduceRegisters}
    (loc : Occurs P pc (reduce r)) :
    Occurs P pc (controlTape (copyWrites (clearMoves r))) ∧ Occurs P (pc+3) (transfer true) ∧
      Occurs P (pc+9) (controlTape (copyWrites (scanMoves r))) ∧ Occurs P (pc+19) remainderCore := by
  obtain ⟨first,after⟩ := occurs_seq loc rfl
  obtain ⟨clear,following⟩ := occurs_seq after rfl
  obtain ⟨setup,scan⟩ := occurs_seq following rfl
  exact ⟨first,clear,setup,scan⟩

theorem snapshot_keep {moves : List (ℕ×ℕ)} {m out : Memory}
    (frame : ∀ i, i ∉ moves.map Prod.fst → out i=m i)
    (lo : ∀ p ∈ moves, p.1 < 128) (i : ℕ) (hi : 128 ≤ i) : out i=m i := by
  apply frame
  intro inside
  obtain ⟨p,member,eq⟩ := List.mem_map.mp inside
  have small := lo p member
  omega

set_option maxHeartbeats 1700000 in
theorem reduce_run (P : Program) (pc a b u w t x d L stop B : ℕ) (r : ReduceRegisters) (m : Memory)
    (loc : Occurs P pc (reduce r)) (ctrl : r.Stable)
    (rp : m r.rem=(a:ℤ)) (dp : m r.div=(b:ℤ)) (np : m r.num=(u:ℤ))
    (ww : m r.width=(w:ℤ)) (tt : m r.count=(t:ℤ))
    (c0 : m regZero=0) (c1 : m regOne=1) (seed : m regSeed=260)
    (ab : 259 ≤ a ∧ a ≤ 259+2*L) (bb : 259 ≤ b ∧ b ≤ 259+2*L) (ub : 259 ≤ u ∧ u ≤ 259+2*L)
    (banks : ScanBanks a b u w t)
    (num : NaturalWord m u t x) (den : NaturalWord m b w d)
    (positive : 0 < d) (fits : 2*(d:ℤ) ≤ 2^w)
    (span : 1 ≤ w ∧ w ≤ L+1) (width : t ≤ L+1)
    (sep : 264+5*L < stop) (cap : 264+5*L ≤ B)
    (heap : BinaryHeap stop m) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+69,out⟩ (15+6*w+t*(20+32*w)) B ∧
      NaturalWord out a w (x%d) ∧ BinaryHeap stop out ∧
      ∀ i, 128 ≤ i → (i < a ∨ a+w ≤ i) → out i=m i := by
  have sites := reduce_sites loc
  have room : a+w ≤ B := by omega
  have shape (p : ℕ×ℕ) (hp : p ∈ clearMoves r) : p.1 < 128 ∧ 128 ≤ p.2 := by
    simp only [clearMoves,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · exact ⟨by change cpFrom < 128; decide,ctrl.rem.1⟩
    · exact ⟨by change cpTo < 128; decide,ctrl.rem.1⟩
    · exact ⟨by change cpLeft < 128; decide,ctrl.width.1⟩
  obtain ⟨prep,prepFrame⟩ := snapshotCopies_run P pc 128 B (clearMoves r) m sites.1 shape safe
  let start := snapshotMemory m (clearMoves r) m
  have p1 : start cpFrom=(a:ℤ) := by simpa [start,snapshotMemory,clearMoves] using rp
  have p2 : start cpTo=(a:ℤ) := by simpa [start,snapshotMemory,clearMoves] using rp
  have p3 : start cpLeft=(w:ℤ) := by simpa [start,snapshotMemory,clearMoves] using ww
  obtain ⟨clean,clearRun,_,_,_,zero,clearFrame⟩ :=
    transfer_run P (pc+3) a a w B start true sites.2.1 ab.1 ab.1 room room (.inl le_rfl)
      p1 p2 p3 (boundedPath_final prep)
  have runClear : BoundedPath P ⟨pc+3,start⟩ ⟨pc+9,clean⟩ (1+6*w) B := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using clearRun
  have preserve (i : ℕ) (hi : 128 ≤ i) (apart : i < a ∨ a+w ≤ i) : clean i=m i :=
    (clearFrame i (by change i ≠ 121; omega) (by change i ≠ 122; omega)
      (by change i ≠ 123; omega) apart).trans
      (snapshot_keep prepFrame (fun p hp => (shape p hp).1) i hi)
  have ctrlKeep (i : ℕ) (h : StablePort i) : clean i=m i := preserve i h.1 (.inl (by have := h.2; omega))
  have scShape (p : ℕ×ℕ) (hp : p ∈ scanMoves r) : p.1 < 128 ∧ 128 ≤ p.2 := by
    simp only [scanMoves,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨by change scanRemainder < 128; decide,ctrl.rem.1⟩
    · exact ⟨by change scanDivisor < 128; decide,ctrl.div.1⟩
    · exact ⟨by change scanNumerator < 128; decide,ctrl.num.1⟩
    · exact ⟨by change scanWidth < 128; decide,ctrl.width.1⟩
    · exact ⟨by change scanCursor < 128; decide,ctrl.count.1⟩
    all_goals decide
  obtain ⟨configured,frame⟩ :=
    snapshotCopies_run P (pc+9) 128 B (scanMoves r) clean sites.2.2.1 scShape (boundedPath_final runClear)
  let state := snapshotMemory clean (scanMoves r) clean
  have cfgRun : BoundedPath P ⟨pc+9,clean⟩ ⟨pc+19,state⟩ 10 B := by
    simpa only [state,Nat.add_assoc,Nat.reduceAdd,scanMoves,List.length_cons,List.length_nil] using configured
  have keeps (i : ℕ) (hi : 128 ≤ i) : state i=clean i :=
    snapshot_keep frame (fun p hp => (scShape p hp).1) i hi
  have preserve' (i : ℕ) (hi : 128 ≤ i) (apart : i < a ∨ a+w ≤ i) : state i=m i :=
    (keeps i hi).trans (preserve i hi apart)
  have rem : state scanRemainder=(a:ℤ) := by
    simpa [state,snapshotMemory,scanMoves] using (ctrlKeep _ ctrl.rem).trans rp
  have divisor : state scanDivisor=(b:ℤ) := by
    simpa [state,snapshotMemory,scanMoves] using (ctrlKeep _ ctrl.div).trans dp
  have numerator : state scanNumerator=(u:ℤ) := by
    simpa [state,snapshotMemory,scanMoves] using (ctrlKeep _ ctrl.num).trans np
  have aw : state scanWidth=(w:ℤ) := by
    simpa [state,snapshotMemory,scanMoves] using (ctrlKeep _ ctrl.width).trans ww
  have tc : state scanCursor=(t:ℤ) := by
    simpa [state,snapshotMemory,scanMoves] using (ctrlKeep _ ctrl.count).trans tt
  have s1 : state 5=1 := by simpa [state,snapshotMemory,scanMoves] using (ctrlKeep regOne (by unfold StablePort; decide)).trans c1
  have s13 : state 13=0 := by simpa [state,snapshotMemory,scanMoves] using (ctrlKeep regZero (by unfold StablePort; decide)).trans c0
  have s38 : state 38=260 := by simpa [state,snapshotMemory,scanMoves] using (ctrlKeep regSeed (by unfold StablePort; decide)).trans seed
  have s40 : state 40=0 := by simpa [state,snapshotMemory,scanMoves] using (ctrlKeep regZero (by unfold StablePort; decide)).trans c0
  have s41 : state 41=0 := by simpa [state,snapshotMemory,scanMoves] using (ctrlKeep regZero (by unfold StablePort; decide)).trans c0
  have standard : ControlLimits state L := by
    constructor <;> first | (rw [s1]; omega) | (rw [s13]; omega) | (rw [s38]; omega) | (rw [s40]; omega) | (rw [s41]; omega)
  have dh : ∀ i < w, state (b+i)=m (b+i) := fun i hi =>
    preserve' _ (by omega) (by have := banks.apartDiv; omega)
  have nh : ∀ i < t, state (u+i)=m (u+i) := fun i hi =>
    preserve' _ (by omega) (by have := banks.apartNum; omega)
  have clearState (i : ℕ) (hi : i < w) : state (a+i)=0 := by
    rw [keeps _ (by omega)]
    simpa using zero i hi
  have hp : BinaryHeap stop state := by
    intro i hi endi
    by_cases hin : a ≤ i ∧ i < a+w
    · have idx : i=a+(i-a) := by omega
      rw [idx,clearState _ (by omega)]
      exact ⟨by decide,by decide⟩
    · rw [preserve' i (by omega) (by omega)]
      exact heap i hi endi
  have live := bootstrap rem divisor numerator aw tc num.fits den.fits
    (fun i hi => (nh i hi).trans (num.digits i hi)) (fun i hi => (dh i hi).trans (den.digits i hi)) clearState
  have entry := scan_entry live span width ab bb ub standard hp (boundedPath_final cfgRun)
  have entered : Occurs P (pc+6+13) remainderCore := sites.2.2.2
  obtain ⟨out,calculation,correct,finish,fr,finalHeap⟩ :=
    remainder_run P (pc+6) a b u w t x d L stop B state entered banks live positive fits sep cap entry
  have path : BoundedPath P ⟨pc+19,state⟩ ⟨pc+69,out⟩ (1+t*(20+32*w)) B := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using calculation
  refine ⟨out,?_,NaturalWord.of_value finish.remBinary correct,finalHeap,?_⟩
  · have full := boundedPath_trans prep (boundedPath_trans runClear (boundedPath_trans cfgRun path))
    exact boundedPath_mono full (by change 3+(1+6*w+(10+(1+t*(20+32*w)))) ≤ _; omega)
  · intro i hi apart
    exact (fr _ (by omega) (by change i ≠ 36; omega) (by change i ≠ 37;omega) apart).trans
      (preserve' _ hi apart)

end CRT.BitRAM
end

@[expose] public section
namespace CRT.BitRAM
open ANTLocal.IntRAM
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.TwoSquaresMachine.Multiplication
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final)
open ANT.Ch4.ExtendedEuclid (occurs_seq)
open CRT.BinaryMerge

theorem outside_word {m z : Memory} {base size a w x : ℕ}
    (word : NaturalWord m a w x)
    (frame : ∀ i, 128 ≤ i → (i < base ∨ base+size ≤ i) → z i=m i)
    (large : 128 ≤ a) (apart : a+w ≤ base ∨ base+size ≤ a) : NaturalWord z a w x := by
  apply word.transport
  intro i hi
  exact frame _ (by omega) (by omega)

theorem heap_after_word {m z : Memory} {stop a w x : ℕ}
    (word : NaturalWord z a w x) (frame : ∀ i, 128 ≤ i → (i < a ∨ a+w ≤ i) → z i=m i)
    (heap : BinaryHeap stop m) : BinaryHeap stop z := by
  intro i lo hi
  by_cases inside : a ≤ i ∧ i < a+w
  · have eq : i=a+(i-a) := by omega
    rw [eq]
    rcases word.binary (i-a) (by omega) with z|o
    · simp [z]
    · simp [o]
  · rw [frame _ (by omega) (by omega)]
    exact heap _ lo hi

structure TransferPorts where
  src : ℕ
  dest : ℕ
  size : ℕ

def transferMoves (p : TransferPorts) : List (ℕ×ℕ) :=
  [(cpFrom,p.src),(cpTo,p.dest),(cpLeft,p.size)]

def stagedTransfer (p : TransferPorts) (clear : Bool) : Block :=
  seq (controlTape (copyWrites (transferMoves p))) (transfer clear)

theorem stagedTransfer_run (P : Program) (pc src dst len B : ℕ) (p : TransferPorts) (m : Memory)
    (clear : Bool) (loc : Occurs P pc (stagedTransfer p clear))
    (sPort : 128 ≤ p.src) (dPort : 128 ≤ p.dest) (nPort : 128 ≤ p.size)
    (sh : m p.src=(src:ℤ)) (dh : m p.dest=(dst:ℤ)) (nh : m p.size=(len:ℤ))
    (sb : 259 ≤ src) (db : 259 ≤ dst) (a : src+len ≤ B) (b : dst+len ≤ B)
    (sep : dst ≤ src ∨ src+len ≤ dst) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+9,out⟩ (4+6*len) B ∧
      (∀ i < len, out (dst+i)=if clear then 0 else m (src+i)) ∧
      (∀ i, 128 ≤ i → (i < dst ∨ dst+len ≤ i) → out i=m i) := by
  have shape (q : ℕ×ℕ) (hq : q ∈ transferMoves p) : q.1 < 128 ∧ 128 ≤ q.2 := by
    simp only [transferMoves,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl
    · exact ⟨by change 121 < 128; decide,sPort⟩
    · exact ⟨by change 122 < 128; decide,dPort⟩
    · exact ⟨by change 123 < 128; decide,nPort⟩
  obtain ⟨init,copy⟩ := occurs_seq loc rfl
  obtain ⟨head,frame⟩ := snapshotCopies_run P pc 128 B (transferMoves p) m init shape safe
  let mid := snapshotMemory m (transferMoves p) m
  have a1 : mid cpFrom=(src:ℤ) := by simpa [mid,snapshotMemory,transferMoves] using sh
  have a2 : mid cpTo=(dst:ℤ) := by simpa [mid,snapshotMemory,transferMoves] using dh
  have a3 : mid cpLeft=(len:ℤ) := by simpa [mid,snapshotMemory,transferMoves] using nh
  obtain ⟨out,done,_,_,_,fields,save⟩ :=
    transfer_run P (pc+3) src dst len B mid clear copy sb db a b sep a1 a2 a3 (boundedPath_final head)
  have keep (i : ℕ) (hi : 128 ≤ i) : mid i=m i := snapshot_keep frame (fun q hq => (shape q hq).1) i hi
  have whole := boundedPath_trans head done
  refine ⟨out,?_,?_,?_⟩
  · simpa only [←Nat.add_assoc,Nat.reduceAdd,transferMoves,List.length_cons,List.length_nil] using whole
  · intro i hi
    rw [fields _ hi,keep _ (by omega)]
  · intro i hi apart
    exact (save i (by change i ≠ 121; omega) (by change i ≠ 122; omega)
      (by change i ≠ 123; omega) apart).trans (keep i hi)

structure AddPorts where
  left : ℕ
  right : ℕ
  dest : ℕ
  width : ℕ

def addMoves (p : AddPorts) : List (ℕ×ℕ) :=
  [(43,p.left),(44,p.right),(45,p.dest),(span,p.width)]

def stagedCombine (p : AddPorts) (sub : Bool) : Block :=
  seq (controlTape (copyWrites (addMoves p))) (combine sub 43 44 45)

theorem stagedCombine_run (P : Program) (pc a b d w x y B : ℕ) (p : AddPorts) (m : Memory)
    (sub : Bool) (loc : Occurs P pc (stagedCombine p sub))
    (aPort : 128 ≤ p.left) (bPort : 128 ≤ p.right) (dPort : 128 ≤ p.dest) (wPort : 128 ≤ p.width)
    (aPtr : m p.left=(a:ℤ)) (bPtr : m p.right=(b:ℤ)) (dPtr : m p.dest=(d:ℤ)) (wReg : m p.width=(w:ℤ))
    (aa : 259 ≤ a) (bb : 259 ≤ b) (dd : 259 ≤ d)
    (compatA : compatibleWords a d w) (compatB : compatibleWords b d w)
    (now : NaturalWord m a w x) (rhs : NaturalWord m b w y)
    (fits : if sub then y ≤ x else x+y < 2^w)
    (safe : StoreBound B m) (ra : a+w ≤ B) (rb : b+w ≤ B) (rd : d+w ≤ B) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+21,out⟩ (7+15*w) B ∧
      NaturalWord out d w (if sub then x-y else x+y) ∧
      (∀ i, 128 ≤ i → (i < d ∨ d+w ≤ i) → out i=m i) := by
  have shape (q : ℕ×ℕ) (hq : q ∈ addMoves p) : q.1 < 128 ∧ 128 ≤ q.2 := by
    simp only [addMoves,List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · exact ⟨by change 43 < 128; decide,aPort⟩
    · exact ⟨by change 44 < 128; decide,bPort⟩
    · exact ⟨by change 45 < 128; decide,dPort⟩
    · exact ⟨by change 5 < 128; decide,wPort⟩
  obtain ⟨settings,calcSite⟩ := occurs_seq loc rfl
  obtain ⟨head,frame⟩ := snapshotCopies_run P pc 128 B (addMoves p) m settings shape safe
  let mid := snapshotMemory m (addMoves p) m
  have a1 : mid 43=(a:ℤ) := by simpa [mid,snapshotMemory,addMoves] using aPtr
  have a2 : mid 44=(b:ℤ) := by simpa [mid,snapshotMemory,addMoves] using bPtr
  have a3 : mid 45=(d:ℤ) := by simpa [mid,snapshotMemory,addMoves] using dPtr
  have a4 : mid span=(w:ℤ) := by simpa [mid,snapshotMemory,addMoves] using wReg
  have keep (i : ℕ) (hi : 128 ≤ i) : mid i=m i := snapshot_keep frame (fun q hq => (shape q hq).1) i hi
  obtain ⟨out,body,word,save⟩ :=
    combine_naturals_run sub P (pc+4) 43 44 45 a b d w x y B mid calcSite
      (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
      a1 a2 a3 a4 compatA compatB (now.transport fun _ _ => keep _ (by omega))
      (rhs.transport fun _ _ => keep _ (by omega)) fits (boundedPath_final head) ra rb rd
  have whole := boundedPath_trans head body
  refine ⟨out,?_,word,?_⟩
  · simpa only [←Nat.add_assoc,Nat.reduceAdd,addMoves,List.length_cons,List.length_nil] using whole
  · intro i hi off
    have untouched : ¬combineWorkRegister i := by simp only [combineWorkRegister,lane,ptr,xDigit,yDigit,value,carry]; omega
    exact (save _ untouched off).trans (keep _ hi)

end CRT.BitRAM
end

@[expose] public section
namespace CRT.BinaryMerge
open ANTLocal.IntRAM

/-- The extra reduction on the difference before multiplication is
computationally redundant, so the exact loop can do one less division. -/
theorem correction_raw (n m a b : ℕ) :
    correction n m a b = ((b+m-a%m)*(ANT.Ch4.inverseMod m (n%m)).toNat)%m := by
  let diff := b+m-a%m
  let iv := (ANT.Ch4.inverseMod m (n%m)).toNat
  change (diff%m*iv)%m=(diff*iv)%m
  calc
    _ = ((diff%m)%m*(iv%m))%m := Nat.mul_mod (diff%m) iv m
    _ = ((diff%m)*(iv%m))%m := by rw [Nat.mod_mod]
    _ = _ := (Nat.mul_mod diff iv m).symm

theorem raw_correction_fits (n m a b : ℕ) (hm : 1 < m) (hb : b < m) :
    b+m < 2^(m.size+1) ∧
    a%m ≤ b+m ∧
    b+m-a%m < 2^(m.size+1) ∧
    (b+m-a%m)*(ANT.Ch4.inverseMod m (n%m)).toNat < 2^(2*m.size+1) := by
  let diff := b+m-a%m
  let iv := (ANT.Ch4.inverseMod m (n%m)).toNat
  have old := correction_operands_fit n m a b hm hb
  have ivlt : iv < m := old.2.2.1
  have nw := Nat.lt_size_self m
  refine ⟨?_,old.1,old.2.1,?_⟩
  · rw [pow_succ]; omega
  · have le' : diff*iv ≤ (2*m)*m := Nat.mul_le_mul (by dsimp [diff]; omega) ivlt.le
    have sq : m*m < 2^m.size*2^m.size := by gcongr
    exact le'.trans_lt (calc
      _ = 2*(m*m) := by ring
      _ < 2*(2^m.size*2^m.size) := Nat.mul_lt_mul_of_pos_left sq (by decide)
      _ = _ := by rw [pow_succ,show 2*m.size=m.size+m.size by omega,pow_add]; ring)

theorem correction_width_fits (n m a b : ℕ) (hm : 0 < m) :
    correction n m a b < 2^m.size :=
  (correction_lt n m a b hm).trans (Nat.lt_size_self _)

theorem merged_output_fits (s r : Row) (hs : s.2 < s.1) (hr : ValidRow r)
    (hc : s.1.Coprime r.1) (n w : ℕ) (cap : s.1*r.1 ≤ n) (width : n.size ≤ w) :
    s.1*r.1 < 2^w ∧ s.2+s.1*correction s.1 r.1 s.2 r.2 < 2^w := by
  have upper := cap.trans_lt (Nat.size_le.mp width)
  have merged := (merge_spec s r hs hr hc).1
  rw [merge_correction s r hr] at merged
  exact ⟨upper,merged.trans upper⟩

end CRT.BinaryMerge
end

@[expose] public section
namespace CRT.BitRAM
open ANTLocal.IntRAM
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (InverseWord boundedPath_final)
open ANT.Ch4.ExtendedEuclid (occurs_seq)
open CRT.BinaryMerge

abbrev layoutWidth := 203
abbrev layoutEnvelope := 204
abbrev layoutHeapEnd := 205
abbrev layoutSourceSize := 209

structure CalibratedControls (m : Memory) (S : ℕ) : Prop where
  width : m layoutWidth=(widthFor S:ℤ)
  scan : m layoutEnvelope=(scanEnvelope S:ℤ)
  limit : m layoutHeapEnd=(heapEnd S:ℤ)
  sourceSize : m layoutSourceSize=(S:ℤ)
  bankAddr : ∀ j, j < 14 → m (220+j)=(bank S j:ℤ)
  modulusAlias : m 210=(bank S 2:ℤ)
  residueAlias : m 211=(bank S 3:ℤ)
  zero : m regZero=0
  one : m regOne=1
  seed : m regSeed=260

theorem CalibratedControls.transport {m out : Memory} {S : ℕ} (c : CalibratedControls m S)
    (frame : ∀ j, 128 ≤ j → j < 259 → out j=m j) : CalibratedControls out S :=
  ⟨(frame _ (by decide) (by decide)).trans c.width,
   (frame _ (by decide) (by decide)).trans c.scan,
   (frame _ (by decide) (by decide)).trans c.limit,
   (frame _ (by decide) (by decide)).trans c.sourceSize,
   fun j hi => (frame _ (by omega) (by omega)).trans (c.bankAddr j hi),
   (frame _ (by decide) (by decide)).trans c.modulusAlias,
   (frame _ (by decide) (by decide)).trans c.residueAlias,
   (frame _ (by decide) (by decide)).trans c.zero,
   (frame _ (by decide) (by decide)).trans c.one,
   (frame _ (by decide) (by decide)).trans c.seed⟩

theorem fitBank {S i w : ℕ} (ind : i < 14) (len : w ≤ widthFor S) :
    bank S i+w ≤ outerBound S := by
  have a := bank_in_heap S i (by omega)
  have b := heap_before_raw S
  have c := inputs_in_bound S
  omega

theorem interval_bank_frame {m out : Memory} {S i j u v x : ℕ}
    (word : NaturalWord m (bank S j) v x) (diff : i ≠ j)
    (su : u ≤ widthFor S) (sv : v ≤ widthFor S)
    (keep : ∀ k, 128 ≤ k → (k < bank S i ∨ bank S i+u ≤ k) → out k=m k) :
    NaturalWord out (bank S j) v x := by
  apply outside_word word keep (by unfold bank; omega)
  rcases lt_or_gt_of_ne diff with d|d
  · have := banks_apart S i j d
    exact .inr (by omega)
  · have := banks_apart S j i d
    exact .inl (by omega)

def mergeNPorts : MultiplyPorts := ⟨222,220,231,233,212,203⟩
def mergeAPorts : MultiplyPorts := ⟨230,220,232,221,212,203⟩
def finalNPorts : TransferPorts := ⟨231,220,203⟩
def finalAPorts : TransferPorts := ⟨232,221,203⟩

def commitMerge : Block :=
  seq (configuredMultiplyAdd mergeNPorts) (seq (configuredMultiplyAdd mergeAPorts)
    (seq (stagedTransfer finalNPorts false) (stagedTransfer finalAPorts false)))

theorem commitMerge_length : commitMerge.length=154 := rfl

theorem bank_lower (S i : ℕ) : 259 ≤ bank S i := by unfold bank; omega

theorem slot_gap {S i j w u : ℕ} (apart : i ≠ j)
    (wi : w ≤ widthFor S) (wj : u ≤ widthFor S) :
    bank S i+w ≤ bank S j ∨ bank S j+u ≤ bank S i := by
  have h := lt_or_gt_of_ne apart
  rcases h with lt|gt
  · exact .inl ((Nat.add_le_add_left wi _).trans (banks_apart S i j lt))
  · exact .inr ((Nat.add_le_add_left wj _).trans (banks_apart S j i gt))

theorem slot_multiply {S q b a d t w : ℕ} (hq : q < 14) (hb : b < 14)
    (ha : a < 14) (hd : d < 14) (qa : q ≠ a) (ba : b ≠ a) (da : d ≠ a)
    (wt : t ≤ widthFor S) (ww : w ≤ widthFor S) :
    MulAddGeometry (bank S q) (bank S b) (bank S a) (bank S d) t w (outerBound S) :=
  ⟨⟨bank_lower _ _,bank_lower _ _,bank_lower _ _,fitBank hq wt,fitBank hb ww,fitBank ha ww,
      slot_gap qa wt ww,slot_gap ba ww ww⟩,bank_lower _ _,fitBank hd ww,slot_gap da ww ww⟩

theorem invWord_of_Natural {m : Memory} {r a w x : ℕ} (reg : m r=(a:ℤ))
    (word : NaturalWord m a w x) : InverseWord m r a w (x:ℤ) :=
  ⟨reg,word.binary,word.value⟩

open ANTLocal.RandomIntRAM (deterministicCode)

private theorem commitSites {P : Program} {pc : ℕ} (loc : Occurs P pc commitMerge) :
    Occurs P pc (configuredMultiplyAdd mergeNPorts) ∧
    Occurs P (pc+68) (configuredMultiplyAdd mergeAPorts) ∧
    Occurs P (pc+136) (stagedTransfer finalNPorts false) ∧
    Occurs P (pc+145) (stagedTransfer finalAPorts false) := by
  obtain ⟨first,tape⟩ := occurs_seq loc rfl
  obtain ⟨second,tape⟩ := occurs_seq tape rfl
  obtain ⟨third,last⟩ := occurs_seq tape rfl
  exact ⟨first,second,third,last⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
theorem commitMerge_run (P : Program) (pc S n a m c h : ℕ) (mem : Memory)
    (loc : Occurs P pc commitMerge) (ct : CalibratedControls mem S)
    (slice : mem 212=(h:ℤ)) (short : h ≤ widthFor S)
    (nWord : NaturalWord mem (bank S 0) (widthFor S) n)
    (aWord : NaturalWord mem (bank S 1) (widthFor S) a)
    (mWord : NaturalWord mem (bank S 2) h m)
    (cWord : NaturalWord mem (bank S 10) h c)
    (zWord : NaturalWord mem (bank S 13) (widthFor S) 0)
    (fn : n*m < 2^widthFor S) (fa : a+n*c < 2^widthFor S)
    (heap : BinaryHeap (heapEnd S) mem) (safe : StoreBound (outerBound S) mem) :
    ∃ out, BoundedPath P ⟨pc,mem⟩ ⟨pc+154,out⟩
      (44+52*widthFor S+2*h*(12+23*widthFor S)) (outerBound S) ∧
      NaturalWord out (bank S 0) (widthFor S) (n*m) ∧
      NaturalWord out (bank S 1) (widthFor S) (a+n*c) ∧
      BinaryHeap (heapEnd S) out ∧
      (∀ i, 128 ≤ i → (i < bank S 0 ∨ bank S 13 ≤ i) → out i=mem i) := by
  let W := widthFor S
  let B := outerBound S
  let p := bank S
  have sites := commitSites loc
  have b0 := bank_lower S 0
  have ptr (i : ℕ) (hi : i < 14) : mem (220+i)=(p i:ℤ) := ct.bankAddr i hi
  have w0 : mem 203=(W:ℤ) := ct.width
  have npre : 0+m*n < 2^W := by simpa [mul_comm] using fn
  have ng : MulAddGeometry (p 2) (p 0) (p 11) (p 13) h W B :=
    slot_multiply (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) short le_rfl
  obtain ⟨u,runN,product,frameU⟩ :=
    configuredMultiplyAdd_run P pc (p 2) (p 0) (p 11) (p 13) h W m n 0 B mem mergeNPorts sites.1
      (by constructor <;> decide) (by decide) ng (ptr 2 (by decide))
      (invWord_of_Natural (ptr 0 (by decide)) nWord) (ptr 11 (by decide))
      (invWord_of_Natural (ptr 13 (by decide)) zWord) w0 slice mWord.digits mWord.fits npre safe
  have uN : NaturalWord u (p 11) W (n*m) := by
    apply NaturalWord.of_value product.bits
    simpa [mul_comm] using product.value_eq
  have uKeep (i : ℕ) (hi : 128 ≤ i) (lo : i < 259) : u i=mem i :=
    frameU i hi (.inl (by have := bank_lower S 11; dsimp only [p]; omega))
  have uHeap := heap_after_word uN frameU heap
  have uCtrl := ct.transport uKeep
  have uPtr (i : ℕ) (hi : i < 14) : u (220+i)=(p i:ℤ) := uCtrl.bankAddr i hi
  have uH : u 212=(h:ℤ) := (uKeep _ (by decide) (by decide)).trans slice
  have uNW : NaturalWord u (p 0) W n :=
    interval_bank_frame nWord (by decide : 11 ≠ 0) le_rfl le_rfl frameU
  have uAW : NaturalWord u (p 1) W a :=
    interval_bank_frame aWord (by decide : 11 ≠ 1) le_rfl le_rfl frameU
  have uCW : NaturalWord u (p 10) h c :=
    interval_bank_frame cWord (by decide : 11 ≠ 10) le_rfl short frameU
  have ag : MulAddGeometry (p 10) (p 0) (p 12) (p 1) h W B :=
    slot_multiply (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) short le_rfl
  have apre : a+c*n < 2^W := by simpa [mul_comm] using fa
  obtain ⟨v,runA,reconstructed,frameV⟩ :=
    configuredMultiplyAdd_run P (pc+68) (p 10) (p 0) (p 12) (p 1) h W c n a B u mergeAPorts sites.2.1
      (by constructor <;> decide) (by decide) ag (uPtr 10 (by decide))
      (invWord_of_Natural (uPtr 0 (by decide)) uNW) (uPtr 12 (by decide))
      (invWord_of_Natural (uPtr 1 (by decide)) uAW) uCtrl.width uH
      uCW.digits uCW.fits apre (boundedPath_final runN)
  have vA : NaturalWord v (p 12) W (a+n*c) := by
    apply NaturalWord.of_value reconstructed.bits
    simpa [mul_comm] using reconstructed.value_eq
  have vN : NaturalWord v (p 11) W (n*m) :=
    interval_bank_frame uN (by decide : 12 ≠ 11) le_rfl le_rfl frameV
  have vKeep (i : ℕ) (hi : 128 ≤ i) (lo : i < 259) : v i=u i :=
    frameV i hi (.inl (by have := bank_lower S 12; dsimp only [p]; omega))
  have vHeap := heap_after_word vA frameV uHeap
  have vCtrl := uCtrl.transport vKeep
  have vPtr (i : ℕ) (hi : i < 14) : v (220+i)=(p i:ℤ) := vCtrl.bankAddr i hi
  have p02 : p 0 ≤ p 11 := by have := banks_apart S 0 11 (by decide); dsimp only [p,W] at *; omega
  obtain ⟨w,copyN,nextProduct,frameW⟩ :=
    stagedTransfer_run P (pc+136) (p 11) (p 0) W B finalNPorts v false sites.2.2.1
      (by decide) (by decide) (by decide) (vPtr 11 (by decide)) (vPtr 0 (by decide))
      vCtrl.width (bank_lower _ _) (bank_lower _ _) (fitBank (by decide) le_rfl) (fitBank (by decide) le_rfl)
      (.inl p02) (boundedPath_final runA)
  have wN : NaturalWord w (p 0) W (n*m) :=
    vN.transport (by intro i hi; simpa using nextProduct i hi)
  have wA : NaturalWord w (p 12) W (a+n*c) :=
    interval_bank_frame vA (by decide : 0 ≠ 12) le_rfl le_rfl frameW
  have wKeep (i : ℕ) (hi : 128 ≤ i) (lo : i < 259) : w i=v i :=
    frameW i hi (.inl (by dsimp only [p] at b0 ⊢; omega))
  have wHeap := heap_after_word wN frameW vHeap
  have wCtrl := vCtrl.transport wKeep
  have wPtr (i : ℕ) (hi : i < 14) : w (220+i)=(p i:ℤ) := wCtrl.bankAddr i hi
  have p12 : p 1 ≤ p 12 := by have := banks_apart S 1 12 (by decide); dsimp only [p,W] at *; omega
  obtain ⟨out,copyA,nextResult,frameOut⟩ :=
    stagedTransfer_run P (pc+145) (p 12) (p 1) W B finalAPorts w false sites.2.2.2
      (by decide) (by decide) (by decide) (wPtr 12 (by decide)) (wPtr 1 (by decide))
      wCtrl.width (bank_lower _ _) (bank_lower _ _) (fitBank (by decide) le_rfl) (fitBank (by decide) le_rfl)
      (.inl p12) (boundedPath_final copyN)
  have outA : NaturalWord out (p 1) W (a+n*c) :=
    wA.transport (by intro i hi; simpa using nextResult i hi)
  have outN : NaturalWord out (p 0) W (n*m) :=
    interval_bank_frame wN (by decide : 1 ≠ 0) le_rfl le_rfl frameOut
  have outside (j i : ℕ) (jlt : j < 13) (out : i < p 0 ∨ p 13 ≤ i) :
      i < p j ∨ p j+W ≤ i := by
    rcases out with before|after
    · left
      by_cases h : j=0
      · simpa [h] using before
      · have gap : p 0+W ≤ p j := banks_apart S 0 j (by omega)
        omega
    · right
      have gap : p j+W ≤ p 13 := banks_apart S j 13 jlt
      omega
  refine ⟨out,?_,outN,outA,heap_after_word outA frameOut wHeap,?_⟩
  · have whole := boundedPath_trans runN (boundedPath_trans runA (boundedPath_trans copyN copyA))
    have clock : (18+20*W+h*(12+23*W))+((18+20*W+h*(12+23*W))+((4+6*W)+(4+6*W))) =
        44+52*W+2*h*(12+23*W) := by ring
    simpa only [clock,Nat.reduceAdd] using whole
  · intro i hi exterior
    exact (frameOut i hi (outside 1 i (by decide) exterior)).trans
      ((frameW i hi (outside 0 i (by decide) exterior)).trans
        ((frameV i hi (outside 12 i (by decide) exterior)).trans (frameU i hi (outside 11 i (by decide) exterior))))

end CRT.BitRAM
end

@[expose] public section
namespace CRT.SerialIO

open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final registerWrite_path)
open ANT.Ch4.TwoSquaresMachine.Assembly (reg imm ind)

def payload (xs : List ℤ) : List ℤ := xs.flatMap serializeInteger

/-- Scan cursor points at the width, so the skipped first sign at `start`
does not need to survive allocation of the first two scratch registers. -/
def EncodedSuffix (m : Memory) (start : ℕ) (xs : List ℤ) : Prop :=
  ∀ j, 1 ≤ j → j < (payload xs).length → m (start+j) = (payload xs).getD j 0

def scanCode (entry : ℕ) : Program :=
  [.branch .eq (reg 0) (imm 0) (entry+5),
   .arithmetic .add (reg 1) (ind 1) (.direct 1),
   .arithmetic .add (reg 1) (imm 2) (.direct 1),
   .arithmetic .add (reg 0) (imm (-1)) (.direct 0),
   .branch .eq (imm 0) (imm 0) entry]

def ScanLocated (P : Program) (entry : ℕ) : Prop :=
  ∀ j : Fin 5, P.getD (entry+j.val) .halt = (scanCode entry).getD j.val .halt

theorem sizeByte {m : Memory} {start : ℕ} {x : ℤ} {xs : List ℤ}
    (tag : EncodedSuffix m start (x::xs)) :
    m (start+1) = ((binaryDigits x.natAbs).length:ℤ) := by
  simpa [payload,serializeInteger,List.getD] using tag 1 (by decide)
    (by simp [payload,serializeInteger])

theorem encodedSuffix_tail {m : Memory} {start : ℕ} {x : ℤ} {xs : List ℤ}
    (tag : EncodedSuffix m start (x::xs)) :
    EncodedSuffix m (start+(serializeInteger x).length) xs := by
  intro j jPos jBound
  let a := serializeInteger x
  have total : a.length+j < (payload (x::xs)).length := by
    simp only [payload,List.flatMap_cons,List.length_append]
    exact Nat.add_lt_add_left jBound _
  have read := tag (a.length+j) (by omega) total
  change m (start+(a.length+j)) = (a ++ payload xs).getD (a.length+j) 0 at read
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right a.length j),
    Nat.add_sub_cancel_left] at read
  simpa only [Nat.add_assoc,List.getD_eq_getElem?_getD] using read

private theorem scanContinue {P : Program} {entry remaining : ℕ} {m : Memory} {B : ℕ}
    (atHead : ScanLocated P entry) (reg0 : m 0 = (remaining+1:ℕ)) (safe : StoreBound B m) :
    BoundedPath P ⟨entry,m⟩ ⟨entry+1,m⟩ 1 B :=
  unchangedStep (by
    have get0 : P.getD entry .halt = .branch .eq (reg 0) (imm 0) (entry+5) := by
      have h := atHead ⟨0,by decide⟩
      change P.getD (entry+0) .halt = .branch .eq (reg 0) (imm 0) (entry+5) at h
      exact h
    unfold step
    rw [get0]
    simp [ANTLocal.IntRAM.read,comparison,reg0,Int.natCast_add]
    omega) safe

private theorem scan_cycle (P : Program) (entry start B : ℕ) (m : Memory) (x : ℤ) (xs : List ℤ)
    (atHead : ScanLocated P entry) (front : 1 ≤ start)
    (ptr : m 1 = (start+1:ℕ)) (count : m 0 = (xs.length+1:ℕ))
    (tag : EncodedSuffix m start (x::xs)) (cap : start+1+(payload (x::xs)).length≤B)
    (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨entry,m⟩ ⟨entry,out⟩ 5 B ∧
      out 0 = (xs.length:ℤ) ∧ out 1 = ((start+(serializeInteger x).length+1:ℕ):ℤ) ∧
      ∀ j, 2 ≤ j → out j = m j := by
  let w := (binaryDigits x.natAbs).length
  let c := start+1+w
  let d := c+2
  let m1 := Function.update m 1 (c:ℤ)
  let m2 := Function.update m1 1 (d:ℤ)
  let out := Function.update m2 0 (xs.length:ℤ)
  have hLen : (serializeInteger x).length=w+2 := by simp [w,serializeInteger]
  have wBound : w+2≤(payload (x::xs)).length := by
    simp only [payload,List.flatMap_cons,List.length_append,hLen]
    omega
  have idx1 : c≤B := by dsimp [c]; omega
  have idx2 : d≤B := by dsimp [d,c]; omega
  have countB : xs.length≤B := by
    have z := safe 0
    rw [count,Int.natAbs_natCast] at z
    omega
  have step0 := scanContinue atHead count safe
  have get1 : P.getD (entry+1) .halt = .arithmetic .add (reg 1) (ind 1) (.direct 1) :=
    atHead ⟨1,by decide⟩
  have step1 : BoundedPath P ⟨entry+1,m⟩ ⟨entry+(1+1),m1⟩ 1 B := by
    rw [←Nat.add_assoc]
    apply registerWrite_path get1 (x:= (start+1:ℕ)) (y:=(w:ℤ))
    · simpa [ANTLocal.IntRAM.read] using congrArg some ptr
    · have wv := sizeByte tag
      rw [ANTLocal.IntRAM.read,ptr,if_pos (Int.natCast_nonneg _),Int.toNat_natCast,wv]
    · simp [arithmetic,c,Nat.cast_add]
    · rfl
    · exact safe
    · simpa only [Int.natAbs_natCast] using idx1
  have get2 : P.getD (entry+2) .halt = .arithmetic .add (reg 1) (imm 2) (.direct 1) :=
    atHead ⟨2,by decide⟩
  have step2 : BoundedPath P ⟨entry+2,m1⟩ ⟨entry+3,m2⟩ 1 B := by
    apply registerWrite_path get2 (x:=(c:ℤ)) (y:=2)
    · simp [ANTLocal.IntRAM.read,m1]
    · rfl
    · simp [arithmetic,d,Nat.cast_add]
    · rfl
    · exact boundedPath_final step1
    · simpa only [Int.natAbs_natCast] using idx2
  have get3 : P.getD (entry+3) .halt = .arithmetic .add (reg 0) (imm (-1)) (.direct 0) :=
    atHead ⟨3,by decide⟩
  have step3 : BoundedPath P ⟨entry+3,m2⟩ ⟨entry+4,out⟩ 1 B := by
    apply registerWrite_path get3 (x:=(xs.length+1:ℕ)) (y:=-1)
    · simp [ANTLocal.IntRAM.read,m2,m1,count]
    · rfl
    · simp [arithmetic,Nat.cast_add]
    · rfl
    · exact boundedPath_final step2
    · simpa only [Int.natAbs_natCast] using countB
  have get4 : P.getD (entry+4) .halt = .branch .eq (imm 0) (imm 0) entry :=
    atHead ⟨4,by decide⟩
  have step4 : BoundedPath P ⟨entry+4,out⟩ ⟨entry,out⟩ 1 B :=
    unchangedStep (by unfold step; rw [get4]; rfl) (boundedPath_final step3)
  refine ⟨out,boundedPath_trans (boundedPath_trans (boundedPath_trans (boundedPath_trans step0 step1)
    step2) step3) step4,by simp [out],?_,?_⟩
  · have q : d=start+(serializeInteger x).length+1 := by rw [hLen]; dsimp [d,c];omega
    simp [out,m2,q]
  · intro j hj
    simp [out,m2,m1,Function.update_of_ne (by omega : j≠0),Function.update_of_ne (by omega : j≠1)]

set_option maxHeartbeats 1600000 in
theorem scan_run (P : Program) (entry start B : ℕ) (m : Memory) (xs : List ℤ)
    (atHead : ScanLocated P entry) (front : 1 ≤ start)
    (ptr : m 1 = (start+1:ℕ)) (count : m 0 = (xs.length:ℤ))
    (tag : EncodedSuffix m start xs) (cap : start+1+(payload xs).length≤B)
    (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨entry,m⟩ ⟨entry+5,out⟩ (5*xs.length+1) B ∧
      out 0=0 ∧ out 1=((start+1+(payload xs).length:ℕ):ℤ) ∧
      ∀ j, 2≤j → out j=m j := by
  induction xs generalizing m start with
  | nil =>
    have get0 : P.getD entry .halt = .branch .eq (reg 0) (imm 0) (entry+5) := by
      have h := atHead ⟨0,by decide⟩
      change P.getD (entry+0) .halt = .branch .eq (reg 0) (imm 0) (entry+5) at h
      exact h
    have finish : step P ⟨entry,m⟩ = some ⟨entry+5,m⟩ := by
      unfold step
      rw [get0]
      simp [ANTLocal.IntRAM.read,comparison,count]
    exact ⟨m,unchangedStep finish safe,by simpa using count,by simpa [payload] using ptr,fun _ _ => rfl⟩
  | cons x xs ih =>
    have ct : m 0 = ((xs.length+1:ℕ):ℤ) := count
    obtain ⟨y,head,ct',ptr',keep⟩ := scan_cycle P entry start B m x xs atHead front ptr ct tag cap safe
    let cut := (serializeInteger x).length
    have len : (payload (x::xs)).length = cut+(payload xs).length := by
      simp [payload,cut]
    have tail : EncodedSuffix y (start+cut) xs := by
      intro j jLo jHi
      rw [keep _ (by omega)]
      exact encodedSuffix_tail tag j jLo jHi
    obtain ⟨out,more,countOut,ptrOut,last⟩ :=
      ih (start+cut) y (by omega) ptr' ct' tail (by omega) (boundedPath_final head)
    refine ⟨out,?_,countOut,?_,fun j hj => (last j hj).trans (keep j hj)⟩
    · have total := boundedPath_trans head more
      exact boundedPath_mono total (by simp only [List.length_cons]; omega)
    · rw [ptrOut,len]
      congr 1
      omega

end CRT.SerialIO
end

@[expose] public section
namespace CRT.SerialIO

open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final registerWrite_path)
open ANT.Ch4.TwoSquaresMachine.Assembly (reg imm ind)

abbrev copyCode := ANT.Ch4.TwoSquaresMachine.InputRelocation.instructions

def CopyLocated (P : Program) (entry : ℕ) : Prop :=
  ∀ j : Fin 5, P.getD (entry+j.val) .halt = (copyCode entry).getD j.val .halt

structure BackCopyFrame (orig : Memory) (last shift now : ℕ) (m : Memory) : Prop where
  src : m 1=(now:ℤ)
  dest : m 0=((now+shift:ℕ):ℤ)
  pending : ∀ j, 2 ≤ j → j ≤ now → m j=orig j
  copied : ∀ j, now < j → j ≤ last → m (j+shift)=orig j
  kept : ∀ i, 2 ≤ i → (i < 2+shift ∨ last+shift < i) → m i=orig i

private theorem copy_cycle (P : Program) (entry last shift now B : ℕ) (orig m : Memory)
    (loc : CopyLocated P entry) (active : 2 ≤ now) (le : now ≤ last) (positive : 0 < shift)
    (cap : last+shift ≤ B) (frame : BackCopyFrame orig last shift now m) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨entry,m⟩ ⟨entry,out⟩ 5 B ∧ BackCopyFrame orig last shift (now-1) out := by
  let target := now+shift
  let s := Function.update m target (orig now)
  let t := Function.update s 0 ((now-1+shift:ℕ):ℤ)
  let out := Function.update t 1 ((now-1:ℕ):ℤ)
  have get0 : P.getD entry .halt = .branch .lt (reg 1) (imm 2) (entry+5) := by
    have h := loc ⟨0,by decide⟩
    change P.getD (entry+0) .halt = .branch .lt (reg 1) (imm 2) (entry+5) at h
    exact h
  have b0 : BoundedPath P ⟨entry,m⟩ ⟨entry+1,m⟩ 1 B :=
    unchangedStep (by
      unfold step
      rw [get0]
      have lo : ¬(now:ℤ) < 2 := by omega
      simp [ANTLocal.IntRAM.read,comparison,frame.src,lo] <;> omega) safe
  have get1 : P.getD (entry+1) .halt = .arithmetic .add (ind 1) (imm 0) (.indirect 0) :=
    loc ⟨1,by decide⟩
  have old := frame.pending now active le_rfl
  have b1 : BoundedPath P ⟨entry+1,m⟩ ⟨entry+(1+1),s⟩ 1 B := by
    rw [←Nat.add_assoc]
    apply registerWrite_path get1 (x:=orig now) (y:=0)
    · simp [ANTLocal.IntRAM.read,frame.src,old]
    · rfl
    · simp [arithmetic]
    · rw [address,frame.dest,if_pos (Int.natCast_nonneg _),Int.toNat_natCast]
    · exact safe
    · rw [←old]
      exact safe now
  have get2 : P.getD (entry+2) .halt = .arithmetic .add (reg 0) (imm (-1)) (.direct 0) :=
    loc ⟨2,by decide⟩
  have stale0 : s 0=((now+shift:ℕ):ℤ) :=
    (Function.update_of_ne (by dsimp [target]; omega : 0 ≠ target) _ _).trans frame.dest
  have b2 : BoundedPath P ⟨entry+2,s⟩ ⟨entry+3,t⟩ 1 B := by
    apply registerWrite_path get2 (x:=(now+shift:ℕ)) (y:=-1)
    · exact congrArg some stale0
    · rfl
    · simp [arithmetic,Nat.cast_add,Int.natCast_sub (show 1 ≤ now by omega)] <;> omega
    · rfl
    · exact boundedPath_final b1
    · rw [Int.natAbs_natCast]
      omega
  have get3 : P.getD (entry+3) .halt = .arithmetic .add (reg 1) (imm (-1)) (.direct 1) :=
    loc ⟨3,by decide⟩
  have stale1 : t 1=(now:ℤ) := by
    simp [t,s,Function.update_of_ne (show 1≠target by dsimp [target];omega),frame.src]
  have b3 : BoundedPath P ⟨entry+3,t⟩ ⟨entry+4,out⟩ 1 B := by
    apply registerWrite_path get3 (x:=(now:ℤ)) (y:=-1)
    · exact congrArg some stale1
    · rfl
    · simp [arithmetic,Int.natCast_sub (show 1 ≤ now by omega)] <;> omega
    · rfl
    · exact boundedPath_final b2
    · rw [Int.natAbs_natCast]
      omega
  have get4 : P.getD (entry+4) .halt = .branch .eq (imm 0) (imm 0) entry :=
    loc ⟨4,by decide⟩
  have b4 : BoundedPath P ⟨entry+4,out⟩ ⟨entry,out⟩ 1 B :=
    unchangedStep (by unfold step;rw [get4];rfl) (boundedPath_final b3)
  have unchanged (j : ℕ) (lo : 2 ≤ j) (other : j≠target) : out j=m j := by
    simp [out,t,s,Function.update_of_ne (by omega : j≠1),
      Function.update_of_ne (by omega : j≠0),Function.update_of_ne other]
  refine ⟨out,boundedPath_trans (boundedPath_trans (boundedPath_trans (boundedPath_trans b0 b1)
    b2) b3) b4,⟨by simp [out],by simp [out,t],?_,?_,?_⟩⟩
  · intro j hj jn
    exact (unchanged _ hj (by dsimp [target];omega)).trans (frame.pending _ hj (by omega))
  · intro j hj hlast
    by_cases this : j=now
    · subst j
      have targetLo : 2 ≤ target := by dsimp [target];omega
      change out target=orig now
      simp [out,t,s,Function.update_of_ne (by omega : target≠0),
        Function.update_of_ne (by omega : target≠1)]
    · exact (unchanged _ (by omega) (by dsimp [target];omega)).trans
        (frame.copied _ (by omega) hlast)
  · intro i lo disjoint
    have other : i≠target := by
      dsimp [target]
      rcases disjoint with h|h <;> omega
    exact (unchanged _ lo other).trans (frame.kept _ lo disjoint)

set_option maxHeartbeats 1600000 in
theorem copy_run (P : Program) (entry last shift B : ℕ) (m : Memory)
    (loc : CopyLocated P entry) (hasLast : 1 ≤ last) (positive : 0 < shift)
    (cap : last+shift ≤ B) (src : m 1=(last:ℤ)) (dest : m 0=((last+shift:ℕ):ℤ))
    (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨entry,m⟩ ⟨entry+5,out⟩ (5*(last-1)+1) B ∧
      out 1=1 ∧ out 0=((1+shift:ℕ):ℤ) ∧
      (∀ j, 2 ≤ j → j ≤ last → out (j+shift)=m j) ∧
      (∀ i, 2 ≤ i → (i < 2+shift ∨ last+shift < i) → out i=m i) := by
  have go (i : ℕ) (hi : 1 ≤ i) (le : i ≤ last) (s : Memory)
      (frame : BackCopyFrame m last shift i s) (sSafe : StoreBound B s) :
      ∃ out, BoundedPath P ⟨entry,s⟩ ⟨entry+5,out⟩ (5*(i-1)+1) B ∧
        BackCopyFrame m last shift 1 out := by
    induction i using Nat.strong_induction_on generalizing s with
    | h i IH =>
      by_cases done : i=1
      · subst i
        have get0 : P.getD entry .halt = .branch .lt (reg 1) (imm 2) (entry+5) := by
          have h := loc ⟨0,by decide⟩
          change P.getD (entry+0) .halt = .branch .lt (reg 1) (imm 2) (entry+5) at h
          exact h
        have close : step P ⟨entry,s⟩=some ⟨entry+5,s⟩ := by
          unfold step
          rw [get0]
          simp [ANTLocal.IntRAM.read,comparison,frame.src]
        exact ⟨s,unchangedStep close sSafe,frame⟩
      · obtain ⟨t,one,next⟩ := copy_cycle P entry last shift i B m s loc (by omega)
          le positive cap frame sSafe
        obtain ⟨out,many,mem⟩ := IH (i-1) (by omega) (by omega) (by omega) t next
          (boundedPath_final one)
        refine ⟨out,boundedPath_mono (boundedPath_trans one many) (by omega),mem⟩
  have init : BackCopyFrame m last shift last m :=
    ⟨src,dest,fun _ _ _ => rfl,fun _ lt le => by omega,fun _ _ _ => rfl⟩
  obtain ⟨out,path,state⟩ := go last hasLast le_rfl m init safe
  exact ⟨out,path,state.src,state.dest,fun j hj => state.copied j (by omega),state.kept⟩

end CRT.SerialIO
end

@[expose] public section
namespace CRT.SerialIO

open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final registerWrite_path)
open ANT.Ch4.TwoSquaresMachine.Assembly (reg imm ind)

def serialOffset (n : ℕ) : ℕ := 256+16384*(n+1)

abbrev sourceCursor := 200
abbrev sourceEnd := 201

theorem payload_len_at_least (xs : List ℤ) : xs.length ≤ (payload xs).length := by
  induction xs with
  | nil => simp [payload]
  | cons x xs ih =>
    simp only [payload,List.length_cons,List.flatMap_cons,List.length_append] at *
    have : 1 ≤ (serializeInteger x).length := by simp [serializeInteger]
    omega

private theorem piece_length_le_payload {x : ℤ} {xs : List ℤ} (member : x ∈ xs) :
    (serializeInteger x).length ≤ (payload xs).length := by
  induction xs with
  | nil => simp at member
  | cons a rest ih =>
    simp only [List.mem_cons] at member
    rcases member with rfl|h
    · simp only [payload,List.flatMap_cons,List.length_append]
      omega
    · simp only [payload,List.flatMap_cons,List.length_append]
      exact Nat.le_add_left_of_le (ih h)

theorem canonicalStoreBound (xs : List ℤ) (B : ℕ) (room : (serialize xs).length≤B) :
    StoreBound B (inputMemory xs) := by
  intro j
  by_cases hi : j < (serialize xs).length
  · unfold inputMemory
    rw [←List.getElem_eq_getD (h:=hi)]
    have mem := List.getElem_mem (l:=serialize xs) hi
    generalize (serialize xs)[j]=z at mem ⊢
    simp only [serialize,List.mem_cons,List.mem_flatMap] at mem
    have size : (serialize xs).length=1+(payload xs).length := by
      simp [serialize,payload,Nat.add_comm]
    rcases mem with rfl|⟨x,hm,hx⟩
    · rw [Int.natAbs_natCast]
      have := payload_len_at_least xs
      omega
    · have occ := piece_length_le_payload hm
      simp only [serializeInteger,List.mem_cons,List.mem_map] at hx
      rcases hx with rfl|rfl|⟨digit,member,rfl⟩
      · split <;> simp <;> omega
      · rw [Int.natAbs_natCast]
        simp only [serializeInteger,List.length_cons,List.length_map] at occ
        omega
      · change digit ≤ B
        have bit : digit < 2 := by
          by_cases zero : x.natAbs=0
          · simp [binaryDigits,zero] at member
            simpa [member]
          · apply Nat.digits_lt_base (by decide : 1 < 2)
            simpa [binaryDigits,zero] using member
        omega
  · unfold inputMemory
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt hi),
      Option.getD_none,Int.natAbs_zero,Nat.zero_le]

theorem inputSuffix (xs : List ℤ) : EncodedSuffix (inputMemory xs) 1 xs := by
  intro j _ _
  unfold inputMemory
  change ((xs.length:ℤ)::payload xs).getD (1+j) 0 = _
  rw [show 1+j=j+1 by omega]
  rfl

def prepCopyCode : Program :=
  [.arithmetic .add (reg 1) (imm (-1)) (.direct 1),
    .arithmetic .add (reg 2) (imm 0) (.indirect 1),
    .arithmetic .add (reg 1) (imm 0) (.direct 2),
    .arithmetic .mul (reg 2) (imm 16384) (.direct 0),
    .arithmetic .add (reg 0) (imm 16640) (.direct 0),
    .arithmetic .add (reg 0) (reg 1) (.direct 0)]

def PrepLocated (P : Program) (entry : ℕ) : Prop :=
  ∀ j : Fin 6, P.getD (entry+j.val) .halt = prepCopyCode.getD j.val .halt

set_option maxHeartbeats 1600000 in
theorem prep_copy_run (P : Program) (entry n B : ℕ) (m : Memory)
    (loc : PrepLocated P entry) (origWidth : 2 < n) (ptr : m 1=((n+1:ℕ):ℤ))
    (safe : StoreBound B m) (room : n+serialOffset n≤B) :
    ∃ out, BoundedPath P ⟨entry,m⟩ ⟨entry+6,out⟩ 6 B ∧
      out 1=(n:ℤ) ∧ out 2=(n:ℤ) ∧ out 0=((n+serialOffset n:ℕ):ℤ) ∧ out n=m 2 ∧
      ∀ j, 3≤j → j≠n → out j=m j := by
  let a := Function.update m 1 (n:ℤ)
  let b := Function.update a n (m 2)
  let c := Function.update b 2 (n:ℤ)
  let d := Function.update c 0 ((16384*n:ℕ):ℤ)
  let e := Function.update d 0 (serialOffset n:ℤ)
  let out := Function.update e 0 ((n+serialOffset n:ℕ):ℤ)
  have roomA : n ≤ B := by omega
  have roomD : 16384*n≤B := by dsimp [serialOffset] at room; omega
  have roomE : serialOffset n ≤ B := by omega
  have get0 : P.getD entry .halt = .arithmetic .add (reg 1) (imm (-1)) (.direct 1) := by
    have h := loc ⟨0,by decide⟩
    change P.getD (entry+0) .halt = _ at h
    exact h
  have t0 : BoundedPath P ⟨entry,m⟩ ⟨entry+1,a⟩ 1 B := by
    apply registerWrite_path get0 (x:=(n+1:ℕ)) (y:=-1)
    · exact congrArg some ptr
    · rfl
    · simp [arithmetic,Nat.cast_add]
    · rfl
    · exact safe
    · simpa only [Int.natAbs_natCast] using roomA
  have get1 : P.getD (entry+1) .halt = .arithmetic .add (reg 2) (imm 0) (.indirect 1) :=
    loc ⟨1,by decide⟩
  have t1 : BoundedPath P ⟨entry+1,a⟩ ⟨entry+(1+1),b⟩ 1 B := by
    rw [←Nat.add_assoc]
    apply registerWrite_path get1 (x:=m 2) (y:=0)
    · simp [ANTLocal.IntRAM.read,a]
    · rfl
    · simp [arithmetic]
    · simp [address,a]
    · exact boundedPath_final t0
    · exact safe 2
  have get2 : P.getD (entry+2) .halt = .arithmetic .add (reg 1) (imm 0) (.direct 2) :=
    loc ⟨2,by decide⟩
  have t2 : BoundedPath P ⟨entry+2,b⟩ ⟨entry+3,c⟩ 1 B := by
    apply registerWrite_path get2 (x:=(n:ℤ)) (y:=0)
    · simp [ANTLocal.IntRAM.read,b,a,Function.update_of_ne (by omega : 1≠n)]
    · rfl
    · simp [arithmetic]
    · rfl
    · exact boundedPath_final t1
    · simpa only [Int.natAbs_natCast] using roomA
  have get3 : P.getD (entry+3) .halt = .arithmetic .mul (reg 2) (imm 16384) (.direct 0) :=
    loc ⟨3,by decide⟩
  have t3 : BoundedPath P ⟨entry+3,c⟩ ⟨entry+4,d⟩ 1 B := by
    apply registerWrite_path get3 (x:=(n:ℤ)) (y:=16384)
    · simp [ANTLocal.IntRAM.read,c]
    · rfl
    · simp [arithmetic, Nat.cast_mul, mul_comm]
    · rfl
    · exact boundedPath_final t2
    · simpa only [Int.natAbs_natCast] using roomD
  have get4 : P.getD (entry+4) .halt = .arithmetic .add (reg 0) (imm 16640) (.direct 0) :=
    loc ⟨4,by decide⟩
  have t4 : BoundedPath P ⟨entry+4,d⟩ ⟨entry+5,e⟩ 1 B := by
    apply registerWrite_path get4 (x:= (16384*n:ℕ)) (y:=16640)
    · simp [ANTLocal.IntRAM.read,d]
    · rfl
    · simp [arithmetic,serialOffset,Nat.cast_add,Nat.cast_mul]
      <;> omega
    · rfl
    · exact boundedPath_final t3
    · simpa only [Int.natAbs_natCast] using roomE
  have get5 : P.getD (entry+5) .halt = .arithmetic .add (reg 0) (reg 1) (.direct 0) :=
    loc ⟨5,by decide⟩
  have t5 : BoundedPath P ⟨entry+5,e⟩ ⟨entry+6,out⟩ 1 B := by
    apply registerWrite_path get5 (x:= (serialOffset n:ℕ)) (y:=(n:ℤ))
    · simp [ANTLocal.IntRAM.read,e]
    · simp [ANTLocal.IntRAM.read,e,d,c,b,a,Function.update_of_ne (by omega : 1≠n)]
    · simp [arithmetic,Nat.cast_add,add_comm]
    · rfl
    · exact boundedPath_final t4
    · simpa only [Int.natAbs_natCast] using room
  refine ⟨out,boundedPath_trans (boundedPath_trans (boundedPath_trans (boundedPath_trans
    (boundedPath_trans t0 t1) t2) t3) t4) t5,?_,?_,by simp [out],?_,?_⟩
  · simp [out,e,d,c,b,a,Function.update_of_ne (by omega : 1≠n)]
  · simp [out,e,d,c]
  · simp [out,e,d,c,b,Function.update_of_ne (by omega : n≠0),
      Function.update_of_ne (by omega : n≠2)]
  · intro j jLo jNe
    simp [out,e,d,c,b,a,Function.update_of_ne (by omega : j≠0),
      Function.update_of_ne (by omega : j≠1),Function.update_of_ne (by omega : j≠2),
      Function.update_of_ne jNe]

end CRT.SerialIO
end

@[expose] public section
namespace CRT.SerialIO

open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final registerWrite_path)
open ANT.Ch4.TwoSquaresMachine.Assembly (reg imm ind)

abbrev sourceSize := 209

def postCopyCode : Program :=
  [.arithmetic .add (reg 0) (reg 2) (.direct 1),
    .arithmetic .add (reg 1) (imm (-1)) (.direct 1),
    .arithmetic .add (reg 0) (imm 1) (.direct sourceCursor),
    .arithmetic .add (ind 1) (imm 0) (.indirect sourceCursor),
    .arithmetic .add (reg 0) (reg 2) (.direct sourceEnd),
    .arithmetic .add (reg 2) (imm 0) (.direct sourceSize)]

def PostLocated (P : Program) (entry : ℕ) : Prop :=
  ∀ j : Fin 6, P.getD (entry+j.val) .halt = postCopyCode.getD j.val .halt

set_option maxHeartbeats 1600000 in
theorem restore_width_run (P : Program) (entry shift n B : ℕ) (m : Memory)
    (loc : PostLocated P entry) (big : 259 ≤ shift) (width : 2 < n) (room : shift+n+1≤B)
    (left : m 0=((shift+1:ℕ):ℤ)) (lengthReg : m 2=(n:ℤ)) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨entry,m⟩ ⟨entry+6,out⟩ 6 B ∧
      out sourceCursor=((shift+2:ℕ):ℤ) ∧ out sourceEnd=((shift+n+1:ℕ):ℤ) ∧
      out sourceSize=(n:ℤ) ∧ out (shift+2)=m (shift+n) ∧
      (∀ j, 259 ≤ j → j≠shift+2 → out j=m j) := by
  let endIndex := shift+n+1
  let header := shift+2
  let tail := shift+n
  let a := Function.update m 1 (endIndex:ℤ)
  let b := Function.update a 1 (tail:ℤ)
  let c := Function.update b sourceCursor (header:ℤ)
  let d := Function.update c header (m tail)
  let e := Function.update d sourceEnd (endIndex:ℤ)
  let out := Function.update e sourceSize (n:ℤ)
  have capE : endIndex≤B := room
  have capT : tail≤B := by dsimp [endIndex,tail] at *; omega
  have capH : header≤B := by dsimp [header]; omega
  have capN : n≤B := by omega
  have headerLo : 259≤header := by dsimp [header]; omega
  have tailLo : 259≤tail := by dsimp [tail]; omega
  have get0 : P.getD entry .halt = .arithmetic .add (reg 0) (reg 2) (.direct 1) := by
    have h := loc ⟨0,by decide⟩
    change P.getD (entry+0) .halt = _ at h
    exact h
  have t0 : BoundedPath P ⟨entry,m⟩ ⟨entry+1,a⟩ 1 B := by
    apply registerWrite_path get0 (x:=(shift+1:ℕ)) (y:=(n:ℤ))
    · exact congrArg some left
    · exact congrArg some lengthReg
    · simp [arithmetic,endIndex,Nat.cast_add] <;> omega
    · rfl
    · exact safe
    · simpa only [Int.natAbs_natCast] using capE
  have get1 : P.getD (entry+1) .halt = .arithmetic .add (reg 1) (imm (-1)) (.direct 1) :=
    loc ⟨1,by decide⟩
  have t1 : BoundedPath P ⟨entry+1,a⟩ ⟨entry+(1+1),b⟩ 1 B := by
    rw [←Nat.add_assoc]
    apply registerWrite_path get1 (x:=(endIndex:ℤ)) (y:=-1)
    · simp [ANTLocal.IntRAM.read,a]
    · rfl
    · simp [arithmetic,endIndex,tail,Nat.cast_add]
    · rfl
    · exact boundedPath_final t0
    · simpa only [Int.natAbs_natCast] using capT
  have get2 : P.getD (entry+2) .halt = .arithmetic .add (reg 0) (imm 1) (.direct sourceCursor) :=
    loc ⟨2,by decide⟩
  have t2 : BoundedPath P ⟨entry+2,b⟩ ⟨entry+3,c⟩ 1 B := by
    apply registerWrite_path get2 (x:=(shift+1:ℕ)) (y:=1)
    · simp [ANTLocal.IntRAM.read,b,a,left]
    · rfl
    · simp [arithmetic,header,Nat.cast_add] <;> omega
    · rfl
    · exact boundedPath_final t1
    · simpa only [Int.natAbs_natCast] using capH
  have get3 : P.getD (entry+3) .halt = .arithmetic .add (ind 1) (imm 0) (.indirect sourceCursor) :=
    loc ⟨3,by decide⟩
  have t3 : BoundedPath P ⟨entry+3,c⟩ ⟨entry+4,d⟩ 1 B := by
    apply registerWrite_path get3 (x:=m tail) (y:=0)
    · have src : c 1=(tail:ℤ) := by simp [c,b,sourceCursor]
      rw [ANTLocal.IntRAM.read,src,if_pos (Int.natCast_nonneg _),Int.toNat_natCast]
      simp [c,b,a,Function.update_of_ne (by change tail≠200; omega : tail≠sourceCursor),
        Function.update_of_ne (by omega : tail≠1)]
    · rfl
    · simp [arithmetic]
    · have dst : c sourceCursor=(header:ℤ) := by simp [c]
      rw [address,dst,if_pos (Int.natCast_nonneg _),Int.toNat_natCast]
    · exact boundedPath_final t2
    · exact safe tail
  have get4 : P.getD (entry+4) .halt = .arithmetic .add (reg 0) (reg 2) (.direct sourceEnd) :=
    loc ⟨4,by decide⟩
  have t4 : BoundedPath P ⟨entry+4,d⟩ ⟨entry+5,e⟩ 1 B := by
    apply registerWrite_path get4 (x:=(shift+1:ℕ)) (y:=(n:ℤ))
    · simp [ANTLocal.IntRAM.read,d,c,b,a,sourceCursor,left,
        Function.update_of_ne (by omega : 0≠header)]
    · simp [ANTLocal.IntRAM.read,d,c,b,a,sourceCursor,lengthReg,
        Function.update_of_ne (by omega : 2≠header)]
    · simp [arithmetic,endIndex,Nat.cast_add] <;> omega
    · rfl
    · exact boundedPath_final t3
    · simpa only [Int.natAbs_natCast] using capE
  have get5 : P.getD (entry+5) .halt = .arithmetic .add (reg 2) (imm 0) (.direct sourceSize) :=
    loc ⟨5,by decide⟩
  have t5 : BoundedPath P ⟨entry+5,e⟩ ⟨entry+6,out⟩ 1 B := by
    apply registerWrite_path get5 (x:=(n:ℤ)) (y:=0)
    · simp [ANTLocal.IntRAM.read,e,d,c,b,a,sourceEnd,sourceCursor,lengthReg,
        Function.update_of_ne (by omega : 2≠header)]
    · rfl
    · simp [arithmetic]
    · rfl
    · exact boundedPath_final t4
    · simpa only [Int.natAbs_natCast] using capN
  refine ⟨out,boundedPath_trans (boundedPath_trans (boundedPath_trans (boundedPath_trans
    (boundedPath_trans t0 t1) t2) t3) t4) t5,?_,?_,by simp [out],?_,?_⟩
  · simp [out,e,d,c,header,sourceCursor,sourceEnd,sourceSize,
      Function.update_of_ne (show (200:ℕ)≠header by omega)]
  · simp [out,e,endIndex,sourceEnd,sourceSize]
  · change out header = m tail
    simp [out,e,d,sourceEnd,sourceSize,Function.update_of_ne (show header≠209 by omega),
      Function.update_of_ne (show header≠201 by omega)]
  · intro j lo ne
    simp [out,e,d,c,b,a,sourceEnd,sourceSize,sourceCursor,
      Function.update_of_ne (show j≠209 by omega),Function.update_of_ne (show j≠201 by omega),
      Function.update_of_ne (show j≠200 by omega),Function.update_of_ne (show j≠1 by omega),
      Function.update_of_ne (show j≠header from ne)]

end CRT.SerialIO
end

@[expose] public section
namespace CRT.SerialIO

open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final registerWrite_path)
open ANT.Ch4.TwoSquaresMachine.Assembly (reg imm)

abbrev clearCursor := 203

def wipeCode (entry : ℕ) : Program :=
  [.branch .lt (reg sourceSize) (reg clearCursor) (entry+4),
   .arithmetic .add (imm 0) (imm 0) (.indirect clearCursor),
   .arithmetic .add (reg clearCursor) (imm 1) (.direct clearCursor),
   .branch .eq (imm 0) (imm 0) entry]

def WipeLocated (P : Program) (entry : ℕ) : Prop :=
  ∀ j : Fin 4, P.getD (entry+j.val) .halt = (wipeCode entry).getD j.val .halt

private theorem wipe_first (P : Program) (entry : ℕ) (loc : WipeLocated P entry) :
    P.getD entry .halt = .branch .lt (reg sourceSize) (reg clearCursor) (entry+4) := by
  have h := loc ⟨0,by decide⟩
  change P.getD (entry+0) .halt = _ at h
  exact h

private theorem wipe_one (P : Program) (entry cursor stop B : ℕ) (m : Memory)
    (loc : WipeLocated P entry) (lo : 259 ≤ cursor) (active : cursor ≤ stop)
    (ptr : m clearCursor=(cursor:ℤ)) (limit : m sourceSize=(stop:ℤ))
    (cap : stop+1 ≤ B) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨entry,m⟩ ⟨entry,out⟩ 4 B ∧
      out clearCursor=((cursor+1:ℕ):ℤ) ∧ out sourceSize=(stop:ℤ) ∧
      out cursor=0 ∧ ∀ j, j≠clearCursor → j≠cursor → out j=m j := by
  let w := Function.update m cursor 0
  let out := Function.update w clearCursor ((cursor+1:ℕ):ℤ)
  have start : BoundedPath P ⟨entry,m⟩ ⟨entry+1,m⟩ 1 B :=
    unchangedStep (by
      unfold step
      rw [wipe_first _ _ loc]
      simp [ANTLocal.IntRAM.read,comparison,ptr,limit,not_lt.mpr active]) safe
  have g1 : P.getD (entry+1) .halt = .arithmetic .add (imm 0) (imm 0) (.indirect clearCursor) :=
    loc ⟨1,by decide⟩
  have put : BoundedPath P ⟨entry+1,m⟩ ⟨entry+(1+1),w⟩ 1 B := by
    rw [←Nat.add_assoc]
    apply registerWrite_path g1 (x:=0) (y:=0)
    · rfl
    · rfl
    · rfl
    · rw [address,ptr,if_pos (Int.natCast_nonneg _),Int.toNat_natCast]
    · exact safe
    · simp
  have g2 : P.getD (entry+2) .halt = .arithmetic .add (reg clearCursor) (imm 1) (.direct clearCursor) :=
    loc ⟨2,by decide⟩
  have bump : BoundedPath P ⟨entry+2,w⟩ ⟨entry+3,out⟩ 1 B := by
    apply registerWrite_path g2 (x:=(cursor:ℤ)) (y:=1)
    · simp [ANTLocal.IntRAM.read,w,Function.update_of_ne
        (show clearCursor≠cursor by change 203≠cursor; omega),ptr]
    · rfl
    · simp [arithmetic,Nat.cast_add]
    · rfl
    · exact boundedPath_final put
    · rw [Int.natAbs_natCast]
      omega
  have g3 : P.getD (entry+3) .halt=.branch .eq (imm 0) (imm 0) entry := loc ⟨3,by decide⟩
  have again : BoundedPath P ⟨entry+3,out⟩ ⟨entry,out⟩ 1 B :=
    unchangedStep (by unfold step; rw [g3]; rfl) (boundedPath_final bump)
  refine ⟨out,boundedPath_trans (boundedPath_trans (boundedPath_trans start put)
    bump) again,by simp [out],?_,?_,?_⟩
  · simp [out,w,sourceSize,clearCursor,Function.update_of_ne (by omega : 209≠cursor),limit]
  · simp [out,w,Function.update_of_ne (show cursor≠clearCursor by change cursor≠203; omega)]
  · intro j a b
    simp [out,w,Function.update_of_ne a,Function.update_of_ne b]

set_option maxHeartbeats 1200000 in
theorem wipe_run (P : Program) (entry start last B : ℕ) (m : Memory)
    (loc : WipeLocated P entry) (lo : 259 ≤ start)
    (ptr : m clearCursor=(start:ℤ)) (limit : m sourceSize=(last:ℤ)) (cap : last+1 ≤ B)
    (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨entry,m⟩ ⟨entry+4,out⟩ (4*(last+1-start)+1) B ∧
      (∀ j, start ≤ j → j ≤ last → out j=0) ∧
      (∀ j, j≠clearCursor → (j < start ∨ last < j) → out j=m j) := by
  generalize eq : last+1-start=k
  induction k generalizing m start with
  | zero =>
    have next : step P ⟨entry,m⟩=some ⟨entry+4,m⟩ := by
      unfold step
      rw [wipe_first _ _ loc]
      have h : last < start := by omega
      simp [ANTLocal.IntRAM.read,comparison,ptr,limit,h]
    exact ⟨m,unchangedStep next safe,fun _ _ _ => by omega,fun _ _ _ => rfl⟩
  | succ k ih =>
    have active : start ≤ last := by omega
    obtain ⟨s,one,p,l,z,keep⟩ := wipe_one _ _ _ _ _ _ loc lo active ptr limit cap safe
    obtain ⟨out,lastRun,zeroes,kept⟩ := ih (start+1) s (by omega) p l (boundedPath_final one) (by omega)
    refine ⟨out,boundedPath_mono (boundedPath_trans one lastRun) (by omega),?_,?_⟩
    · intro j hj jl
      by_cases he : j=start
      · subst j
        exact (kept _ (by change start≠203;omega) (.inl (by omega))).trans z
      · exact zeroes _ (by omega) jl
    · intro j hj outOf
      have apart : j≠start := by rcases outOf with h|h <;> omega
      exact (kept j hj (outOf.imp_left (fun h => by omega))).trans (keep j hj apart)

end CRT.SerialIO
end

@[expose] public section
namespace CRT.SerialIO

open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final registerWrite_path)
open ANT.Ch4.TwoSquaresMachine.Assembly (reg imm)

def cursorInit : Instruction := .arithmetic .add (imm 2) (imm 0) (.direct 1)
def wipeInit : Instruction := .arithmetic .add (imm 259) (imm 0) (.direct clearCursor)

def bootCode (entry : ℕ) : Program :=
  [cursorInit] ++ scanCode (entry+1) ++ prepCopyCode ++ copyCode (entry+12) ++
  postCopyCode ++ [wipeInit] ++ wipeCode (entry+24)

structure BootLocated (P : Program) (entry : ℕ) : Prop where
  start : P.getD entry .halt=cursorInit
  scan : ScanLocated P (entry+1)
  prep : PrepLocated P (entry+6)
  copy : CopyLocated P (entry+12)
  restore : PostLocated P (entry+17)
  wipeInit : P.getD (entry+23) .halt=CRT.SerialIO.wipeInit
  wipe : WipeLocated P (entry+24)

set_option maxHeartbeats 1500000 in
theorem boot_located_of_fetch {P : Program} {entry : ℕ}
    (fetch : ∀ j < 28, P.getD (entry+j) .halt=(bootCode entry).getD j .halt) :
    BootLocated P entry := by
  constructor
  · have f := fetch 0 (by decide)
    change P.getD entry .halt=cursorInit at f
    exact f
  · intro j
    have f := fetch (1+j.val) (by have := j.isLt; omega)
    rw [Nat.add_assoc]
    obtain ⟨j,h⟩ := j
    interval_cases j <;> exact f
  · intro j
    have f := fetch (6+j.val) (by have := j.isLt; omega)
    rw [Nat.add_assoc]
    obtain ⟨j,h⟩ := j
    interval_cases j <;> exact f
  · intro j
    have f := fetch (12+j.val) (by have := j.isLt; omega)
    rw [Nat.add_assoc]
    obtain ⟨j,h⟩ := j
    interval_cases j <;> exact f
  · intro j
    have f := fetch (17+j.val) (by have := j.isLt; omega)
    rw [Nat.add_assoc]
    obtain ⟨j,h⟩ := j
    interval_cases j <;> exact f
  · exact fetch 23 (by decide)
  · intro j
    have f := fetch (24+j.val) (by have := j.isLt; omega)
    rw [Nat.add_assoc]
    obtain ⟨j,h⟩ := j
    interval_cases j <;> exact f

def bootTicks (xs : List ℤ) : ℕ :=
  let n := (serialize xs).length
  1+(5*xs.length+1)+6+(5*(n-1)+1)+6+1+(4*(n+1-259)+1)

theorem serialOffset_space (n : ℕ) : serialOffset n+n+1 ≤ 16641*(n+1) := by
  dsimp [serialOffset]
  omega

theorem bootTicks_linear (xs : List ℤ) : bootTicks xs ≤ 14*(serialize xs).length+17 := by
  have p := payload_len_at_least xs
  have size : (serialize xs).length=(payload xs).length+1 := by simp [serialize,payload]
  dsimp only [bootTicks]
  omega

structure InputReady (xs : List ℤ) (m : Memory) : Prop where
  cursor : m sourceCursor=((serialOffset (serialize xs).length+2:ℕ):ℤ)
  finish : m sourceEnd=((serialOffset (serialize xs).length+(serialize xs).length+1:ℕ):ℤ)
  size : m sourceSize=((serialize xs).length:ℤ)
  image : ∀ j, 2 ≤ j → j < (serialize xs).length → m (serialOffset (serialize xs).length+j)=inputMemory xs j
  zeroHeap : ∀ j, 259 ≤ j → j < serialOffset (serialize xs).length+2 → m j=0

set_option maxHeartbeats 2200000 in
theorem input_boot_run (P : Program) (entry B : ℕ) (xs : List ℤ)
    (loc : BootLocated P entry) (nonempty : xs ≠ []) (space : serialOffset (serialize xs).length+(serialize xs).length+1 ≤ B) :
    ∃ out, BoundedPath P ⟨entry,inputMemory xs⟩ ⟨entry+28,out⟩ (bootTicks xs) B ∧
      InputReady xs out := by
  let n := (serialize xs).length
  let D := serialOffset n
  let initial := inputMemory xs
  change D+n+1 ≤ B at space
  have workspace : n+259 < D := by dsimp [D,serialOffset]; omega
  have size := show n=(payload xs).length+1 by simp [n,serialize,payload]
  have large : 259≤D := by dsimp [D,serialOffset]; omega
  have widen : 2 < n := by
    cases xs with
    | nil => contradiction
    | cons x xs => simp [n,serialize,serializeInteger] <;> omega
  have safe := canonicalStoreBound xs B (by change n ≤ B; omega)
  have capInit : 2 ≤ B := by omega
  let start := Function.update initial 1 2
  have init : BoundedPath P ⟨entry,initial⟩ ⟨entry+1,start⟩ 1 B := by
    apply registerWrite_path loc.start (x:=2) (y:=0) <;> first | rfl | exact safe | exact capInit
  have startCount : start 0=(xs.length:ℤ) := by simp [start,initial,inputMemory,serialize]
  have startData : EncodedSuffix start 1 xs := by
    intro j lo hi
    rw [show start (1+j)=initial (1+j) by simp [start,Function.update_of_ne (by omega : 1+j≠1)]]
    exact inputSuffix xs j lo hi
  obtain ⟨u,scan,_,ptr,scanKeep⟩ := scan_run P (entry+1) 1 B start xs
    loc.scan (by decide) (by simp [start]) startCount startData (by omega) (boundedPath_final init)
  have scanFrame (j : ℕ) (hj : 2 ≤ j) : u j=initial j :=
    (scanKeep j hj).trans (Function.update_of_ne (by omega : j≠1) _ _)
  have scanEnd : entry+1+5=entry+6 := by omega
  rw [scanEnd] at scan
  have ptr' : u 1=((n+1:ℕ):ℤ) := by simpa only [size,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using ptr
  obtain ⟨v,prep,v1,v2,v0,vSave,prepFrame⟩ := prep_copy_run P (entry+6) n B u
    loc.prep widen ptr' (boundedPath_final scan) (by omega)
  have prepEnd : entry+6+6=entry+12 := by omega
  rw [prepEnd] at prep
  obtain ⟨w,copy,_,w0,copied,copyFrame⟩ := copy_run P (entry+12) n D B v
    loc.copy (by omega) (by omega) (by omega) v1 v0 (boundedPath_final prep)
  have copyEnd : entry+12+5=entry+17 := by omega
  rw [copyEnd] at copy
  have w2 : w 2=(n:ℤ) := (copyFrame 2 le_rfl (.inl (by omega))).trans v2
  have w0' : w 0=((D+1:ℕ):ℤ) := by simpa only [Nat.add_comm] using w0
  obtain ⟨z,restored,rzCursor,rzEnd,rzSize,rzHeader,restoreFrame⟩ :=
    restore_width_run P (entry+17) D n B w loc.restore large widen space w0' w2 (boundedPath_final copy)
  have restoreEnd : entry+17+6=entry+23 := by omega
  rw [restoreEnd] at restored
  let cl := Function.update z clearCursor 259
  have setupW : BoundedPath P ⟨entry+23,z⟩ ⟨entry+24,cl⟩ 1 B := by
    apply registerWrite_path loc.wipeInit (x:=259) (y:=0) <;>
      first | rfl | exact boundedPath_final restored | omega
  have clSize : cl sourceSize=(n:ℤ) := by simp [cl,clearCursor,sourceSize,rzSize]
  obtain ⟨out,wipe,zeroes,wipeFrame⟩ := wipe_run P (entry+24) 259 n B cl
    loc.wipe le_rfl (by simp [cl]) clSize (by omega) (boundedPath_final setupW)
  have wipeEnd : entry+24+4=entry+28 := by omega
  rw [wipeEnd] at wipe
  have joined := boundedPath_trans (boundedPath_trans (boundedPath_trans
    (boundedPath_trans (boundedPath_trans (boundedPath_trans init scan) prep) copy) restored) setupW) wipe
  have trace : BoundedPath P ⟨entry,inputMemory xs⟩ ⟨entry+28,out⟩ (bootTicks xs) B := joined
  have stable (j : ℕ) (outside : j < 259 ∨ n < j) (different : j≠clearCursor) : out j=z j :=
    (wipeFrame j different outside).trans (Function.update_of_ne different _ _)
  have restoredImage (j : ℕ) (lo : 2 ≤ j) (hi : j < n) : z (D+j)=initial j := by
    by_cases first : j=2
    · subst j
      calc
        z (D+2) = w (D+n) := rzHeader
        _ = v n := by simpa only [Nat.add_comm] using (copied n (by omega) le_rfl)
        _ = u 2 := vSave
        _ = initial 2 := scanFrame 2 le_rfl
    · calc
        z (D+j) = w (D+j) := restoreFrame _ (by omega) (by omega)
        _ = v j := by simpa only [Nat.add_comm] using (copied j lo hi.le)
        _ = u j := prepFrame j (by omega) (by omega)
        _ = initial j := scanFrame j lo
  have outsideInput (j : ℕ) (hj : n ≤ j) : initial j=0 := by
    unfold initial inputMemory
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none hj]
    rfl
  refine ⟨out,trace,?_,?_,?_,?_,?_⟩
  · exact (stable _ (.inl (by decide)) (by decide)).trans rzCursor
  · exact (stable _ (.inl (by decide)) (by decide)).trans rzEnd
  · exact (stable _ (.inl (by decide)) (by decide)).trans rzSize
  · intro j lo hi
    change j < n at hi
    change out (D+j)=initial j
    exact (stable _ (.inr (by omega)) (by change D+j≠203; omega)).trans (restoredImage j lo hi)
  · intro j lo hi
    change j < D+2 at hi
    by_cases used : j ≤ n
    · exact zeroes j lo used
    · calc
        out j = z j := stable j (.inr (by omega)) (by change j≠203; omega)
        _ = w j := restoreFrame j lo (by omega)
        _ = v j := copyFrame j (by omega) (.inl (by omega))
        _ = u j := prepFrame j (by omega) (by omega)
        _ = initial j := scanFrame j (by omega)
        _ = 0 := outsideInput j (by omega)

end CRT.SerialIO
end

@[expose] public section
namespace CRT.SerialIO

open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final registerWrite_path)
open ANT.Ch4.TwoSquaresMachine.Assembly (reg imm ind)

abbrev wordSrc := 246
abbrev wordDst := 247
abbrev wordLeft := 248

def wordCopyCode (entry : ℕ) : Program :=
  [.branch .eq (reg wordLeft) (imm 0) (entry+6),
   .arithmetic .add (ind wordSrc) (imm 0) (.indirect wordDst),
   .arithmetic .add (reg wordSrc) (imm 1) (.direct wordSrc),
   .arithmetic .add (reg wordDst) (imm 1) (.direct wordDst),
   .arithmetic .add (reg wordLeft) (imm (-1)) (.direct wordLeft),
   .branch .eq (imm 0) (imm 0) entry]

def WordCopyLocated (P : Program) (entry : ℕ) : Prop :=
  ∀ j : Fin 6, P.getD (entry+j.val) .halt = (wordCopyCode entry).getD j.val .halt

def wordControl (j : ℕ) : Prop :=
  j=wordSrc ∨ j=wordDst ∨ j=wordLeft

private theorem word_copy_fetch {P : Program} {entry : ℕ}
    (loc : WordCopyLocated P entry) :
    P.getD entry .halt=.branch .eq (reg wordLeft) (imm 0) (entry+6) := by
  have e := loc ⟨0,by decide⟩
  change P.getD (entry+0) .halt = _ at e
  exact e

private theorem word_copy_cycle (P : Program) (entry src dst n B : ℕ) (m : Memory)
    (loc : WordCopyLocated P entry) (here : 259 ≤ dst) (before : dst < src) (cap : src+n+1 ≤ B)
    (sReg : m wordSrc=(src:ℤ)) (dReg : m wordDst=(dst:ℤ))
    (leftReg : m wordLeft=((n+1:ℕ):ℤ)) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨entry,m⟩ ⟨entry,out⟩ 6 B ∧
      out wordSrc=((src+1:ℕ):ℤ) ∧ out wordDst=((dst+1:ℕ):ℤ) ∧ out wordLeft=(n:ℤ) ∧
      out dst=m src ∧ (∀ j, ¬wordControl j → j≠dst → out j=m j) := by
  let a := Function.update m dst (m src)
  let b := Function.update a wordSrc ((src+1:ℕ):ℤ)
  let c := Function.update b wordDst ((dst+1:ℕ):ℤ)
  let out := Function.update c wordLeft (n:ℤ)
  have lessNat : n ≤ B := by omega
  have aBound : src+1 ≤ B := by omega
  have bBound : dst+1 ≤ B := by omega
  have still : BoundedPath P ⟨entry,m⟩ ⟨entry+1,m⟩ 1 B :=
    unchangedStep (by
      unfold step
      rw [word_copy_fetch loc]
      simp [ANTLocal.IntRAM.read,comparison,leftReg,Nat.cast_add]
      omega) safe
  have get1 : P.getD (entry+1) .halt=.arithmetic .add (ind wordSrc) (imm 0) (.indirect wordDst) :=
    loc ⟨1,by decide⟩
  have t1 : BoundedPath P ⟨entry+1,m⟩ ⟨entry+(1+1),a⟩ 1 B := by
    rw [←Nat.add_assoc]
    apply registerWrite_path get1 (x:=m src) (y:=0)
    · rw [ANTLocal.IntRAM.read,sReg,if_pos (Int.natCast_nonneg _),Int.toNat_natCast]
    · rfl
    · simp [arithmetic]
    · rw [address,dReg,if_pos (Int.natCast_nonneg _),Int.toNat_natCast]
    · exact safe
    · exact safe src
  have get2 : P.getD (entry+2) .halt=.arithmetic .add (reg wordSrc) (imm 1) (.direct wordSrc) :=
    loc ⟨2,by decide⟩
  have t2 : BoundedPath P ⟨entry+2,a⟩ ⟨entry+3,b⟩ 1 B := by
    apply registerWrite_path get2 (x:=(src:ℤ)) (y:=1)
    · simp [ANTLocal.IntRAM.read,a,Function.update_of_ne (by change 246≠dst; omega : wordSrc≠dst),sReg]
    · rfl
    · simp [arithmetic,Nat.cast_add]
    · rfl
    · exact boundedPath_final t1
    · simpa only [Int.natAbs_natCast] using aBound
  have get3 : P.getD (entry+3) .halt=.arithmetic .add (reg wordDst) (imm 1) (.direct wordDst) :=
    loc ⟨3,by decide⟩
  have t3 : BoundedPath P ⟨entry+3,b⟩ ⟨entry+4,c⟩ 1 B := by
    apply registerWrite_path get3 (x:=(dst:ℤ)) (y:=1)
    · simp [ANTLocal.IntRAM.read,b,a,wordDst,wordSrc,Function.update_of_ne (by omega : 247≠dst),dReg]
    · rfl
    · simp [arithmetic,Nat.cast_add]
    · rfl
    · exact boundedPath_final t2
    · simpa only [Int.natAbs_natCast] using bBound
  have get4 : P.getD (entry+4) .halt=.arithmetic .add (reg wordLeft) (imm (-1)) (.direct wordLeft) :=
    loc ⟨4,by decide⟩
  have t4 : BoundedPath P ⟨entry+4,c⟩ ⟨entry+5,out⟩ 1 B := by
    apply registerWrite_path get4 (x:=(n+1:ℕ)) (y:=-1)
    · simp [ANTLocal.IntRAM.read,c,b,a,wordSrc,wordDst,wordLeft,
        Function.update_of_ne (by omega : 248≠dst),leftReg]
    · rfl
    · simp [arithmetic,Nat.cast_add]
    · rfl
    · exact boundedPath_final t3
    · simpa only [Int.natAbs_natCast] using lessNat
  have get5 : P.getD (entry+5) .halt=.branch .eq (imm 0) (imm 0) entry :=
    loc ⟨5,by decide⟩
  have t5 : BoundedPath P ⟨entry+5,out⟩ ⟨entry,out⟩ 1 B :=
    unchangedStep (by unfold step; rw [get5]; rfl) (boundedPath_final t4)
  refine ⟨out,boundedPath_trans (boundedPath_trans (boundedPath_trans
    (boundedPath_trans (boundedPath_trans still t1) t2) t3) t4) t5,?_,?_,?_,?_,?_⟩
  · simp [out,c,b,wordSrc,wordDst,wordLeft]
  · simp [out,c,wordDst,wordLeft]
  · simp [out]
  · simp [out,c,b,a,wordSrc,wordDst,wordLeft,Function.update_of_ne (by omega : dst≠246),
      Function.update_of_ne (by omega : dst≠247),Function.update_of_ne (by omega : dst≠248)]
  · intro j hj hd
    simp only [wordControl,not_or] at hj
    simp [out,c,b,a,Function.update_of_ne hj.1,Function.update_of_ne hj.2.1,
      Function.update_of_ne hj.2.2,Function.update_of_ne hd]

/- The upper source is never overwritten by the advancing lower destination. -/
set_option maxHeartbeats 1650000 in
theorem word_copy_run (P : Program) (entry src dst n B : ℕ) (m : Memory)
    (loc : WordCopyLocated P entry) (here : 259 ≤ dst) (apart : dst+n ≤ src) (cap : src+n ≤ B)
    (sReg : m wordSrc=(src:ℤ)) (dReg : m wordDst=(dst:ℤ))
    (leftReg : m wordLeft=(n:ℤ)) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨entry,m⟩ ⟨entry+6,out⟩ (6*n+1) B ∧
      out wordSrc=((src+n:ℕ):ℤ) ∧ out wordDst=((dst+n:ℕ):ℤ) ∧ out wordLeft=0 ∧
      (∀ j, j < n → out (dst+j)=m (src+j)) ∧
      (∀ j, ¬wordControl j → (j < dst ∨ dst+n ≤ j) → out j=m j) := by
  induction n generalizing src dst m with
  | zero =>
    have stepOut : step P ⟨entry,m⟩=some ⟨entry+6,m⟩ := by
      unfold step
      rw [word_copy_fetch loc]
      simp [ANTLocal.IntRAM.read,comparison,leftReg]
    exact ⟨m,unchangedStep stepOut safe,by simpa using sReg,by simpa using dReg,
      by simpa using leftReg,fun j hj => by omega,fun _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨t,once,sp,dp,cp,now,frame⟩ := word_copy_cycle P entry src dst n B m loc here
      (by omega) (by omega) sReg dReg leftReg safe
    obtain ⟨out,rest,sOut,dOut,cOut,readout,keep⟩ :=
      ih (src+1) (dst+1) t (by omega) (by omega) (by omega) sp dp cp (boundedPath_final once)
    refine ⟨out,boundedPath_mono (boundedPath_trans once rest) (by omega),?_,?_,cOut,?_,?_⟩
    · simpa only [show src+1+n=src+(n+1) by omega] using sOut
    · simpa only [show dst+1+n=dst+(n+1) by omega] using dOut
    · intro j hi
      by_cases z : j=0
      · subst j
        simpa using (keep dst (by change ¬(dst=246 ∨ dst=247 ∨ dst=248);omega)
          (.inl (by omega))).trans now
      · have dEq : dst+j=(dst+1)+(j-1) := by omega
        have sEq : src+j=(src+1)+(j-1) := by omega
        rw [dEq,readout _ (by omega),←sEq]
        exact frame _ (by change ¬(src+j=246 ∨ src+j=247 ∨ src+j=248);omega) (by omega)
    · intro j hj region
      have neq : j≠dst := by rcases region with h|h <;> omega
      have outside : j < dst+1 ∨ dst+1+n ≤ j := region.imp (by omega) (by omega)
      exact (keep _ hj outside).trans (frame _ hj neq)

end CRT.SerialIO
end

@[expose] public section
namespace CRT.SerialIO

open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final registerWrite_path)
open ANT.Ch4.TwoSquaresMachine.Assembly (reg imm ind)

abbrev wordWidth := 206

theorem payload_binary_digit {m : Memory} {start : ℕ} {x : ℕ} {xs : List ℤ}
    (serial : EncodedSuffix m start ((x:ℤ)::xs)) (j : ℕ) (hi : j < (binaryDigits x).length) :
    m (start+2+j)=((binaryDigits x).getD j 0:ℤ) := by
  have width : (serializeInteger (x:ℤ)).length=2+(binaryDigits x).length := by
    simp [serializeInteger] <;> omega
  have inside : 2+j < (serializeInteger (x:ℤ)).length := by omega
  have tot : 2+j < (payload ((x:ℤ)::xs)).length := by
    simp only [payload,List.flatMap_cons,List.length_append]
    omega
  have atCell := serial (2+j) (by omega) tot
  change m (start+(2+j))=(serializeInteger (x:ℤ) ++ payload xs).getD (2+j) 0 at atCell
  rw [show start+2+j=start+(2+j) by omega,atCell,
    List.getD_eq_getElem?_getD,List.getElem?_append_left inside,
    show 2+j=j+1+1 by omega]
  simp only [serializeInteger,Int.natAbs_natCast,List.getElem?_cons_succ]
  rw [List.getElem?_map,List.getElem?_eq_getElem hi,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  rfl

def readSetupCode (bankReg : ℕ) : Program :=
  [.arithmetic .add (ind sourceCursor) (imm 0) (.direct wordWidth),
   .arithmetic .add (reg sourceCursor) (imm 1) (.direct wordSrc),
   .arithmetic .add (reg bankReg) (imm 0) (.direct wordDst),
   .arithmetic .add (reg wordWidth) (imm 0) (.direct wordLeft)]

def ReadSetupLocated (P : Program) (entry bankReg : ℕ) : Prop :=
  ∀ j : Fin 4, P.getD (entry+j.val) .halt=(readSetupCode bankReg).getD j.val .halt

def ReadControl (j : ℕ) : Prop :=
  j=sourceCursor ∨ j=wordWidth ∨ wordControl j

theorem readControl_below {j : ℕ} (hi : 249 ≤ j) : ¬ReadControl j := by
  unfold ReadControl wordControl
  change ¬(j=200 ∨ j=206 ∨ j=246 ∨ j=247 ∨ j=248)
  omega

theorem readControl_bank {j : ℕ} (lower : 210 ≤ j) (upper : j < 246) : ¬ ReadControl j := by
  unfold ReadControl wordControl
  change ¬(j=200 ∨ j=206 ∨ j=246 ∨ j=247 ∨ j=248)
  omega

set_option maxHeartbeats 1300000 in
theorem read_setup_run (P : Program) (entry bankReg start width dst B : ℕ) (m : Memory)
    (loc : ReadSetupLocated P entry bankReg) (bankLo : 210 ≤ bankReg) (bankHi : bankReg < 246)
    (src : m sourceCursor=((start+1:ℕ):ℤ))
    (w : m (start+1)=(width:ℤ)) (d : m bankReg=(dst:ℤ))
    (within : start+2 ≤ B) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨entry,m⟩ ⟨entry+4,out⟩ 4 B ∧
      out wordWidth=(width:ℤ) ∧ out wordLeft=(width:ℤ) ∧
      out wordSrc=((start+2:ℕ):ℤ) ∧ out wordDst=(dst:ℤ) ∧
      (∀ j, ¬ReadControl j → out j=m j) := by
  let a := Function.update m wordWidth (width:ℤ)
  let b := Function.update a wordSrc ((start+2:ℕ):ℤ)
  let c := Function.update b wordDst (dst:ℤ)
  let out := Function.update c wordLeft (width:ℤ)
  have widthBound : width ≤ B := by
    have h := safe (start+1)
    simpa only [w,Int.natAbs_natCast] using h
  have dstBound : dst ≤ B := by
    have h := safe bankReg
    simpa only [d,Int.natAbs_natCast] using h
  have get0 : P.getD entry .halt=.arithmetic .add (ind sourceCursor) (imm 0) (.direct wordWidth) := by
    have h := loc ⟨0,by decide⟩
    change P.getD (entry+0) .halt = _ at h
    exact h
  have t0 : BoundedPath P ⟨entry,m⟩ ⟨entry+1,a⟩ 1 B := by
    apply registerWrite_path get0 (x:=(width:ℤ)) (y:=0)
    · rw [ANTLocal.IntRAM.read,src,if_pos (Int.natCast_nonneg _),Int.toNat_natCast,w]
    · rfl
    · simp [arithmetic]
    · rfl
    · exact safe
    · simpa only [Int.natAbs_natCast] using widthBound
  have get1 : P.getD (entry+1) .halt=.arithmetic .add (reg sourceCursor) (imm 1) (.direct wordSrc) :=
    loc ⟨1,by decide⟩
  have t1 : BoundedPath P ⟨entry+1,a⟩ ⟨entry+(1+1),b⟩ 1 B := by
    rw [←Nat.add_assoc]
    apply registerWrite_path get1 (x:=(start+1:ℕ)) (y:=1)
    · simp [ANTLocal.IntRAM.read,a,sourceCursor,wordWidth,src]
    · rfl
    · simp [arithmetic,Nat.cast_add] <;> omega
    · rfl
    · exact boundedPath_final t0
    · simpa only [Int.natAbs_natCast] using within
  have get2 : P.getD (entry+2) .halt=.arithmetic .add (reg bankReg) (imm 0) (.direct wordDst) :=
    loc ⟨2,by decide⟩
  have t2 : BoundedPath P ⟨entry+2,b⟩ ⟨entry+3,c⟩ 1 B := by
    apply registerWrite_path get2 (x:=(dst:ℤ)) (y:=0)
    · simp [ANTLocal.IntRAM.read,b,a,wordSrc,wordWidth,
        Function.update_of_ne (by omega : bankReg≠246),Function.update_of_ne (by omega : bankReg≠206),d]
    · rfl
    · simp [arithmetic]
    · rfl
    · exact boundedPath_final t1
    · simpa only [Int.natAbs_natCast] using dstBound
  have get3 : P.getD (entry+3) .halt=.arithmetic .add (reg wordWidth) (imm 0) (.direct wordLeft) :=
    loc ⟨3,by decide⟩
  have t3 : BoundedPath P ⟨entry+3,c⟩ ⟨entry+4,out⟩ 1 B := by
    apply registerWrite_path get3 (x:=(width:ℤ)) (y:=0)
    · simp [ANTLocal.IntRAM.read,c,b,a,wordWidth,wordSrc,wordDst]
    · rfl
    · simp [arithmetic]
    · rfl
    · exact boundedPath_final t2
    · simpa only [Int.natAbs_natCast] using widthBound
  refine ⟨out,boundedPath_trans (boundedPath_trans (boundedPath_trans t0 t1) t2) t3,?_,?_,?_,?_,?_⟩
  · simp [out,c,b,a,wordLeft,wordDst,wordSrc,wordWidth]
  · simp [out]
  · simp [out,c,b,wordLeft,wordDst,wordSrc]
  · simp [out,c,wordLeft,wordDst]
  · intro j keep
    simp only [ReadControl,wordControl,not_or] at keep
    simp [out,c,b,a,Function.update_of_ne keep.2.1,
      Function.update_of_ne keep.2.2.1,Function.update_of_ne keep.2.2.2.1,
      Function.update_of_ne keep.2.2.2.2]

def bumpInput : Instruction :=
  .arithmetic .add (reg wordSrc) (imm 1) (.direct sourceCursor)

def readIntegerCode (entry bankReg : ℕ) : Program :=
  readSetupCode bankReg ++ wordCopyCode (entry+4) ++ [bumpInput]

structure ReadIntegerLocated (P : Program) (entry bankReg : ℕ) : Prop where
  prep : ReadSetupLocated P entry bankReg
  copy : WordCopyLocated P (entry+4)
  bump : P.getD (entry+10) .halt=bumpInput

set_option maxHeartbeats 1500000 in
theorem read_integer_run (P : Program) (entry bankReg start dst B : ℕ) (x : ℕ) (xs : List ℤ)
    (m : Memory) (loc : ReadIntegerLocated P entry bankReg)
    (bankLo : 210 ≤ bankReg) (bankHi : bankReg < 246) (heapLo : 259 ≤ dst)
    (source : m sourceCursor=((start+1:ℕ):ℤ))
    (bank : m bankReg=(dst:ℤ))
    (sep : dst+(binaryDigits x).length ≤ start)
    (widthRoom : start+3+(binaryDigits x).length≤B)
    (raw : EncodedSuffix m start ((x:ℤ)::xs))
    (safe : StoreBound B m) :
    let w := (binaryDigits x).length
    ∃ out, BoundedPath P ⟨entry,m⟩ ⟨entry+11,out⟩ (6*w+6) B ∧
      out sourceCursor=((start+3+w:ℕ):ℤ) ∧ out wordWidth=(w:ℤ) ∧
      (∀ j, j < w → out (dst+j)=((binaryDigits x).getD j 0:ℤ)) ∧
      (∀ j, ¬ReadControl j → (j < dst ∨ dst+w≤j) → out j=m j) ∧
      EncodedSuffix out (start+2+w) xs := by
  let w := (binaryDigits x).length
  have atWidth : m (start+1)=(w:ℤ) := by
    simpa only [Int.natAbs_natCast] using sizeByte raw
  obtain ⟨u,startRun,savedWidth,count,rd,wr,keep⟩ :=
    read_setup_run P entry bankReg start w dst B m loc.prep bankLo bankHi source atWidth bank
      (by omega) safe
  obtain ⟨z,cp,nextSrc,_,_,bits,frame⟩ :=
    word_copy_run P (entry+4) (start+2) dst w B u loc.copy heapLo (by omega)
      (by omega) rd wr count (boundedPath_final startRun)
  let out := Function.update z sourceCursor ((start+3+w:ℕ):ℤ)
  have adj : start+3+w≤B := widthRoom
  have increment : BoundedPath P ⟨entry+10,z⟩ ⟨entry+11,out⟩ 1 B := by
    apply registerWrite_path loc.bump (x:=(start+2+w:ℕ)) (y:=1)
    · exact congrArg some nextSrc
    · rfl
    · simp [arithmetic,Nat.cast_add] <;> omega
    · rfl
    · exact boundedPath_final cp
    · simpa only [Int.natAbs_natCast] using adj
  have cpEnd : entry+4+6=entry+10 := by omega
  rw [cpEnd] at cp
  have same (j : ℕ) (excluded : ¬ReadControl j) (apart : j < dst ∨ dst+w≤j) : out j=m j := by
    have keepOut : j≠sourceCursor := fun l => excluded (.inl l)
    have keepWord : ¬wordControl j := fun h => excluded (.inr (.inr h))
    exact (Function.update_of_ne keepOut _ _).trans ((frame _ keepWord apart).trans (keep _ excluded))
  refine ⟨out,boundedPath_mono (boundedPath_trans (boundedPath_trans startRun cp) increment)
    (by change 4 + (6*w+1) + 1 ≤ 6*w+6; omega),by change out sourceCursor=((start+3+w:ℕ):ℤ); simp [out],?_,?_,same,?_⟩
  · have hold : ¬wordControl wordWidth := by simp [wordControl,wordWidth,wordSrc,wordDst,wordLeft]
    simpa only [out, Function.update_of_ne (show wordWidth≠sourceCursor by decide)] using
      (frame wordWidth hold (.inl (by change 206 < dst; omega))).trans savedWidth
  · intro j hj
    have high : 249 ≤ start+2+j := by omega
    rw [show out (dst+j)=z (dst+j) by
      simp [out,Function.update_of_ne (by change dst+j≠200;omega : dst+j≠sourceCursor)]]
    rw [bits j hj, keep _ (readControl_below high)]
    exact payload_binary_digit raw j hj
  · intro j lo hi
    have large : 249 ≤ start+2+w+j := by omega
    rw [same _ (readControl_below large) (.inr (by omega))]
    have e : (serializeInteger (x:ℤ)).length=2+w := by
      simp [serializeInteger,w] <;> omega
    have h := encodedSuffix_tail raw j lo hi
    rw [e] at h
    simpa only [Nat.add_assoc] using h

end CRT.SerialIO
end

@[expose] public section
namespace CRT.SerialIO

open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final registerWrite_path)
open ANT.Ch4.TwoSquaresMachine.Assembly (reg imm)

theorem read_integer_located_of_fetch {P : Program} {entry bank : ℕ}
    (fetch : ∀ j < 11, P.getD (entry+j) .halt=(readIntegerCode entry bank).getD j .halt) :
    ReadIntegerLocated P entry bank := by
  constructor
  · intro k
    have e := fetch k.val (by have := k.isLt;omega)
    obtain ⟨k,h⟩ := k
    interval_cases k <;> exact e
  · intro k
    have e := fetch (4+k.val) (by have := k.isLt;omega)
    rw [Nat.add_assoc]
    obtain ⟨k,h⟩ := k
    interval_cases k <;> exact e
  · exact fetch 10 (by decide)

theorem serializeInteger_length_nat (x : ℕ) :
    (serializeInteger (x:ℤ)).length=2+(binaryDigits x).length := by
  simp [serializeInteger] <;> omega

structure ReadRemaining (m : Memory) (start : ℕ) (xs : List ℤ) : Prop where
  cursor : m sourceCursor=((start+1:ℕ):ℤ)
  finish : m sourceEnd=((start+1+(payload xs).length:ℕ):ℤ)
  data : EncodedSuffix m start xs

theorem InputReady.remaining {xs : List ℤ} {m : Memory} (its : InputReady xs m) :
    ReadRemaining m (serialOffset (serialize xs).length+1) xs := by
  let D := serialOffset (serialize xs).length
  refine ⟨its.cursor,?_,?_⟩
  · have n : (serialize xs).length=(payload xs).length+1 := by simp [serialize,payload]
    have same : D + (serialize xs).length + 1 = D+1+1+(payload xs).length := by omega
    change m sourceEnd=((D+1+1+(payload xs).length:ℕ):ℤ)
    have v := its.finish
    change m sourceEnd=((D+(serialize xs).length+1:ℕ):ℤ) at v
    rw [same] at v
    exact v
  · intro j lo hi
    change m (D+1+j)=(payload xs).getD j 0
    rw [show D+1+j=D+(1+j) by omega]
    have n : (serialize xs).length=(payload xs).length+1 := by simp [serialize,payload]
    exact (its.image _ (by omega) (by omega)).trans (inputSuffix xs j lo hi)

theorem ReadRemaining.is_empty {m : Memory} {start : ℕ} {xs : List ℤ}
    (live : ReadRemaining m start xs) : m sourceCursor=m sourceEnd ↔ xs=[] := by
  rw [live.cursor,live.finish]
  constructor
  · intro eq
    have e := payload_len_at_least xs
    have len : xs.length=0 := by omega
    exact List.length_eq_zero_iff.mp len
  · rintro rfl
    simp [payload]

/-- The main loop may inspect the same cursor and end registers to dispatch
its exit. -/
theorem ReadRemaining.finished_iff {m : Memory} {start : ℕ} {xs : List ℤ}
    (live : ReadRemaining m start xs) : m sourceEnd ≤ m sourceCursor ↔ xs=[] := by
  rw [live.cursor,live.finish]
  constructor
  · intro atEnd
    have p := payload_len_at_least xs
    exact List.length_eq_zero_iff.mp (by omega)
  · rintro rfl
    simp [payload]

private theorem read_remaining_bound {m : Memory} {start x B : ℕ} {tail : List ℤ}
    (live : ReadRemaining m start ((x:ℤ)::tail)) (safe : StoreBound B m) :
    start+3+(binaryDigits x).length ≤ B := by
  have h := safe sourceEnd
  rw [live.finish,Int.natAbs_natCast] at h
  simp only [payload,List.flatMap_cons,List.length_append,serializeInteger_length_nat] at h
  omega

abbrev modulusWidth := 212

def saveModulusWidth : Instruction := .arithmetic .add (reg wordWidth) (imm 0) (.direct modulusWidth)

def readPairCode (entry modReg remReg : ℕ) : Program :=
  readIntegerCode entry modReg ++ [saveModulusWidth] ++ readIntegerCode (entry+12) remReg

structure PairLocated (P : Program) (entry modReg remReg : ℕ) : Prop where
  modulus : ReadIntegerLocated P entry modReg
  recordWidth : P.getD (entry+11) .halt=saveModulusWidth
  residue : ReadIntegerLocated P (entry+12) remReg

theorem pair_located_of_fetch {P : Program} {entry modReg remReg : ℕ}
    (fetch : ∀ j < 23, P.getD (entry+j) .halt=(readPairCode entry modReg remReg).getD j .halt) :
    PairLocated P entry modReg remReg := by
  constructor
  · apply read_integer_located_of_fetch
    intro j h
    exact (fetch j (by omega)).trans (by interval_cases j <;> rfl)
  · exact fetch 11 (by decide)
  · apply read_integer_located_of_fetch
    intro j h
    rw [Nat.add_assoc]
    exact (fetch (12+j) (by omega)).trans (by interval_cases j <;> rfl)

set_option maxHeartbeats 2000000 in
theorem read_pair_run (P : Program) (entry modReg remReg start a b B : ℕ) (modulus residue : ℕ)
    (tail : List ℤ) (m : Memory) (loc : PairLocated P entry modReg remReg)
    (regA : 210 ≤ modReg) (regAhi : modReg < 246)
    (regB : 210 ≤ remReg) (regBbelow : remReg < 212)
    (bankA : m modReg=(a:ℤ)) (bankB : m remReg=(b:ℤ))
    (heapA : 259 ≤ a) (heapB : 259 ≤ b)
    (sepA : a+(binaryDigits modulus).length ≤ start)
    (sepB : b+(binaryDigits residue).length ≤ start)
    (disjoint : a+(binaryDigits modulus).length ≤ b ∨ b+(binaryDigits residue).length ≤ a)
    (encoded : ReadRemaining m start ((modulus:ℤ)::(residue:ℤ)::tail)) (safe : StoreBound B m) :
    let wa := (binaryDigits modulus).length
    let wb := (binaryDigits residue).length
    ∃ out, BoundedPath P ⟨entry,m⟩ ⟨entry+23,out⟩ (6*wa+6*wb+13) B ∧
      out modulusWidth=(wa:ℤ) ∧ out wordWidth=(wb:ℤ) ∧
      ReadRemaining out (start+4+wa+wb) tail ∧
      (∀ j, j < wa → out (a+j)=((binaryDigits modulus).getD j 0:ℤ)) ∧
      (∀ j, j < wb → out (b+j)=((binaryDigits residue).getD j 0:ℤ)) ∧
      (∀ j, ¬ReadControl j → j≠modulusWidth → (j<a ∨ a+wa≤j) → (j<b ∨ b+wb≤j) → out j=m j) := by
  let wa := (binaryDigits modulus).length
  let wb := (binaryDigits residue).length
  obtain ⟨z,first,cursor,width,modDigits,modFrame,suffix⟩ :=
    read_integer_run P entry modReg start a B modulus ((residue:ℤ)::tail) m loc.modulus
      regA regAhi heapA encoded.cursor bankA sepA (read_remaining_bound encoded safe) encoded.data safe
  let s := Function.update z modulusWidth (wa:ℤ)
  have saved : BoundedPath P ⟨entry+11,z⟩ ⟨entry+12,s⟩ 1 B := by
    apply registerWrite_path loc.recordWidth (x:=(wa:ℤ)) (y:=0)
    · exact congrArg some width
    · rfl
    · simp [arithmetic]
    · rfl
    · exact boundedPath_final first
    · exact width ▸ boundedPath_final first wordWidth
  have sBank : s remReg=(b:ℤ) := by
    rw [show s remReg=z remReg by simp [s,Function.update_of_ne (by change remReg≠212;omega : remReg≠modulusWidth)]]
    exact (modFrame _ (readControl_bank regB (by omega)) (.inl (by omega))).trans bankB
  have sRemain : ReadRemaining s (start+2+wa) ((residue:ℤ)::tail) := by
    refine ⟨?_,?_,?_⟩
    · have h : start+3+wa=start+2+wa+1 := by omega
      rw [show s sourceCursor=z sourceCursor by simp [s,sourceCursor,modulusWidth]]
      rw [←h]
      exact cursor
    · have unchanged : z sourceEnd=m sourceEnd :=
        modFrame _ (by simp [ReadControl,wordControl,sourceEnd,sourceCursor,wordWidth,wordSrc,wordDst,wordLeft])
          (.inl (by change 201 < a; omega))
      rw [show s sourceEnd=z sourceEnd by simp [s,sourceEnd,modulusWidth],unchanged,encoded.finish]
      simp only [payload,List.flatMap_cons,List.length_append,serializeInteger_length_nat]
      push_cast
      dsimp [wa]
      omega
    · intro j lo hi
      rw [show s (start+2+wa+j) = z (start+2+wa+j) by
        simp [s,Function.update_of_ne (by change start+2+wa+j≠212;omega : start+2+wa+j≠modulusWidth)]]
      exact suffix j lo hi
  obtain ⟨out,second,lastCursor,lastWidth,remDigits,remFrame,lastSuffix⟩ :=
    read_integer_run P (entry+12) remReg (start+2+wa) b B residue tail s loc.residue
      regB (by omega) heapB sRemain.cursor sBank (by omega) (read_remaining_bound sRemain (boundedPath_final saved))
      sRemain.data (boundedPath_final saved)
  have final : entry+12+11=entry+23 := by omega
  rw [final] at second
  have sameStart : start+2+wa+2+wb=start+4+wa+wb := by omega
  have unchangedEnd : out sourceEnd=s sourceEnd :=
    remFrame _ (by simp [ReadControl,wordControl,sourceEnd,sourceCursor,wordWidth,wordSrc,wordDst,wordLeft])
      (.inl (by change 201 < b; omega))
  refine ⟨out,boundedPath_mono (boundedPath_trans (boundedPath_trans first saved) second)
    (by change (6*wa+6+1)+(6*wb+6)≤6*wa+6*wb+13; omega),?_,lastWidth,?_,?_,remDigits,?_⟩
  · change out modulusWidth=(wa:ℤ)
    rw [remFrame _ (readControl_bank (by decide) (by decide)) (.inl (by change 212 < b; omega))]
    simp [s]
  · rw [←sameStart]
    have cursorAt : start+2+wa+3+(binaryDigits residue).length=(start+2+wa+2+wb)+1 := by
      dsimp [wb]
      omega
    rw [cursorAt] at lastCursor
    refine ⟨lastCursor,?_,lastSuffix⟩
    rw [unchangedEnd,sRemain.finish]
    simp only [payload,List.flatMap_cons,List.length_append,serializeInteger_length_nat]
    push_cast
    dsimp [wb]
    omega
  · intro j jHi
    have jLarge : 249 ≤ a+j := by omega
    have outside : a+j < b ∨ b+wb≤a+j := by
      rcases disjoint with h|h <;> first | exact .inl (by omega) | exact .inr (by omega)
    rw [remFrame _ (readControl_below jLarge) outside]
    rw [show s (a+j)=z (a+j) by
      simp [s,Function.update_of_ne (by change a+j≠212;omega : a+j≠modulusWidth)]]
    exact modDigits j jHi
  · intro j noCtrl notWidth a' b'
    exact (remFrame _ noCtrl b').trans ((Function.update_of_ne notWidth _ _).trans (modFrame _ noCtrl a'))

end CRT.SerialIO
end

@[expose] public section
namespace CRT.SerialIO

open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision (binaryDigits_at binaryDigits_width)
open ANT.Ch4.AdaptiveDivision.StoreSafety
open CRT.BitRAM (bit bit_binary NaturalWord)

theorem decoded_naturalWord {m : Memory} {a n W : ℕ}
    (fits : (binaryDigits n).length ≤ W)
    (digits : ∀ j < (binaryDigits n).length, m (a+j)=((binaryDigits n).getD j 0:ℤ))
    (padding : ∀ j, (binaryDigits n).length ≤ j → j < W → m (a+j)=0) :
    NaturalWord m a W n := by
  let w := (binaryDigits n).length
  have size : n.size ≤ w := by dsimp [w]; rw [binaryDigits_width]; omega
  have small : NaturalWord m a w n := by
    refine ⟨(Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by decide) size),?_⟩
    intro j hj
    rw [digits j hj,binaryDigits_at]
    rfl
  exact small.pad fits padding

theorem read_pair_binaryHeap {before after : Memory} {a b x y T : ℕ}
    (old : BinaryHeap T before) :
    let wa := (binaryDigits x).length
    let wb := (binaryDigits y).length
    (∀ j, j < wa → after (a+j)=((binaryDigits x).getD j 0:ℤ)) →
    (∀ j, j < wb → after (b+j)=((binaryDigits y).getD j 0:ℤ)) →
    (∀ j, ¬ReadControl j → j≠modulusWidth → (j<a ∨ a+wa≤j) → (j<b ∨ b+wb≤j) → after j=before j) →
    BinaryHeap T after := by
  let wa := (binaryDigits x).length
  let wb := (binaryDigits y).length
  dsimp only
  intro first second frame i lo hi
  by_cases forA : a ≤ i ∧ i < a+wa
  · have atDigit := first (i-a) (by change i-a < wa; omega)
    rw [show a+(i-a)=i by omega,binaryDigits_at] at atDigit
    have e : after i=bit x (i-a) := atDigit
    rw [e]
    rcases bit_binary x (i-a) with h|h <;> simp [h]
  by_cases forB : b ≤ i ∧ i < b+wb
  · have atDigit := second (i-b) (by change i-b < wb; omega)
    rw [show b+(i-b)=i by omega,binaryDigits_at] at atDigit
    have e : after i=bit y (i-b) := atDigit
    rw [e]
    rcases bit_binary y (i-b) with h|h <;> simp [h]
  have boundA : i < a ∨ a+wa ≤ i := by omega
  have boundB : i < b ∨ b+wb ≤ i := by omega
  rw [frame i (readControl_below (by omega)) (by change i≠212;omega) boundA boundB]
  exact old i lo hi

end CRT.SerialIO
end

@[expose] public section
namespace CRT.BitRAM
open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (deterministicCode Instr)
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (registerWrite_path boundedPath_final)
open ANT.Ch4.ExtendedEuclid (occurs_seq)
open CRT.BinaryMerge CRT.SerialIO

def clearBank (j : ℕ) : Block :=
  stagedTransfer ⟨220+j,220+j,203⟩ true

theorem clearBank_run (P : Program) (pc S j : ℕ) (m : Memory)
    (index : j < 14) (loc : Occurs P pc (clearBank j)) (cal : CalibratedControls m S)
    (heap : BinaryHeap (heapEnd S) m) (safe : StoreBound (outerBound S) m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+9,out⟩ (4+6*widthFor S) (outerBound S) ∧
      NaturalWord out (bank S j) (widthFor S) 0 ∧ BinaryHeap (heapEnd S) out ∧
      (∀ i, 128 ≤ i → (i < bank S j ∨ bank S j+widthFor S ≤ i) → out i=m i) := by
  obtain ⟨out,did,zero,frame⟩ :=
    stagedTransfer_run P pc (bank S j) (bank S j) (widthFor S) (outerBound S) ⟨220+j,220+j,203⟩ m true loc
      (by change 128 ≤ 220+j; omega) (by change 128 ≤ 220+j; omega) (by change 128 ≤ 203; decide)
      (cal.bankAddr j index) (cal.bankAddr j index) cal.width (bank_lower _ _) (bank_lower _ _)
      (fitBank index le_rfl) (fitBank index le_rfl) (.inl le_rfl) safe
  have word : NaturalWord out (bank S j) (widthFor S) 0 :=
    NaturalWord.zero (fun i hi => by simpa using zero i hi)
  exact ⟨out,did,word,heap_after_word word frame heap,frame⟩

def pairBlock : Block :=
  ⟨23,fun pc => (readPairCode pc 210 211).map Instr.deterministic⟩

theorem pairBlock_located {P : Program} {pc : ℕ} (loc : Occurs P pc pairBlock) :
    PairLocated P pc 210 211 := by
  apply pair_located_of_fetch
  intro j small
  have t := loc ⟨j,small⟩
  have imp : deterministicCode (pairBlock.emit pc)=readPairCode pc 210 211 := by
    simp [pairBlock,deterministicCode,List.map_map,Function.comp_def]
  rwa [imp] at t

theorem ReadRemaining.underFrame {m out : Memory} {start S : ℕ} {xs : List ℤ}
    (source : ReadRemaining m start xs) (start_at : inputOffset S+1 ≤ start)
    (scalar : out sourceCursor=m sourceCursor ∧ out sourceEnd=m sourceEnd)
    (data : ∀ i, heapEnd S ≤ i → out i=m i) : ReadRemaining out start xs := by
  refine ⟨scalar.1.trans source.cursor,scalar.2.trans source.finish,?_⟩
  intro i lo hi
  have room := heap_before_raw S
  rw [data _ (by omega)]
  exact source.data i lo hi

structure LiveCRT (S : ℕ) (m : Memory) (state : Row) (rows : List Row) : Prop where
  controls : CalibratedControls m S
  heap : BinaryHeap (heapEnd S) m
  scratchBlank : ∀ i, 259 ≤ i → i < bank S 0 → m i=0
  modulus : NaturalWord m (bank S 0) (widthFor S) state.1
  value : NaturalWord m (bank S 1) (widthFor S) state.2
  zeroWord : NaturalWord m (bank S 13) (widthFor S) 0
  input : ∃ start, inputOffset S+1 ≤ start ∧ ReadRemaining m start (rowsInput rows)

theorem live_cursor {m : Memory} {S : ℕ} {s : Row} {rows : List Row}
    (state : LiveCRT S m s rows) :
    (m nextRowPointer < m endRowPointer ↔ rows ≠ []) := by
  obtain ⟨start,_,read⟩ := state.input
  have empty : rowsInput rows=[] ↔ rows=[] := by
    constructor
    · intro p
      have h := rowsInput_length rows
      rw [p,List.length_nil] at h
      exact List.length_eq_zero_iff.mp (by omega)
    · rintro rfl; rfl
  have stop := read.finished_iff.trans empty
  exact (not_le).symm.trans (not_congr stop)

end CRT.BitRAM
end

@[expose] public section
namespace CRT.BitRAM
open ANTLocal.IntRAM
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final)
open ANT.Ch4.ExtendedEuclid (occurs_seq)
open CRT.BinaryMerge

def dimensionWrites : List ControlWrite :=
  [⟨214,.add,reg 212,imm 1⟩,⟨215,.add,reg 212,imm 2⟩,⟨216,.mul,reg 214,imm 2⟩]

def inverseMoves : List (ℕ×ℕ) := [(180,222),(181,224),(182,226),(183,212)]

def sizeConfig : Block :=
  seq (controlTape dimensionWrites) (controlTape (copyWrites inverseMoves))

def SizeScratch (i : ℕ) : Prop :=
  i=180 ∨ i=181 ∨ i=182 ∨ i=183 ∨ i=214 ∨ i=215 ∨ i=216

structure Dimensions (m : Memory) (S h : ℕ) : Prop where
  hReg : m 212=(h:ℤ)
  remainder : m 214=((h+1:ℕ):ℤ)
  inverseWidth : m 215=((h+2:ℕ):ℤ)
  productWidth : m 216=((2*h+2:ℕ):ℤ)
  inverseM : m 180=(bank S 2:ℤ)
  inverseReduced : m 181=(bank S 4:ℤ)
  inverseDest : m 182=(bank S 6:ℤ)
  inverseH : m 183=(h:ℤ)

theorem sizeConfig_run (P : Program) (pc S h : ℕ) (m : Memory)
    (loc : Occurs P pc sizeConfig) (ctr : CalibratedControls m S)
    (head : m 212=(h:ℤ)) (hs : h ≤ S) (safe : StoreBound (outerBound S) m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+7,out⟩ 7 (outerBound S) ∧ Dimensions out S h ∧
      (∀ i, ¬SizeScratch i → out i=m i) := by
  let B := outerBound S
  let a := Function.update m 214 ((h+1:ℕ):ℤ)
  let b := Function.update a 215 ((h+2:ℕ):ℤ)
  let c := Function.update b 216 ((2*h+2:ℕ):ℤ)
  obtain ⟨first,second⟩ := occurs_seq loc rfl
  have capacity := inputs_in_bound S
  have limit : 2*h+2 ≤ B := by dsimp [B,inputOffset] at *; omega
  have steps : ControlTrace B dimensionWrites m c := by
    refine .next (x:=(h:ℤ)) (y:=1) (z:=((h+1:ℕ):ℤ)) ?_ rfl ?_ ?_ ?_
    · exact congrArg some head
    · simp [arithmetic]
    · simpa only [Int.natAbs_natCast] using (show h+1 ≤ B by omega)
    refine .next (x:=(h:ℤ)) (y:=2) (z:=((h+2:ℕ):ℤ)) ?_ rfl ?_ ?_ ?_
    · simp [ANTLocal.IntRAM.read,a,head]
    · simp [arithmetic] <;> norm_num
    · simpa only [Int.natAbs_natCast] using (show h+2 ≤ B by omega)
    refine .next (x:=((h+1:ℕ):ℤ)) (y:=2) (z:=((2*h+2:ℕ):ℤ)) ?_ rfl ?_ ?_ (.empty c)
    · simp [ANTLocal.IntRAM.read,b,a]
    · simp [arithmetic] <;> ring
    · simpa only [Int.natAbs_natCast] using limit
  have path : BoundedPath P ⟨pc,m⟩ ⟨pc+3,c⟩ 3 B :=
    controlTape_run P pc B dimensionWrites m c first steps safe
  have w212 : c 212=m 212 := rfl
  have w222 : c 222=m 222 := rfl
  have w224 : c 224=m 224 := rfl
  have w226 : c 226=m 226 := rfl
  have shape (p : ℕ×ℕ) (hp : p∈inverseMoves) : p.1 < 200 ∧ 200 ≤ p.2 := by
    simp only [inverseMoves,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨copy,cover⟩ := snapshotCopies_run P (pc+3) 200 B inverseMoves c second shape (boundedPath_final path)
  let out := snapshotMemory c inverseMoves c
  have d214 : out 214=((h+1:ℕ):ℤ) := by simp [out,inverseMoves,snapshotMemory,c,b,a]
  have d215 : out 215=((h+2:ℕ):ℤ) := by simp [out,inverseMoves,snapshotMemory,c,b]
  have d216 : out 216=((2*h+2:ℕ):ℤ) := by simp [out,inverseMoves,snapshotMemory,c]
  have modPtr : out 180=(bank S 2:ℤ) := by
    simpa [out,inverseMoves,snapshotMemory,w222] using ctr.bankAddr 2 (by decide)
  have remPtr : out 181=(bank S 4:ℤ) := by
    simpa [out,inverseMoves,snapshotMemory,w224] using ctr.bankAddr 4 (by decide)
  have outPtr : out 182=(bank S 6:ℤ) := by
    simpa [out,inverseMoves,snapshotMemory,w226] using ctr.bankAddr 6 (by decide)
  have d183 : out 183=(h:ℤ) := by
    simpa [out,inverseMoves,snapshotMemory,w212] using head
  have d212 : out 212=(h:ℤ) := by
    simpa [out,inverseMoves,snapshotMemory,w212] using head
  refine ⟨out,?_,⟨d212,d214,d215,d216,modPtr,remPtr,outPtr,d183⟩,?_⟩
  · have full := boundedPath_trans path copy
    simpa only [out,inverseMoves,List.length_cons,List.length_nil,←Nat.add_assoc,Nat.reduceAdd] using full
  · intro i ho
    have inv : i ∉ inverseMoves.map Prod.fst := by
      intro hit
      simp only [inverseMoves,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hit
      exact ho (by rcases hit with h|h|h|h <;> simp [SizeScratch,h])
    have size : i ∉ dimensionWrites.map ControlWrite.dst := by
      intro hit
      simp only [dimensionWrites,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hit
      exact ho (by rcases hit with h|h|h <;> simp [SizeScratch,h])
    exact (cover i inv).trans (steps.frame i size)

end CRT.BitRAM
end

@[expose] public section
namespace CRT.BitRAM
open ANTLocal.IntRAM
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (registerWrite_path boundedPath_final)
private theorem wide_update_bound {m : Memory} {i cap : ℕ} {x : ℤ}
    (M : StoreBound cap m) (X : x.natAbs ≤ cap) : StoreBound cap (Function.update m i x) := by
  intro j
  by_cases h : j=i
  · simpa [h] using X
  · simpa only [Function.update_of_ne h] using M j

private theorem transfer_any_cycle (P : Program) (pc src dst n cap : ℕ) (mem : Memory)
    (clear : Bool) (loc : TransferPlacement P pc clear) (positive : 0 < n)
    (srcIn : src+n ≤ 121 ∨ 124 ≤ src) (dstIn : dst+n ≤ 121 ∨ 124 ≤ dst)
    (roomSrc : src+n ≤ cap) (roomDst : dst+n ≤ cap)
    (s : mem cpFrom = (src:ℤ)) (d : mem cpTo = (dst:ℤ)) (k : mem cpLeft = (n:ℤ))
    (safe : StoreBound cap mem) :
    let val := if clear then 0 else mem src
    let one := Function.update mem dst val
    let two := Function.update one cpFrom ((src+1:ℕ):ℤ)
    let three := Function.update two cpTo ((dst+1:ℕ):ℤ)
    let out := Function.update three cpLeft ((n-1:ℕ):ℤ)
    BoundedPath P ⟨pc,mem⟩ ⟨pc,out⟩ 6 cap := by
  let val := if clear then 0 else mem src
  let one := Function.update mem dst val
  let two := Function.update one cpFrom ((src+1:ℕ):ℤ)
  let three := Function.update two cpTo ((dst+1:ℕ):ℤ)
  let out := Function.update three cpLeft ((n-1:ℕ):ℤ)
  have sk (j : ℕ) (middle : 121 ≤ j ∧ j ≤ 123) : one j = mem j :=
    Function.update_of_ne (by rcases dstIn with low|high <;> omega) ..
  have start : step P ⟨pc,mem⟩ = some ⟨pc+1,mem⟩ := by
    unfold step
    rw [loc.test]
    simp [ANTLocal.IntRAM.read,k,comparison,positive.ne']
  have valBound : val.natAbs ≤ cap := by cases clear <;> simp [val,safe src]
  have dest : address mem (.indirect cpTo) = some dst := by
    simp [address,d]
  have operand : ANTLocal.IntRAM.read mem (if clear then imm 0 else ind cpFrom) = some val := by
    cases clear <;> simp [ANTLocal.IntRAM.read,s,val]
  have first : BoundedPath P ⟨pc+1,mem⟩ ⟨pc+2,one⟩ 1 cap :=
    registerWrite_path loc.write operand rfl (by simp [arithmetic]) dest safe valBound
  have toSrc : BoundedPath P ⟨pc+2,one⟩ ⟨pc+3,two⟩ 1 cap := by
    apply registerWrite_path loc.source (m:=one) (x:=(src:ℤ)) (y:=1)
    · simp [ANTLocal.IntRAM.read,sk cpFrom (by decide),s]
    · rfl
    · simp [arithmetic]
    · rfl
    · exact wide_update_bound safe valBound
    · simpa only [Int.natAbs_natCast] using (show src+1 ≤ cap by omega)
  have toDst : BoundedPath P ⟨pc+3,two⟩ ⟨pc+4,three⟩ 1 cap := by
    apply registerWrite_path loc.target (m:=two) (x:=(dst:ℤ)) (y:=1)
    · simp [ANTLocal.IntRAM.read,two,sk cpTo (by decide),d]
    · rfl
    · simp [arithmetic]
    · rfl
    · exact boundedPath_final toSrc
    · simpa only [Int.natAbs_natCast] using (show dst+1 ≤ cap by omega)
  have dec : BoundedPath P ⟨pc+4,three⟩ ⟨pc+5,out⟩ 1 cap := by
    apply registerWrite_path loc.count (m:=three) (x:=(n:ℤ)) (y:=-1)
    · simp [ANTLocal.IntRAM.read,three,two,sk cpLeft (by decide),k]
    · rfl
    · simp [arithmetic,Int.natCast_sub (show 1 ≤ n by omega),sub_eq_add_neg]
    · rfl
    · exact boundedPath_final toDst
    · simpa only [Int.natAbs_natCast] using (show n-1 ≤ cap by omega)
  have jump : step P ⟨pc+5,out⟩ = some ⟨pc,out⟩ := by
    unfold step
    rw [loc.back]
    rfl
  exact boundedPath_trans (unchangedStep start safe) (boundedPath_trans first
    (boundedPath_trans toSrc (boundedPath_trans toDst
      (boundedPath_trans dec (unchangedStep jump (boundedPath_final dec))))))

set_option maxHeartbeats 1200000 in
theorem transfer_any_run (P : Program) (pc src dst n cap : ℕ) (mem : Memory) (clear : Bool)
    (loc : Occurs P pc (transfer clear)) (srcIn : src+n ≤ 121 ∨ 124 ≤ src) (dstIn : dst+n ≤ 121 ∨ 124 ≤ dst)
    (roomSrc : src+n ≤ cap) (roomDst : dst+n ≤ cap) (order : dst ≤ src ∨ src+n ≤ dst)
    (s : mem cpFrom = (src:ℤ)) (d : mem cpTo = (dst:ℤ)) (k : mem cpLeft = (n:ℤ))
    (safe : StoreBound cap mem) :
    ∃ out, BoundedPath P ⟨pc,mem⟩ ⟨pc+6,out⟩ (1+6*n) cap ∧
      out cpFrom=((src+n:ℕ):ℤ) ∧ out cpTo=((dst+n:ℕ):ℤ) ∧ out cpLeft=0 ∧
      (∀ i < n, out (dst+i)=if clear then 0 else mem (src+i)) ∧
      ∀ i, i ≠ cpFrom → i ≠ cpTo → i ≠ cpLeft → (i < dst ∨ dst+n ≤ i) → out i = mem i := by
  have places := transfer_placement loc
  induction n generalizing src dst mem with
  | zero =>
    have stop : step P ⟨pc,mem⟩=some ⟨pc+6,mem⟩ := by
      unfold step
      rw [places.test]
      simp [ANTLocal.IntRAM.read,k,comparison]
    exact ⟨mem,unchangedStep stop safe,by simpa using s,by simpa using d,by simpa using k,
      by omega,fun _ _ _ _ _ => rfl⟩
  | succ n ih =>
    let val := if clear then 0 else mem src
    let one := Function.update mem dst val
    let two := Function.update one cpFrom ((src+1:ℕ):ℤ)
    let three := Function.update two cpTo ((dst+1:ℕ):ℤ)
    let next := Function.update three cpLeft (n:ℤ)
    have path : BoundedPath P ⟨pc,mem⟩ ⟨pc,next⟩ 6 cap :=
      transfer_any_cycle P pc src dst (n+1) cap mem clear places (by omega) srcIn dstIn roomSrc roomDst s d k safe
    have nextFrom : next cpFrom=((src+1:ℕ):ℤ) := by simp [next,three,two]
    have nextTo : next cpTo=((dst+1:ℕ):ℤ) := by simp [next,three]
    have nextCount : next cpLeft=(n:ℤ) := by simp [next]
    have same (i : ℕ) (x : i ≠ cpFrom) (y : i ≠ cpTo) (z : i ≠ cpLeft) (h : i ≠ dst) :
        next i=mem i := by
      simp only [next,three,two,one,Function.update_of_ne x,Function.update_of_ne y,
        Function.update_of_ne z,Function.update_of_ne h]
    have first : next dst = val := by
      simp only [next,three,two,one,Function.update_of_ne (show dst ≠ cpFrom by change dst ≠ 121; omega),
        Function.update_of_ne (show dst ≠ cpTo by change dst ≠ 122; omega),Function.update_of_ne (show dst ≠ cpLeft by change dst ≠ 123; omega),
        Function.update_self]
    have separated : dst+1 ≤ src+1 ∨ src+1+n ≤ dst+1 := by omega
    obtain ⟨out,r,p₀,p₁,p₂,a,f⟩ := ih (src+1) (dst+1) next (by omega) (by omega)
      (by omega) (by omega) separated nextFrom nextTo nextCount (boundedPath_final path)
    have combined := boundedPath_trans path r
    refine ⟨out, boundedPath_mono combined (by omega), ?_, ?_, p₂, ?_, ?_⟩
    · simpa only [show src+1+n=src+(n+1) by omega] using p₀
    · simpa only [show dst+1+n=dst+(n+1) by omega] using p₁
    · intro i hi
      cases i with
      | zero => simpa [val] using (f dst (by change dst ≠ 121; omega) (by change dst ≠ 122; omega) (by change dst ≠ 123; omega) (.inl (by omega))).trans first
      | succ i =>
        have addrS : src+1+i=src+(i+1) := by omega
        have addrD : dst+1+i=dst+(i+1) := by omega
        rw [←addrD,a i (by omega),addrS,same _ (by change src+(i+1) ≠ 121; omega) (by change src+(i+1) ≠ 122; omega) (by change src+(i+1) ≠ 123; omega) (by omega)]
    · intro i x y z outside
      exact (f i x y z (by omega)).trans (same i x y z (by omega))


end CRT.BitRAM
end

@[expose] public section
namespace CRT.BinaryInverse

open ANTLocal.IntRAM
open ANT.Ch4
open ANT.Ch4.TwoSquaresMachine.Assembly
open ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine
open CRT.BitRAM CRT.BinaryMerge

structure MoveValue where
  place : Operand
  bias : ℤ

def MoveValue.at (dst : ℕ) (v : MoveValue) : ControlWrite := ⟨dst,.add,v.place,imm v.bias⟩

def fromReg (r : ℕ) (offset : ℤ := 0) : MoveValue := ⟨reg r,offset⟩
def fromNat (n : ℕ) : MoveValue := ⟨imm n,0⟩

/-- A three-register move whose source and target may also be scalar ranges. -/
def stagedMove (clear : Bool) (src dst size : MoveValue) : Block :=
  seq (controlTape [src.at cpFrom,dst.at cpTo,size.at cpLeft]) (transfer clear)

structure MoveFrame (m out : Memory) (src dst n : ℕ) (clear : Bool) : Prop where
  data : ∀ i < n, out (dst+i) = if clear then 0 else m (src+i)
  frame : ∀ i, i ≠ cpFrom → i ≠ cpTo → i ≠ cpLeft → (i < dst ∨ dst+n ≤ i) → out i=m i
  finalFrom : out cpFrom=((src+n:ℕ):ℤ)
  finalTo : out cpTo=((dst+n:ℕ):ℤ)
  finalCount : out cpLeft=0

theorem stagedMove_run (P : Program) (pc src dst n B : ℕ) (m : Memory) (clear : Bool)
    (a b c : MoveValue) (loc : Occurs P pc (stagedMove clear a b c))
    (aReady : ANTLocal.IntRAM.read m a.place=some ((src:ℤ)-a.bias))
    (bReady : ANTLocal.IntRAM.read (Function.update m cpFrom (src:ℤ)) b.place=some ((dst:ℤ)-b.bias))
    (cReady : ANTLocal.IntRAM.read
      (Function.update (Function.update m cpFrom (src:ℤ)) cpTo (dst:ℤ)) c.place=some ((n:ℤ)-c.bias))
    (srcIn : src+n ≤ 121 ∨ 124 ≤ src) (dstIn : dst+n ≤ 121 ∨ 124 ≤ dst)
    (srcRoom : src+n ≤ B) (dstRoom : dst+n ≤ B) (sep : dst≤src ∨ src+n ≤ dst)
    (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+9,out⟩ (4+6*n) B ∧ MoveFrame m out src dst n clear := by
  let mid := Function.update (Function.update (Function.update m cpFrom (src:ℤ)) cpTo (dst:ℤ)) cpLeft (n:ℤ)
  have updates : ControlTrace B [a.at cpFrom,b.at cpTo,c.at cpLeft] m mid := by
    refine .next (z := (src:ℤ)) aReady rfl ?_ (by simpa only [Int.natAbs_natCast] using (show src ≤ B by omega)) ?_
    · change some (((src:ℤ)-a.bias)+a.bias)=some (src:ℤ)
      simp
    refine .next (z := (dst:ℤ)) bReady rfl ?_ (by simpa only [Int.natAbs_natCast] using (show dst ≤ B by omega)) ?_
    · change some (((dst:ℤ)-b.bias)+b.bias)=some (dst:ℤ)
      simp
    refine .next (z := (n:ℤ)) cReady rfl ?_ (by simpa only [Int.natAbs_natCast] using (show n ≤ B by omega)) (.empty _)
    change some (((n:ℤ)-c.bias)+c.bias)=some (n:ℤ)
    simp
  obtain ⟨ctl,carry⟩ := ExtendedEuclid.occurs_seq loc (by rfl)
  have prep : BoundedPath P ⟨pc,m⟩ ⟨pc+3,mid⟩ 3 B := controlTape_run P pc B _ m mid ctl updates safe
  obtain ⟨out,ran,rx,ry,rz,data,frame⟩ := transfer_any_run P (pc+3) src dst n B mid clear carry
    srcIn dstIn srcRoom dstRoom sep (by simp [mid]) (by simp [mid]) (by simp [mid]) (boundedPath_final prep)
  have same (i : ℕ) (a : i ≠ cpFrom) (b : i ≠ cpTo) (c : i ≠ cpLeft) : mid i=m i := by
    simp only [mid,Function.update_of_ne a,Function.update_of_ne b,Function.update_of_ne c]
  have result : ∀ i < n, out (dst+i)=if clear then 0 else m (src+i) := by
    intro i hi
    rw [data i hi,same _ (by change src+i≠121;omega) (by change src+i≠122;omega)
      (by change src+i≠123;omega)]
  refine ⟨out,?_,⟨result,?_,rx,ry,rz⟩⟩
  · convert boundedPath_trans prep ran using 1 <;> omega
  · exact fun i ha hb hc hd => (frame i ha hb hc hd).trans (same i ha hb hc)

end CRT.BinaryInverse
end

@[expose] public section
namespace CRT.FramedCall

open ANTLocal.IntRAM

/-- The callee owns addresses through cut; the caller owns addresses above it. -/
def overlay (cut : ℕ) (localMem savedMem : Memory) : Memory :=
  fun i => if i ≤ cut then localMem i else savedMem i

def operandRegister : Operand → ℕ
  | .constant _ => 0
  | .direct register => register
  | .indirect register => register

def destinationRegister : Destination → ℕ
  | .direct register => register
  | .indirect register => register

/-- Bound all explicit registers and all local branch targets in an instruction. -/
def instructionFits (cut len : ℕ) : Instruction → Prop
  | .halt => True
  | .arithmetic _ a b dest =>
      operandRegister a ≤ cut ∧ operandRegister b ≤ cut ∧ destinationRegister dest ≤ cut
  | .branch _ a b q => operandRegister a ≤ cut ∧ operandRegister b ≤ cut ∧ q ≤ len

def returnInstruction (ret : ℕ) : Instruction :=
  .branch .eq (.constant 0) (.constant 0) ret

def link (base ret : ℕ) : Instruction → Instruction
  | .halt => returnInstruction ret
  | .branch cmp a b target => .branch cmp a b (base+target)
  | ins => ins

/-- The sentinel also links the source machine's implicit out-of-range halt. -/
def code (body : Program) (base ret : ℕ) : Program :=
  body.map (link base ret) ++ [returnInstruction ret]

def placed (caller body : Program) (base ret : ℕ) : Prop :=
  ∀ i < (code body base ret).length, caller.getD (base+i) .halt = (code body base ret).getD i .halt

def state (base cut : ℕ) (s : State) (saved : Memory) : State :=
  ⟨base+s.pc,overlay cut s.memory saved⟩

def Cells (cut : ℕ) (m : Memory) : Prop := ∀ i, (m i).natAbs ≤ cut

theorem fetch {caller body : Program} {base ret i : ℕ}
    (location : placed caller body base ret) (pc : i ≤ body.length) :
    caller.getD (base+i) .halt = link base ret (body.getD i .halt) := by
  have len : (code body base ret).length = body.length+1 := by simp [code]
  rw [location i (by omega)]
  by_cases inTape : i < body.length
  · have inMap : i < (body.map (link base ret)).length := by simpa using inTape
    simp only [code,List.getD_eq_getElem?_getD,List.getElem?_append_left inMap,List.getElem?_map]
    rw [List.getElem?_eq_getElem inTape]
    rfl
  · have atSentinel : i = body.length := by omega
    subst i
    have oh : body.getD body.length .halt = .halt :=
      List.getD_eq_default _ _ (by omega)
    rw [oh]
    have leftLen : (body.map (link base ret)).length ≤ body.length := by simp
    simp [code,link,List.getD_eq_getElem?_getD,List.getElem?_append_right leftLen]

private theorem integer_toNat_le_natAbs (z : ℤ) : z.toNat ≤ z.natAbs := by
  cases z <;> simp

theorem read_overlay {cut : ℕ} {m saved : Memory} {op : Operand}
    (w : operandRegister op ≤ cut) (cells : Cells cut m) :
    ANTLocal.IntRAM.read (overlay cut m saved) op = ANTLocal.IntRAM.read m op := by
  cases op with
  | constant v => rfl
  | direct i => simp [ANTLocal.IntRAM.read,overlay,show i ≤ cut from w]
  | indirect i =>
    have iCap : i ≤ cut := w
    have addrCap : (m i).toNat ≤ cut := (integer_toNat_le_natAbs _).trans (cells i)
    simp [ANTLocal.IntRAM.read,overlay,iCap,addrCap]

theorem address_overlay {cut : ℕ} {m saved : Memory} {dest : Destination}
    (w : destinationRegister dest ≤ cut) :
    address (overlay cut m saved) dest = address m dest := by
  cases dest with
  | direct i => rfl
  | indirect i => simp [address,overlay,show i ≤ cut from w]

theorem addressed_within {cut i : ℕ} {m : Memory} {dest : Destination}
    (w : destinationRegister dest ≤ cut) (cells : Cells cut m)
    (readAddr : address m dest = some i) : i ≤ cut := by
  cases dest with
  | direct target =>
    have atTarget : target = i := by simpa [address] using readAddr
    rw [← atTarget]
    exact w
  | indirect reg =>
    by_cases h : 0 ≤ m reg
    · have atTarget : (m reg).toNat = i := by simpa [address,h] using readAddr
      rw [← atTarget]
      exact (integer_toNat_le_natAbs _).trans (cells reg)
    · simp [address,h] at readAddr

theorem update_overlay {cut i : ℕ} {m saved : Memory} {x : ℤ} (atLow : i ≤ cut) :
    Function.update (overlay cut m saved) i x = overlay cut (Function.update m i x) saved := by
  funext j
  by_cases same : j=i
  · subst j
    simp [overlay,atLow]
  · by_cases low : j ≤ cut <;> simp [overlay,low,Function.update_of_ne same]

theorem step_call {caller body : Program} {base ret cut : ℕ} {s t : State} {saved : Memory}
    (location : placed caller body base ret) (pc : s.pc ≤ body.length)
    (fit : instructionFits cut body.length (body.getD s.pc .halt))
    (cells : Cells cut s.memory)
    (e : step body s = some t) :
    step caller (state base cut s saved) = some (state base cut t saved) ∧ t.pc ≤ body.length := by
  have inst := fetch location pc
  rw [step] at e ⊢
  change (match caller.getD (base+s.pc) .halt with
    | .halt => none
    | .arithmetic op left right dest => do
        let a ← ANTLocal.IntRAM.read (overlay cut s.memory saved) left
        let b ← ANTLocal.IntRAM.read (overlay cut s.memory saved) right
        let value ← arithmetic op a b
        let i ← address (overlay cut s.memory saved) dest
        return ⟨base+s.pc+1,Function.update (overlay cut s.memory saved) i value⟩
    | .branch op left right target => do
        let a ← ANTLocal.IntRAM.read (overlay cut s.memory saved) left
        let b ← ANTLocal.IntRAM.read (overlay cut s.memory saved) right
        return ⟨if comparison op a b then target else base+s.pc+1,overlay cut s.memory saved⟩) =
      some (state base cut t saved) ∧ t.pc ≤ body.length
  rw [inst]
  have next : s.pc+1 ≤ body.length := by
    by_contra h
    have stop : body.getD s.pc .halt = .halt := List.getD_eq_default _ _ (by omega)
    rw [stop] at e
    contradiction
  cases instr : body.getD s.pc .halt with
  | halt => rw [instr] at e; contradiction
  | arithmetic operation left right dest =>
    rw [instr] at e fit
    obtain ⟨la,rb,ad⟩ := fit
    simp only [link]
    rw [read_overlay la cells,read_overlay rb cells,address_overlay ad]
    cases l : ANTLocal.IntRAM.read s.memory left with
    | none => simp [l] at e
    | some x =>
      cases r : ANTLocal.IntRAM.read s.memory right with
      | none => simp [l,r] at e
      | some y =>
        cases v : arithmetic operation x y with
        | none => simp [l,r,v] at e
        | some z =>
          cases d : address s.memory dest with
          | none => simp [l,r,v,d] at e
          | some k =>
            simp [l,r,v,d] at e
            subst t
            have h := addressed_within ad cells d
            simp [l,r,v,d,state,update_overlay h,Nat.add_assoc,next]
  | branch operation left right target =>
    rw [instr] at e fit
    obtain ⟨la,rb,tar⟩ := fit
    simp only [link]
    rw [read_overlay la cells,read_overlay rb cells]
    cases l : ANTLocal.IntRAM.read s.memory left with
    | none => simp [l] at e
    | some x =>
      cases r : ANTLocal.IntRAM.read s.memory right with
      | none => simp [l,r] at e
      | some y =>
        cases cmp : comparison operation x y <;> simp [l,r,cmp] at e <;> subst t
        · simp [l,r,cmp,state,Nat.add_assoc,next]
        · simp [l,r,cmp,state,tar]

theorem run_call {caller body : Program} {base ret cut fuel : ℕ} {initial final : State}
    {saved : Memory}
    (location : placed caller body base ret)
    (pc : initial.pc ≤ body.length)
    (fit : ∀ i ≤ body.length, instructionFits cut body.length (body.getD i .halt))
    (safe : ∀ i ≤ fuel, ∀ s, run body initial i = some s → Cells cut s.memory)
    (exec : run body initial fuel = some final) :
    run caller (state base cut initial saved) fuel = some (state base cut final saved) ∧
      final.pc ≤ body.length := by
  induction fuel generalizing final with
  | zero =>
    change some initial=some final at exec
    cases exec
    exact ⟨rfl,pc⟩
  | succ i ih =>
    rw [run] at exec ⊢
    cases runAt : run body initial i with
    | none => simp [runAt] at exec
    | some s =>
      rw [runAt,Option.bind_some] at exec
      obtain ⟨runPrefix,previousPC⟩ := ih (fun j hj => safe j (by omega)) runAt
      rw [runPrefix,Option.bind_some]
      exact step_call location previousPC (fit _ previousPC) (safe _ (by omega) _ runAt) exec

theorem return_step {caller body : Program} {base ret cut : ℕ} {final : State} {saved : Memory}
    (location : placed caller body base ret) (pc : final.pc ≤ body.length)
    (halt : body.getD final.pc .halt = .halt) :
    step caller (state base cut final saved) = some ⟨ret,overlay cut final.memory saved⟩ := by
  have inst := fetch location pc
  rw [halt] at inst
  rw [step]
  change (match caller.getD (base+final.pc) .halt with
    | .halt => _
    | .arithmetic _ _ _ _ => _
    | .branch _ _ _ _ => _) = _
  rw [inst]
  rfl


theorem instructionFits_mono {L B len : ℕ} {op : Instruction} (h : L ≤ B)
    (fit : instructionFits L len op) : instructionFits B len op := by
  cases op with
  | halt => trivial
  | arithmetic o a b dest => exact ⟨fit.1.trans h,fit.2.1.trans h,fit.2.2.trans h⟩
  | branch cmp a b target => exact ⟨fit.1.trans h,fit.2.1.trans h,fit.2.2⟩

instance (cut len : ℕ) (op : Instruction) : Decidable (instructionFits cut len op) := by
  cases op <;> unfold instructionFits <;> infer_instance

theorem instructionFits_fetch {p : Program} {cut i : ℕ}
    (finite : (p.all fun op => decide (instructionFits cut p.length op)) = true) :
    instructionFits cut p.length (p.getD i .halt) := by
  by_cases hi : i < p.length
  · have ok : decide (instructionFits cut p.length p[i]) = true :=
      List.all_eq_true.mp finite _ (List.getElem_mem hi)
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
    exact of_decide_eq_true ok
  · rw [List.getD_eq_default _ _ (by omega)]
    trivial

/-- Link the local tape against the next instruction after its sentinel. -/
def block (body : Program) : ANT.Ch4.TwoSquaresMachine.Assembly.Block :=
  ⟨body.length+1,fun base =>
    (code body base (base+(body.length+1))).map ANTLocal.RandomIntRAM.Instr.deterministic⟩

theorem block_placed {caller body : Program} {base : ℕ}
    (loc : ANT.Ch4.TwoSquaresMachine.Timing.Occurs caller base (block body)) :
    placed caller body base (base+(body.length+1)) := by
  intro i hi
  have small : i < (block body).length := by simpa [code,block] using hi
  have atInstruction := loc ⟨i,small⟩
  simpa [block,ANTLocal.RandomIntRAM.deterministicCode,List.map_map,Function.comp_def] using atInstruction

/-- Replay a bounded local execution in the caller, return in one more step,
and preserve the caller memory outside the local cut. -/
theorem bounded_return {caller body : Program} {base ret cut ticks B : ℕ}
    {initial final : State} {callerMemory : Memory}
    (location : placed caller body base ret)
    (entry : initial.pc ≤ body.length)
    (fit : ∀ i ≤ body.length, instructionFits cut body.length (body.getD i .halt))
    (low : ∀ i ≤ cut, initial.memory i=callerMemory i)
    (room : cut≤B) (callerSafe : Cells B callerMemory)
    (work : ANT.Ch4.AdaptiveDivision.StoreSafety.BoundedPath body initial final ticks cut)
    (halt : body.getD final.pc .halt=.halt) :
    ∃ out, ANT.Ch4.AdaptiveDivision.StoreSafety.BoundedPath caller
      ⟨base+initial.pc,callerMemory⟩ ⟨ret,out⟩ (ticks+1) B ∧
      (∀ i≤cut, out i=final.memory i) ∧
      (∀ i, cut < i → out i=callerMemory i) := by
  obtain ⟨fuel,cost,execution,bounds⟩ := work
  have start : state base cut initial callerMemory=⟨base+initial.pc,callerMemory⟩ := by
    unfold state
    congr 1
    funext i
    by_cases hi : i≤cut
    · simp [overlay,hi,low i hi]
    · simp [overlay,hi]
  obtain ⟨calculated,lastPC⟩ := run_call location entry fit bounds execution (saved:=callerMemory)
  rw [start] at calculated
  let out := overlay cut final.memory callerMemory
  have returned : run caller ⟨base+initial.pc,callerMemory⟩ (fuel+1)=some ⟨ret,out⟩ := by
    rw [run,calculated,Option.bind_some]
    exact return_step location lastPC halt
  have memSafe (m : Memory) (safe : Cells cut m) : Cells B (overlay cut m callerMemory) := by
    intro i
    by_cases hi : i≤cut
    · simpa [overlay,hi] using (safe i).trans room
    · simpa [overlay,hi] using callerSafe i
  refine ⟨out,⟨fuel+1,by omega,returned,?_⟩,?_,?_⟩
  · intro elapsed he actual runAt
    by_cases localTime : elapsed≤fuel
    · have how : fuel=elapsed+(fuel-elapsed) := by omega
      have split := execution
      rw [how,ANT.Ch4.AdaptiveDivision.euclid_run_add] at split
      cases h : run body initial elapsed with
      | none => simp [h] at split
      | some m =>
        obtain ⟨same,_⟩ := run_call location entry fit (fun j hj => bounds j (by omega)) h (saved:=callerMemory)
        rw [start,runAt] at same
        cases same
        exact memSafe _ (bounds _ localTime _ h)
    · have endTime : elapsed=fuel+1 := by omega
      rw [endTime,returned] at runAt
      cases runAt
      exact memSafe _ (bounds _ le_rfl _ execution)
  · intro i hi
    simp [out,overlay,hi]
  · intro i hi
    simp [out,overlay,not_le.mpr hi]

end CRT.FramedCall
end

@[expose] public section
namespace CRT.BinaryInverse

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (deterministicCode)
open ANT.Ch4
open ANT.Ch4.TwoSquaresMachine.Assembly
open ANT.Ch4.TwoSquaresMachine.Multiplication
open ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.AdaptiveDivision hiding BoundedPath
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine
open ANT.Ch4.InverseReadout

/-- Normalize the selected coefficient without serializing it over caller registers. -/
def selectInverseBlock : Block :=
  blocks [put span (reg coeffWidth), put scanRemainder (reg invMagnitudePtr),
    skipOn .eq (reg invSign) (imm 0)
      (seq (combine true invModulusPtr invMagnitudePtr invScratchPtr)
        (put scanRemainder (reg invScratchPtr)))]

theorem selectInverse_run (P : Program) (pc a b d w n magnitude B : ℕ) (m : Memory)
    (negative : Bool) (loc : Occurs P pc selectInverseBlock)
    (width : m coeffWidth=(w:ℤ)) (sign : m invSign=(if negative then 1 else 0))
    (modulus : InverseWord m invModulusPtr a w (n:ℤ))
    (coefficient : InverseWord m invMagnitudePtr b w (magnitude:ℤ))
    (dest : m invScratchPtr=(d:ℤ))
    (aboveA : 64 ≤ a) (aboveB : 64 ≤ b) (aboveD : 73 ≤ d)
    (apartA : compatibleWords a d w) (apartB : compatibleWords b d w)
    (valueLe : magnitude ≤ n) (safe : StoreBound B m)
    (room : a+w ≤ B ∧ b+w ≤ B ∧ d+w ≤ B) :
    ∃ out p, BoundedPath P ⟨pc,m⟩ ⟨pc+21,out⟩ (7+15*w) B ∧
      (p=b ∨ p=d) ∧ out span=(w:ℤ) ∧
      InverseWord out scanRemainder p w ((if negative then n-magnitude else magnitude : ℕ):ℤ) := by
  have f0 : P.getD pc .halt=.arithmetic .add (reg coeffWidth) (imm 0) (.direct span) := by
    have atZero : P.getD (pc+0) .halt=.arithmetic .add (reg coeffWidth) (imm 0) (.direct span) :=
      loc ⟨0,by decide⟩
    simpa only [Nat.add_zero] using atZero
  have f1 : P.getD (pc+1) .halt=.arithmetic .add (reg invMagnitudePtr) (imm 0) (.direct scanRemainder) :=
    loc ⟨1,by decide⟩
  have f2 : P.getD (pc+2) .halt=.branch .eq (reg invSign) (imm 0) (pc+21) :=
    loc ⟨2,by decide⟩
  have f20 : P.getD (pc+20) .halt=.arithmetic .add (reg invScratchPtr) (imm 0) (.direct scanRemainder) :=
    loc ⟨20,by decide⟩
  have comb : Occurs P (pc+3) (combine true invModulusPtr invMagnitudePtr invScratchPtr) :=
    ExtendedEuclid.assembly_slice P pc 3 selectInverseBlock
      (combine true invModulusPtr invMagnitudePtr invScratchPtr) loc rfl rfl (by decide) rfl
  let s := Function.update m span (w:ℤ)
  let u := Function.update s scanRemainder (b:ℤ)
  have writeW : BoundedPath P ⟨pc,m⟩ ⟨pc+1,s⟩ 1 B :=
    registerWrite_path f0 (congrArg some width) rfl (by simp [arithmetic]) rfl safe
      (by simp; omega)
  have bAddr : s invMagnitudePtr=(b:ℤ) := by simpa [s] using coefficient.addr
  have writeB : BoundedPath P ⟨pc+1,s⟩ ⟨pc+2,u⟩ 1 B :=
    registerWrite_path f1 (congrArg some bAddr) rfl (by simp [arithmetic]) rfl
      (boundedPath_final writeW) (by simp; omega)
  have initial := boundedPath_trans writeW writeB
  have unchanged (i : ℕ) (hi : i ≠ span) (hj : i ≠ scanRemainder) : u i=m i := by
    simp only [u,s,Function.update_of_ne hi,Function.update_of_ne hj]
  have um : InverseWord u invModulusPtr a w (n:ℤ) :=
    inverseWord_framed modulus (unchanged _ (by decide) (by decide))
      (fun i hi => unchanged _ (by change a+i ≠ 5;omega) (by change a+i ≠ 32;omega))
  have uc : InverseWord u invMagnitudePtr b w (magnitude:ℤ) :=
    inverseWord_framed coefficient (unchanged _ (by decide) (by decide))
      (fun i hi => unchanged _ (by change b+i ≠ 5;omega) (by change b+i ≠ 32;omega))
  have uSign : u invSign=(if negative then 1 else 0) :=
    (unchanged _ (by decide) (by decide)).trans sign
  have uDest : u invScratchPtr=(d:ℤ) := (unchanged _ (by decide) (by decide)).trans dest
  have uWidth : u span=(w:ℤ) := by simp [u,s]
  by_cases posSign : negative=false
  · subst negative
    have jump : step P ⟨pc+2,u⟩ = some ⟨pc+21,u⟩ := by
      rw [step,f2]
      simp [ANTLocal.IntRAM.read,comparison,uSign]
    have all := boundedPath_trans initial (unchangedStep jump (boundedPath_final initial))
    exact ⟨u,b,boundedPath_mono all (by omega),.inl rfl,uWidth,
      ⟨by simp [u],uc.bits,uc.value_eq⟩⟩
  · have negSign : negative=true := by cases negative <;> simp_all
    subst negative
    have jump : step P ⟨pc+2,u⟩=some ⟨pc+3,u⟩ := by
      rw [step,f2]
      simp [ANTLocal.IntRAM.read,comparison,uSign]
    have fit : 0 ≤ (n:ℤ)-(magnitude:ℤ) ∧ (n:ℤ)-(magnitude:ℤ)<(2:ℤ)^w := by
      have nb := (inverseWord_range um.bits).2
      rw [um.value_eq] at nb
      have lower : (magnitude:ℤ) ≤ (n:ℤ) := by exact_mod_cast valueLe
      exact ⟨sub_nonneg.mpr lower, (sub_le_self _ (Int.natCast_nonneg magnitude)).trans_lt nb⟩
    obtain ⟨v,diff,newWord,frame⟩ :=
      inverseWord_combine true P (pc+3) invModulusPtr invMagnitudePtr invScratchPtr
        a b d w B u n magnitude comb (by decide) (by decide) (by decide)
        (by change 68<d;omega) (by change 69<d;omega) (by change 72<d;omega)
        (by omega) (by omega) um uc uDest uWidth apartA apartB (boundedPath_final initial) room fit
    have diff' : BoundedPath P ⟨pc+3,u⟩ ⟨pc+20,v⟩ (3+15*w) B := by
      simpa only [Nat.add_assoc,Nat.reduceAdd] using diff
    let out := Function.update v scanRemainder (d:ℤ)
    have final : BoundedPath P ⟨pc+20,v⟩ ⟨pc+21,out⟩ 1 B :=
      registerWrite_path f20 (congrArg some newWord.addr) rfl (by simp [arithmetic]) rfl
        (boundedPath_final diff) (by simp; omega)
    have ow : out span=(w:ℤ) := by
      simp only [out,Function.update_of_ne (by decide : span ≠ scanRemainder)]
      exact (frame _ (by unfold combineWorkRegister; decide) (.inl (by change 5<d;omega))).trans uWidth
    have same : ∀ i < w, out (d+i)=v (d+i) := by
      intro i hi
      simp only [out,Function.update_of_ne (by change d+i ≠ 32;omega)]
    have finalWord : InverseWord out scanRemainder d w ((n-magnitude:ℕ):ℤ) := by
      refine ⟨by simp [out],fun i hi => by rw [same i hi]; exact newWord.bits i hi,?_⟩
      rw [Int.natCast_sub valueLe]
      have tmp : InverseWord out invScratchPtr d w (if true then (n:ℤ)-magnitude else (n:ℤ)+magnitude) :=
        inverseWord_framed newWord (Function.update_of_ne (by decide) ..) same
      simpa using tmp.value_eq
    have all := boundedPath_trans initial (boundedPath_trans
      (unchangedStep jump (boundedPath_final initial)) (boundedPath_trans diff' final))
    exact ⟨out,d,boundedPath_mono all (by omega),.inr rfl,ow,finalWord⟩

/-- Enter the checked inverse core at pc 21 with prepared binary banks.
After selecting the canonical inverse word, halt without touching output bytes. -/
def inverseWordTape : Program :=
  positiveInverseBody.take 208 ++ deterministicCode (selectInverseBlock.emit 208) ++ [.halt]

set_option maxHeartbeats 2900000 in
set_option maxRecDepth 13000 in
private theorem inverseWord_locations :
    Occurs inverseWordTape 21 inverseSetupBlock ∧
    Occurs inverseWordTape 36 inverseInitCopy ∧
    Occurs inverseWordTape 53 inverseInitDigit ∧
    InverseLoopLocations inverseWordTape 54 ∧
    Occurs inverseWordTape 208 selectInverseBlock := by
  refine ⟨?_,?_,?_,⟨rfl,rfl,rfl,?_,?_,rfl⟩,?_⟩
  all_goals exact ExtendedEuclid.placed_slice _ _ _ rfl rfl rfl

set_option maxHeartbeats 2300000 in
/-- This call returns a physical binary word representing the canonical inverse. -/
theorem inverse_at_word (n b : ℕ) (m : Memory) (positive : 0 < b) (order : b < n)
    (B : ℕ)
    (r : RoundReady m (259+2*(n.size+2)) (259+(n.size+2)) 259 n b)
    (safe : StoreBound B m) (room : 259+15*(n.size+2) ≤ B)
    (binary : ∀ i, 259 ≤ i → 0 ≤ m i ∧ m i ≤ 1)
    (clear : ∀ i, 259+3*(n.size+2) ≤ i → m i=0) :
    let W := n.size+2
    ∃ out p, BoundedPath inverseWordTape ⟨21,m⟩ ⟨229,out⟩ (4096*(bitLength (n:ℤ))^2) B ∧
      259 ≤ p ∧ p+W ≤ 259+15*W ∧
      out span=(W:ℤ) ∧ InverseWord out scanRemainder p W (inverseMod n b) := by
  let W := n.size+2
  let c := runMagnitudes n b 0 1 true
  obtain ⟨setUp,copy,one,loopSite,select⟩ := inverseWord_locations
  have banks : TripleBanks (259+2*W) (259+W) 259 W := by
    constructor <;> omega
  obtain ⟨start,init,live⟩ := initialized_inverse_state inverseWordTape 21 n b B m order.le
    setUp copy one r banks room safe binary clear
  obtain ⟨res,a',b',u',p',v',z',last,loop,ready⟩ :=
    fullInverseLoop_run inverseWordTape 54 n W B n b (259+2*W) (259+W) 259
      (259+9*W) (259+10*W) (259+11*W) 0 1 true start loopSite live order le_rfl le_rfl room (by simp)
  have formula := inverseMod_from_positive_magnitude n b positive order
  change 0<c.1 ∧ 2*c.1≤n ∧ inverseMod n b =
    (if c.2 then ((n-c.1:ℕ):ℤ) else (c.1:ℤ)) at formula
  have mag : c.1≤n := by have h := formula.2.1;omega
  have coefficient : InverseWord res invMagnitudePtr p' W (c.1:ℤ) :=
    ⟨ready.coeff.previous,ready.coeff.previousBits,ready.coeff.previousValue⟩
  have pb := ready.mags.pHi
  have pl := ready.mags.pLo
  obtain ⟨out,p,selected,idx,ow,result⟩ :=
    selectInverse_run inverseWordTape 208 (259+8*W) p' (259+13*W) W n c.1 B res c.2
      select ready.coeff.width ready.coeff.sign ready.modulus coefficient ready.destination
      (by omega) (by omega) (by omega) (.inr (.inl (by omega))) (.inr (.inl (by omega)))
      mag ready.safe ⟨by omega,by omega,by omega⟩
  have output : InverseWord out scanRemainder p W (inverseMod n b) := by
    rw [formula.2.2]
    by_cases hc : c.2 = true <;> simpa [hc] using result
  have total := boundedPath_trans init (boundedPath_trans loop selected)
  have solve := inverseLoopClock_quadratic 38 41 W n b 3 order.le
    (show W≤3*bitLength (n:ℤ) by
      rw [bitLength_nat_pos _ (positive.trans order)]
      have hn := Nat.size_pos.mpr (positive.trans order)
      dsimp [W]
      omega)
  have len1 : 1 ≤ bitLength (n:ℤ) := Nat.le_max_left _ _
  have len2 : bitLength (n:ℤ) ≤ (bitLength (n:ℤ))^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have ws : W ≤ 3*bitLength (n:ℤ) := by
    rw [bitLength_nat_pos _ (positive.trans order)]
    have hn := Nat.size_pos.mpr (positive.trans order)
    dsimp [W]
    omega
  refine ⟨out,p,boundedPath_mono total (by omega),?_,?_,ow,output⟩
  · rcases idx with rfl|rfl <;> omega
  · rcases idx with rfl|rfl <;> omega

theorem inverseWordTape_halt : inverseWordTape.getD 229 .halt = .halt := by rfl

end CRT.BinaryInverse
end

@[expose] public section
namespace CRT.BinaryInverse

open ANTLocal.IntRAM
open ANT.Ch4
open ANT.Ch4.TwoSquaresMachine.Assembly
open ANT.Ch4.TwoSquaresMachine.Multiplication
open ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.AdaptiveDivision hiding BoundedPath
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine

def inverseCut (n : ℕ) : ℕ := 264+16*(n.size+2)

abbrev inverseCallBlock : Block := FramedCall.block inverseWordTape

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
theorem inverseWordTape_safe_fetch (n i : ℕ) :
    FramedCall.instructionFits (inverseCut n) inverseWordTape.length (inverseWordTape.getD i .halt) := by
  have checked :
      (inverseWordTape.all fun op => decide (FramedCall.instructionFits 295 inverseWordTape.length op)) = true := by
    decide
  exact FramedCall.instructionFits_mono (show 295 ≤ inverseCut n by unfold inverseCut; omega)
    (FramedCall.instructionFits_fetch checked)

theorem inverseWordTape_len : inverseWordTape.length=230 := by rfl

/-- Call the checked inverse from prepared words. The entire caller-owned
high area survives, and the returned word keeps width n.size+2. -/
theorem inverse_call (P : Program) (base n b B : ℕ) (m : Memory)
    (site : Occurs P base inverseCallBlock)
    (positive : 0 < b) (order : b < n)
    (input : RoundReady m (259+2*(n.size+2)) (259+(n.size+2)) 259 n b)
    (room : inverseCut n ≤ B) (safe : StoreBound B m)
    (localSafe : ∀ i ≤ inverseCut n, (m i).natAbs ≤ inverseCut n)
    (binary : ∀ i, 259 ≤ i → i ≤ inverseCut n → 0 ≤ m i ∧ m i ≤ 1)
    (clear : ∀ i, 259+3*(n.size+2) ≤ i → i ≤ inverseCut n → m i=0) :
    let W := n.size+2
    ∃ out p, BoundedPath P ⟨base+21,m⟩ ⟨base+231,out⟩ (4096*(bitLength (n:ℤ))^2+1) B ∧
      259 ≤ p ∧ p+W ≤ 259+15*W ∧ out span=(W:ℤ) ∧
      InverseWord out scanRemainder p W (inverseMod n b) ∧
      (∀ i, inverseCut n < i → out i=m i) := by
  let W := n.size+2
  let cut := inverseCut n
  let localMem := FramedCall.overlay cut m (fun _ => 0)
  have cutEq : cut = 264+16*W := rfl
  have low (i : ℕ) (hi : i ≤ cut) : localMem i = m i := by
    simp [localMem,FramedCall.overlay,hi]
  have high (i : ℕ) (hi : cut < i) : localMem i = 0 := by
    simp [localMem,FramedCall.overlay,not_le.mpr hi]
  have localReady : RoundReady localMem (259+2*W) (259+W) 259 n b := by
    have geometry : BankWindow (259+2*W) (259+W) 259 W := by constructor <;> omega
    apply roundReady_frame input geometry order.le le_rfl
    intro i range
    apply low
    rcases range with ⟨_,hi⟩|⟨_,hi⟩ <;> omega
  have capacity : StoreBound cut localMem := by
    intro i
    by_cases hi : i ≤ cut
    · rw [low i hi]
      exact localSafe i hi
    · rw [high i (by omega)]
      simp
  have bin (i : ℕ) (lo : 259 ≤ i) : 0 ≤ localMem i ∧ localMem i ≤ 1 := by
    by_cases hi : i ≤ cut
    · rw [low i hi]
      exact binary i lo hi
    · simp [high i (by omega)]
  have empty (i : ℕ) (lo : 259+3*W ≤ i) : localMem i=0 := by
    by_cases hi : i ≤ cut
    · exact (low i hi).trans (clear i lo hi)
    · exact high i (by omega)
  obtain ⟨result,p,execute,pLo,pHi,width,word⟩ :=
    inverse_at_word n b localMem positive order cut localReady capacity (by omega) bin empty
  obtain ⟨out,ran,newLow,newHigh⟩ :=
    FramedCall.bounded_return (FramedCall.block_placed site)
      (initial:=⟨21,localMem⟩) (final:=⟨229,result⟩)
      (by change 21 ≤ inverseWordTape.length; rw [inverseWordTape_len]; decide)
      (fun i _ => inverseWordTape_safe_fetch n i) low room safe execute inverseWordTape_halt
  have output : InverseWord out scanRemainder p W (inverseMod n b) :=
    inverseWord_framed word (newLow _ (by change 32 ≤ cut;omega))
      (fun i hi => newLow _ (by omega))
  refine ⟨out,p,?_,pLo,pHi,(newLow _ (by change 5 ≤ cut;omega)).trans width,output,newHigh⟩
  simpa only [inverseWordTape_len,Nat.reduceAdd] using ran

end CRT.BinaryInverse
end

@[expose] public section
namespace CRT.BinaryInverse

open ANTLocal.IntRAM
open ANT.Ch4
open ANT.Ch4.TwoSquaresMachine.Assembly
open ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine
open CRT.BitRAM

abbrev savedControlBaseReg := 124
abbrev inverseModulusSource := 180
abbrev inverseResidueSource := 181
abbrev inverseOutputTarget := 182
abbrev inverseModulusWidth := 183

def localStashBase (n : ℕ) : ℕ := inverseCut n+1

def untouchedScalar (i : ℕ) : Prop := i < 121 ∨ 125 ≤ i ∧ i < 259

def computeStash (alreadyWide : Bool) : Block :=
  blocks [ar .mul savedControlBaseReg (reg (if alreadyWide then span else inverseModulusWidth)) (imm 16),
    bump savedControlBaseReg (if alreadyWide then 265 else 297)]

theorem computeStash_run (P : Program) (pc x B : ℕ) (m : Memory) (wide : Bool)
    (loc : Occurs P pc (computeStash wide))
    (value : m (if wide then span else inverseModulusWidth)=x)
    (room : 16*x+(if wide then 265 else 297) ≤ B) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+2,out⟩ 2 B ∧
      out savedControlBaseReg=((16*x+(if wide then 265 else 297):ℕ):ℤ) ∧
      ∀ i, i ≠ savedControlBaseReg → out i=m i := by
  let b := if wide then (265:ℕ) else 297
  let u := Function.update m savedControlBaseReg ((16*x:ℕ):ℤ)
  let out := Function.update u savedControlBaseReg ((16*x+b:ℕ):ℤ)
  have f0 : P.getD pc .halt=.arithmetic .mul (reg (if wide then span else inverseModulusWidth))
      (imm 16) (.direct savedControlBaseReg) := by
    have f : P.getD (pc+0) .halt = .arithmetic .mul (reg (if wide then span else inverseModulusWidth))
        (imm 16) (.direct savedControlBaseReg) := loc ⟨0,by cases wide <;> decide⟩
    simpa only [Nat.add_zero] using f
  have f1 : P.getD (pc+1) .halt = .arithmetic .add (reg savedControlBaseReg) (imm b) (.direct savedControlBaseReg) := by
    cases wide <;> exact loc ⟨1,by decide⟩
  have first : BoundedPath P ⟨pc,m⟩ ⟨pc+1,u⟩ 1 B :=
    registerWrite_path f0 (congrArg some value) rfl (by simp [arithmetic,Int.natCast_mul,mul_comm])
      rfl safe (by simpa only [Int.natAbs_natCast] using (show 16*x ≤ B by omega))
  have v : u savedControlBaseReg = ((16*x:ℕ):ℤ) := by simp [u]
  have second : BoundedPath P ⟨pc+1,u⟩ ⟨pc+2,out⟩ 1 B :=
    registerWrite_path f1 (congrArg some v) rfl (by simp [arithmetic,Int.natCast_add])
      rfl (boundedPath_final first) (by simpa only [Int.natAbs_natCast] using room)
  exact ⟨out,boundedPath_trans first second,by simp [out,b],fun i hi => by simp [out,u,hi]⟩

def saveFirst : Block := stagedMove false (fromNat 0) (fromReg savedControlBaseReg) (fromNat 121)
def saveSecond : Block := stagedMove false (fromNat 125) (fromReg savedControlBaseReg 125) (fromNat 134)

/-- Copy the caller's scalar registers into a nearby high scratch range. -/
def saveControls : Block := seq (computeStash false) (seq saveFirst saveSecond)

structure SaveFrame (before out : Memory) (s : ℕ) : Prop where
  base : out savedControlBaseReg = (s:ℤ)
  contents : ∀ i, untouchedScalar i → out (s+i)=before i
  retained : ∀ i, untouchedScalar i → out i=before i
  high : ∀ i, 259 ≤ i → (i < s ∨ s+259 ≤ i) → out i=before i

set_option maxHeartbeats 950000 in
theorem saveControls_run (P : Program) (pc n B : ℕ) (m : Memory)
    (loc : Occurs P pc saveControls) (width : m inverseModulusWidth=(n.size:ℤ))
    (room : localStashBase n+259 ≤ B) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+20,out⟩ 1540 B ∧
      SaveFrame m out (localStashBase n) := by
  let s := localStashBase n
  have sEq : s=16*n.size+297 := by simp [s,localStashBase,inverseCut]; omega
  have shigh : 259 ≤ s := by omega
  obtain ⟨setup,tail⟩ := ExtendedEuclid.occurs_seq loc rfl
  obtain ⟨first,second⟩ := ExtendedEuclid.occurs_seq tail rfl
  obtain ⟨u,address,pathAddr,initKeep⟩ :=
    computeStash_run P pc n.size B m false setup width (by simp; omega) safe
  have us : u savedControlBaseReg=(s:ℤ) := by simpa [sEq] using pathAddr
  obtain ⟨v,write1,f1⟩ := stagedMove_run P (pc+2) 0 s 121 B u false
    (fromNat 0) (fromReg savedControlBaseReg) (fromNat 121) first
    (by simp [fromNat,ANTLocal.IntRAM.read])
    (by simp [fromReg,ANTLocal.IntRAM.read,us])
    (by simp [fromNat,ANTLocal.IntRAM.read])
    (.inl (by decide)) (.inr (by omega)) (by omega) (by omega) (.inr (by omega))
    (boundedPath_final address)
  have vKeep (i : ℕ) (h : untouchedScalar i) : v i=m i := by
    rcases h with a|⟨a,b⟩ <;>
      exact (f1.frame _ (by change i ≠ 121; omega) (by change i ≠ 122; omega) (by change i ≠ 123; omega) (.inl (by omega))).trans
        (initKeep _ (by change i ≠ 124; omega))
  have vs : v savedControlBaseReg=(s:ℤ) :=
    (f1.frame _ (by decide) (by decide) (by decide) (.inl (by change 124 < s;omega))).trans us
  obtain ⟨out,write2,f2⟩ := stagedMove_run P (pc+11) 125 (s+125) 134 B v false
    (fromNat 125) (fromReg savedControlBaseReg 125) (fromNat 134) second
    (by simp [fromNat,ANTLocal.IntRAM.read])
    (by simp [fromReg,ANTLocal.IntRAM.read,vs,Int.natCast_add])
    (by simp [fromNat,ANTLocal.IntRAM.read])
    (.inr (by decide)) (.inr (by omega)) (by omega) (by omega) (.inr (by omega))
    (boundedPath_final write1)
  have whole := boundedPath_trans address (boundedPath_trans write1 write2)
  have frame2 (i : ℕ) (hi : 259 ≤ i ∨ untouchedScalar i ∨ i=savedControlBaseReg)
      (safe : i < s+125 ∨ s+259 ≤ i) : out i=v i := by
    have offsets : i < s+125 ∨ s+125+134 ≤ i := by omega
    rcases hi with h|h|h
    · exact f2.frame _ (by change i ≠ 121;omega) (by change i ≠ 122;omega) (by change i ≠ 123;omega) offsets
    · rcases h with h|⟨h,k⟩ <;>
        exact f2.frame _ (by change i ≠ 121;omega) (by change i ≠ 122;omega) (by change i ≠ 123;omega) offsets
    · subst i
      exact f2.frame _ (by decide) (by decide) (by decide) offsets
  refine ⟨out,whole,⟨(frame2 _ (.inr (.inr rfl)) (.inl (by change 124 < s+125;omega))).trans vs,?_,?_,?_⟩⟩
  · intro i hi
    rcases hi with h|⟨low,high⟩
    · rw [frame2 _ (.inl (by omega)) (.inl (by omega)),f1.data i h]
      simpa using initKeep i (by change i ≠ 124;omega)
    · have thenIndex : s+i=s+125+(i-125) := by omega
      rw [thenIndex,f2.data _ (by omega)]
      rw [show 125+(i-125)=i by omega]
      exact vKeep _ (.inr ⟨low,high⟩)
  · intro i hi
    have low : i < 259 := by rcases hi with h|⟨h,k⟩ <;> omega
    exact (frame2 _ (.inr (.inl hi)) (.inl (by omega))).trans (vKeep i hi)
  · intro i hi o
    have one : i < s ∨ s+121 ≤ i := by omega
    have two : i < s+125 ∨ s+259 ≤ i := by omega
    exact (frame2 _ (.inl hi) two).trans ((f1.frame _ (by change i ≠ 121;omega)
      (by change i ≠ 122;omega) (by change i ≠ 123;omega) one).trans
      (initKeep _ (by change i ≠ 124;omega)))

def restoreFirst : Block := stagedMove false (fromReg savedControlBaseReg) (fromNat 0) (fromNat 121)
def restoreSecond : Block := stagedMove false (fromReg savedControlBaseReg 125) (fromNat 125) (fromNat 134)
def zeroStash : Block := stagedMove true (fromReg savedControlBaseReg) (fromReg savedControlBaseReg) (fromNat 259)

def restoreControls : Block := seq restoreFirst (seq restoreSecond zeroStash)

structure RestoreFrame (inMem out original : Memory) (s : ℕ) : Prop where
  restored : ∀ i, untouchedScalar i → out i=original i
  erased : ∀ i < 259, out (s+i)=0
  high : ∀ i, 259 ≤ i → (i < s ∨ s+259 ≤ i) → out i=inMem i

set_option maxHeartbeats 1000000 in
theorem restoreControls_run (P : Program) (pc s B : ℕ) (m original : Memory)
    (loc : Occurs P pc restoreControls) (base : m savedControlBaseReg=(s:ℤ))
    (contents : ∀ i, untouchedScalar i → m (s+i)=original i)
    (lo : 259 ≤ s) (room : s+259 ≤ B) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+27,out⟩ 3096 B ∧ RestoreFrame m out original s := by
  obtain ⟨first,tail⟩ := ExtendedEuclid.occurs_seq loc rfl
  obtain ⟨second,third⟩ := ExtendedEuclid.occurs_seq tail rfl
  obtain ⟨u,a,fa⟩ := stagedMove_run P pc s 0 121 B m false
    (fromReg savedControlBaseReg) (fromNat 0) (fromNat 121) first
    (by simp [fromReg,ANTLocal.IntRAM.read,base]) (by simp [fromNat,ANTLocal.IntRAM.read])
    (by simp [fromNat,ANTLocal.IntRAM.read]) (.inr (by omega)) (.inl (by decide))
    (by omega) (by omega) (.inl (by omega)) safe
  have uf (i : ℕ) (h : 124 ≤ i) : u i=m i :=
    fa.frame _ (by change i ≠ 121;omega) (by change i ≠ 122;omega) (by change i ≠ 123;omega) (.inr (by omega))
  have us : u savedControlBaseReg=(s:ℤ) := (uf _ (by decide)).trans base
  obtain ⟨v,b,fb⟩ := stagedMove_run P (pc+9) (s+125) 125 134 B u false
    (fromReg savedControlBaseReg 125) (fromNat 125) (fromNat 134) second
    (by simp [fromReg,ANTLocal.IntRAM.read,us,Int.natCast_add]) (by simp [fromNat,ANTLocal.IntRAM.read])
    (by simp [fromNat,ANTLocal.IntRAM.read]) (.inr (by omega)) (.inr (by decide))
    (by omega) (by omega) (.inl (by omega)) (boundedPath_final a)
  have vs : v savedControlBaseReg=(s:ℤ) :=
    (fb.frame _ (by decide) (by decide) (by decide) (.inl (by decide))).trans us
  obtain ⟨out,c,fc⟩ := stagedMove_run P (pc+18) s s 259 B v true
    (fromReg savedControlBaseReg) (fromReg savedControlBaseReg) (fromNat 259) third
    (by simp [fromReg,ANTLocal.IntRAM.read,vs]) (by simp [fromReg,ANTLocal.IntRAM.read,vs])
    (by simp [fromNat,ANTLocal.IntRAM.read]) (.inr (by omega)) (.inr (by omega))
    room room (.inl le_rfl) (boundedPath_final b)
  have whole := boundedPath_trans a (boundedPath_trans b c)
  refine ⟨out,whole,⟨?_,fun i hi => by simpa using fc.data i hi,?_⟩⟩
  · intro i hi
    have old : v i=original i := by
      rcases hi with low|⟨lower,upper⟩
      · rw [fb.frame _ (by change i ≠ 121;omega) (by change i ≠ 122;omega)
          (by change i ≠ 123;omega) (.inl (by omega))]
        simpa using (fa.data i low).trans (contents i (.inl low))
      · have hi' : i-125 < 134 := by omega
        have aidx : 125+(i-125)=i := by omega
        have bidx : s+125+(i-125)=s+i := by omega
        have data : v i = u (s+i) := by simpa [aidx,bidx] using fb.data (i-125) hi'
        exact data.trans ((uf _ (by omega)).trans (contents i (.inr ⟨lower,upper⟩)))
    rw [fc.frame _ (by rcases hi with h|⟨h,k⟩ <;> change i ≠ 121 <;> omega)
      (by rcases hi with h|⟨h,k⟩ <;> change i ≠ 122 <;> omega)
      (by rcases hi with h|⟨h,k⟩ <;> change i ≠ 123 <;> omega)
      (.inl (by rcases hi with h|⟨h,k⟩ <;> omega))]
    exact old
  · intro i hi apart
    rw [fc.frame _ (by change i ≠ 121;omega) (by change i ≠ 122;omega) (by change i ≠ 123;omega) apart,
      fb.frame _ (by change i ≠ 121;omega) (by change i ≠ 122;omega) (by change i ≠ 123;omega) (.inr (by omega)),
      uf _ (by omega)]

end CRT.BinaryInverse
end

@[expose] public section
namespace CRT.BinaryInverse

open ANTLocal.IntRAM
open ANT.Ch4
open ANT.Ch4.TwoSquaresMachine.Assembly
open ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.AdaptiveDivision hiding BoundedPath
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine
open ANT.Ch4.InverseReadout
open CRT.BitRAM CRT.BinaryMerge

def trimInput : List ControlWrite :=
  [ControlWrite.copy scanRemainder inverseResidueSource,
    ⟨scanWidth,.add,reg inverseModulusWidth,imm 1⟩]

def loadInverseModulus : Block :=
  stagedMove false (fromReg inverseModulusSource) (fromNat 259) (fromReg inverseModulusWidth)

def loadInverseResidue : Block :=
  stagedMove false (fromReg inverseResidueSource) (fromReg inverseModulusWidth 261)
    (fromReg inverseModulusWidth 1)

def inverseEntrySetup : List ControlWrite :=
  [⟨scanRemainder,.mul,reg inverseModulusWidth,imm 2⟩,
    ⟨scanRemainder,.add,reg scanRemainder,imm 263⟩,
    ⟨scanDivisor,.add,reg inverseModulusWidth,imm 261⟩,
    ControlWrite.literal scanNumerator 259,
    ControlWrite.copy numeratorWidth inverseModulusWidth,
    ControlWrite.copy divisorWidth trimmedWidth]

def fillInverse : Block :=
  seq (controlTape trimInput) (seq trimBlock (seq loadInverseModulus
    (seq loadInverseResidue (controlTape inverseEntrySetup))))

structure FillFrame (before out : Memory) (n b : ℕ) : Prop where
  ready : RoundReady out (259+2*(n.size+2)) (259+(n.size+2)) 259 n b
  binary : ∀ i, 259 ≤ i → i ≤ inverseCut n → 0 ≤ out i ∧ out i ≤ 1
  scratchZero : ∀ i, 259+3*(n.size+2) ≤ i → i ≤ inverseCut n → out i=0
  high : ∀ i, inverseCut n < i → out i=before i

set_option maxHeartbeats 1900000 in
set_option maxRecDepth 12000 in
theorem fillInverse_run (P : Program) (pc n b srcN srcR B : ℕ) (m : Memory)
    (loc : Occurs P pc fillInverse)
    (nReg : m inverseModulusSource=(srcN:ℤ)) (bReg : m inverseResidueSource=(srcR:ℤ))
    (wReg : m inverseModulusWidth=(n.size:ℤ))
    (nBits : NaturalWord m srcN n.size n)
    (bBits : NaturalWord m srcR (n.size+1) b)
    (order : b < n) (srcNA : inverseCut n < srcN) (srcRA : inverseCut n < srcR)
    (srcNB : srcN+n.size ≤ B) (srcRB : srcR+n.size+1 ≤ B)
    (room : inverseCut n ≤ B) (safe : StoreBound B m)
    (blank : ∀ i, 259 ≤ i → i ≤ inverseCut n → m i=0) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+33,out⟩ (30+18*(n.size+2)) B ∧ FillFrame m out n b := by
  let M := n.size
  let W := M+2
  let cut := inverseCut n
  have cutEq : cut=264+16*W := rfl
  let R := 259+W
  let A := 259+2*W
  let m1 := Function.update m scanRemainder (srcR:ℤ)
  let m2 := Function.update m1 scanWidth ((M+1:ℕ):ℤ)
  have trimCtl : ControlTrace B trimInput m m2 := by
    unfold trimInput
    refine ControlTrace.next (z:=(srcR:ℤ)) (congrArg some bReg) rfl (by simp [arithmetic,ControlWrite.copy])
      (by simpa only [Int.natAbs_natCast] using (show srcR ≤ B by omega)) ?_
    refine ControlTrace.next (x:=(M:ℤ)) (z:=((M+1:ℕ):ℤ)) ?_ rfl (by simp [arithmetic])
      (by simpa only [Int.natAbs_natCast] using (show M+1 ≤ B by omega)) (.empty _)
    simp [ANTLocal.IntRAM.read,ControlWrite.copy,m1,wReg,M]
  have slots := ExtendedEuclid.occurs_seq loc rfl
  have more := ExtendedEuclid.occurs_seq slots.2 rfl
  have finish := ExtendedEuclid.occurs_seq more.2 rfl
  have last := ExtendedEuclid.occurs_seq finish.2 rfl
  have trimPrep : BoundedPath P ⟨pc,m⟩ ⟨pc+2,m2⟩ 2 B :=
    controlTape_run P pc B trimInput m m2 slots.1 trimCtl safe
  have m2R : m2 scanRemainder=(srcR:ℤ) := by simp [m2,m1]
  have m2W : m2 scanWidth=((M+1:ℕ):ℤ) := by simp [m2]
  have m2Outside (i : ℕ) (cond : 64 ≤ i) : m2 i=m i := by
    simp only [m2,m1,Function.update_of_ne (by change i ≠ 32;omega),
      Function.update_of_ne (by change i ≠ 35;omega)]
  have m2Bits : NaturalWord m2 srcR (M+1) b :=
    bBits.transport (fun i hi => m2Outside _ (by omega))
  obtain ⟨trimmed,trim,exactWidth,trimFrame⟩ :=
    trimBlock_bounded P (pc+2) srcR (M+1) b B m2 more.1 (by omega) m2R m2W m2Bits.value
      m2Bits.binary (boundedPath_final trimPrep) (by omega)
  have unchanged (i : ℕ) (cond : 64 ≤ i) : trimmed i=m i :=
    (trimFrame _ (by change i ≠ 19;omega) (by change i ≠ 39;omega)).trans (m2Outside i cond)
  have stN : trimmed inverseModulusSource=(srcN:ℤ) := (unchanged _ (by decide)).trans nReg
  have stR : trimmed inverseResidueSource=(srcR:ℤ) := (unchanged _ (by decide)).trans bReg
  have stW : trimmed inverseModulusWidth=(M:ℤ) := (unchanged _ (by decide)).trans wReg
  obtain ⟨withN,loaded,loadN⟩ := stagedMove_run P (pc+9) srcN 259 M B trimmed false
    (fromReg inverseModulusSource) (fromNat 259) (fromReg inverseModulusWidth) finish.1
    (by simp [fromReg,ANTLocal.IntRAM.read,stN]) (by simp [fromNat,ANTLocal.IntRAM.read])
    (by simp [fromReg,ANTLocal.IntRAM.read,stW])
    (.inr (by omega)) (.inr (by decide)) (by omega) (by omega) (.inl (by omega)) (boundedPath_final trim)
  have currentN (i : ℕ) (hi : i < M) : withN (259+i)=bit n i := by
    rw [loadN.data i hi,if_neg (by decide : ¬ false = true),unchanged _ (by omega)]
    exact nBits.digits i hi
  have noN (i : ℕ) (off : i < 259 ∨ 259+M ≤ i)
      (i1 : i ≠ cpFrom) (i2 : i ≠ cpTo) (i3 : i ≠ cpLeft) : withN i=trimmed i :=
    loadN.frame i i1 i2 i3 off
  have withNR : withN inverseResidueSource=(srcR:ℤ) :=
    (noN _ (.inl (by decide)) (by decide) (by decide) (by decide)).trans stR
  have withNW : withN inverseModulusWidth=(M:ℤ) :=
    (noN _ (.inl (by decide)) (by decide) (by decide) (by decide)).trans stW
  obtain ⟨withBoth,filled,loadB⟩ := stagedMove_run P (pc+18) srcR R (M+1) B withN false
    (fromReg inverseResidueSource) (fromReg inverseModulusWidth 261)
    (fromReg inverseModulusWidth 1) last.1
    (by simp [fromReg,ANTLocal.IntRAM.read,withNR])
    (by simp [fromReg,ANTLocal.IntRAM.read,withNW,show R=M+261 by dsimp [R,W];omega,Int.natCast_add])
    (by simp [fromReg,ANTLocal.IntRAM.read,withNW,Int.natCast_add])
    (.inr (by omega)) (.inr (by dsimp [R];omega)) (by omega) (by dsimp [R];omega)
    (.inl (by dsimp [R];omega)) (boundedPath_final loaded)
  have bOnly (i : ℕ) (off : i < R ∨ R+(M+1) ≤ i) (other : i < 121 ∨ 124 ≤ i) : withBoth i=withN i :=
    loadB.frame _ (by change i ≠ 121;omega) (by change i ≠ 122;omega) (by change i ≠ 123;omega) off
  have keepOldWidth (r : ℕ) (h : r=inverseModulusWidth ∨ r=trimmedWidth) : withBoth r=trimmed r := by
    have small : r < 259 := by rcases h with rfl|rfl <;> decide
    have away : r < 121 ∨ 124 ≤ r := by rcases h with rfl|rfl <;> decide
    exact (bOnly _ (.inl (by dsimp [R];omega)) away).trans
      (noN _ (.inl small) (by change r ≠ 121;omega) (by change r ≠ 122;omega) (by change r ≠ 123;omega))
  have oldW : withBoth inverseModulusWidth=(M:ℤ) := (keepOldWidth _ (.inl rfl)).trans stW
  have oldD : withBoth trimmedWidth=(b.size:ℤ) := (keepOldWidth _ (.inr rfl)).trans exactWidth
  let z1 := Function.update withBoth scanRemainder ((2*M:ℕ):ℤ)
  let z2 := Function.update z1 scanRemainder (A:ℤ)
  let z3 := Function.update z2 scanDivisor (R:ℤ)
  let z4 := Function.update z3 scanNumerator 259
  let z5 := Function.update z4 numeratorWidth (M:ℤ)
  let out := Function.update z5 divisorWidth (b.size:ℤ)
  have setupTrace : ControlTrace B inverseEntrySetup withBoth out := by
    unfold inverseEntrySetup
    refine ControlTrace.next (z:=((2*M:ℕ):ℤ)) (congrArg some oldW) rfl ?_
      (by simpa only [Int.natAbs_natCast] using (show 2*M ≤ B by omega)) ?_
    · simp [arithmetic,Int.natCast_mul,mul_comm]
    refine ControlTrace.next (x:=((2*M:ℕ):ℤ)) (z:=(A:ℤ)) (by simp [ANTLocal.IntRAM.read,z1]) rfl ?_
      (by simpa only [Int.natAbs_natCast] using (show A ≤ B by dsimp [A];omega)) ?_
    · have e : A=2*M+263 := by dsimp [A,W];omega
      simp [arithmetic,e,Int.natCast_add]
    refine ControlTrace.next (x:=(M:ℤ)) (z:=(R:ℤ)) (by simp [ANTLocal.IntRAM.read,z2,z1,oldW]) rfl ?_
      (by simpa only [Int.natAbs_natCast] using (show R ≤ B by dsimp [R];omega)) ?_
    · have e : R=M+261 := by dsimp [R,W];omega
      simp [arithmetic,e,Int.natCast_add]
    refine ControlTrace.literal (by change 259 ≤ B;omega) ?_
    refine ControlTrace.next (x:=(M:ℤ)) (z:=(M:ℤ)) (by simp [ANTLocal.IntRAM.read,ControlWrite.copy,z4,z3,z2,z1,oldW])
      rfl (by simp [ControlWrite.copy,arithmetic])
      (by simpa only [Int.natAbs_natCast] using (show M ≤ B by omega)) ?_
    refine ControlTrace.next (x:=(b.size:ℤ)) (z:=(b.size:ℤ)) (by simp [ANTLocal.IntRAM.read,ControlWrite.copy,z5,z4,z3,z2,z1,oldD])
      rfl (by simp [ControlWrite.copy,arithmetic]) ?_ (.empty _)
    simpa only [Int.natAbs_natCast] using (show b.size ≤ B from (Nat.size_le_size order.le).trans (by omega))
  have final : BoundedPath P ⟨pc+27,withBoth⟩ ⟨pc+33,out⟩ 6 B :=
    controlTape_run P (pc+27) B _ withBoth out last.2 setupTrace (boundedPath_final filled)
  have highFinal (i : ℕ) (lo : 259 ≤ i) : out i=withBoth i :=
    setupTrace.frame i (by simp [inverseEntrySetup,ControlWrite.copy,ControlWrite.literal,
      scanRemainder,scanDivisor,scanNumerator,numeratorWidth,divisorWidth]; omega)
  have bothN (i : ℕ) (hi : i < M) : out (259+i)=bit n i := by
    rw [highFinal _ (by omega),bOnly _ (.inl (by dsimp [R];omega)) (.inr (by omega))]
    exact currentN i hi
  have bothB (i : ℕ) (hi : i < M+1) : out (R+i)=bit b i := by
    rw [highFinal _ (by dsimp [R];omega),loadB.data i hi,if_neg (by decide : ¬ false = true),
      noN _ (.inr (by omega)) (by change srcR+i ≠ 121;omega) (by change srcR+i ≠ 122;omega)
        (by change srcR+i ≠ 123;omega),unchanged _ (by omega)]
    exact bBits.digits i hi
  have untouched (i : ℕ) (lo : 259 ≤ i) (hN : 259+M ≤ i)
      (hB : i < R ∨ R+(M+1) ≤ i) : out i=m i := by
    rw [highFinal _ lo,bOnly _ hB (.inr (by omega)),noN _ (.inr hN)
      (by change i ≠ 121;omega) (by change i ≠ 122;omega) (by change i ≠ 123;omega),unchanged _ (by omega)]
  have paddedN : NaturalWord out 259 W n :=
    (⟨nBits.fits,bothN⟩ : NaturalWord out 259 M n).pad (by dsimp [W];omega)
      (fun i lo hi => (untouched _ (by omega) (by omega) (.inl (by dsimp [R];omega))).trans
        (blank _ (by omega) (by omega)))
  have paddedB : NaturalWord out R W b :=
    (⟨bBits.fits,bothB⟩ : NaturalWord out R (M+1) b).pad (by dsimp [W];omega)
      (fun i lo hi => (untouched _ (by dsimp [R];omega) (by dsimp [R];omega) (.inr (by omega))).trans
        (blank _ (by dsimp [R];omega) (by dsimp [R];omega)))
  have read : RoundReady out A R 259 n b := by
    refine ⟨?_,?_,?_,?_,?_,paddedN.digits,?_⟩
    · simp [out,z5,z4,z3,z2]
    · simp [out,z5,z4,z3]
    · simp [out,z5,z4]
    · simp [out,z5,M]
    · simp [out]
    · intro i hi
      exact paddedB.digits i (by have h := Nat.size_le_size order.le; dsimp [W];omega)
  have linked := boundedPath_trans trimPrep (boundedPath_trans trim
    (boundedPath_trans loaded (boundedPath_trans filled final)))
  refine ⟨out,boundedPath_mono linked (by dsimp [W,M];omega),⟨read,?_,?_,?_⟩⟩
  · intro i lo hi
    by_cases inN : i < 259+M
    · have idx : 259+(i-259)=i := by omega
      have cell := bothN (i-259) (by omega)
      rw [idx] at cell
      rw [cell]
      rcases bit_binary n (i-259) with h|h <;> simp [h]
    · by_cases inB : R ≤ i ∧ i < R+(M+1)
      · have idx : R+(i-R)=i := by omega
        have cell := bothB (i-R) (by omega)
        rw [idx] at cell
        rw [cell]
        rcases bit_binary b (i-R) with h|h <;> simp [h]
      · rw [untouched i lo (by omega) (by omega),blank i lo hi]
        decide
  · intro i lo hi
    exact (untouched i (by omega) (by omega) (.inr (by dsimp [R];omega))).trans (blank i (by omega) hi)
  · intro i hi
    exact untouched i (by omega) (by omega) (.inr (by dsimp [R];omega))

end CRT.BinaryInverse
end

@[expose] public section
namespace CRT.BinaryInverse

open ANTLocal.IntRAM
open ANT.Ch4
open ANT.Ch4.TwoSquaresMachine.Assembly
open ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.AdaptiveDivision (scanRemainder)
open ANT.Ch4.InverseMachine
open CRT.BitRAM CRT.BinaryMerge

abbrev inverseTargetTemp := 185
abbrev inverseClearSize := 186

def fetchSavedTarget : List ControlWrite :=
  [⟨inverseTargetTemp,.add,reg savedControlBaseReg,imm inverseOutputTarget⟩,
    ⟨inverseTargetTemp,.add,ind inverseTargetTemp,imm 0⟩]

def copyInverseResult : Block :=
  stagedMove false (fromReg scanRemainder) (fromReg inverseTargetTemp) (fromReg span)

def computeClearSize : List ControlWrite :=
  [⟨inverseClearSize,.mul,reg span,imm 16⟩, ⟨inverseClearSize,.add,reg inverseClearSize,imm 6⟩]

def zeroInverseScratch : Block :=
  stagedMove true (fromNat 259) (fromNat 259) (fromReg inverseClearSize)

def recoverInverse : Block :=
  seq (computeStash true) (seq (controlTape fetchSavedTarget)
    (seq copyInverseResult (seq (controlTape computeClearSize)
      (seq zeroInverseScratch restoreControls))))

structure RecoveryFrame (starting out original : Memory) (s target w x : ℕ) : Prop where
  output : NaturalWord out target w x
  low : ∀ i, untouchedScalar i → out i=original i
  zero : ∀ i, 259 ≤ i → i < s+259 → out i=0
  high : ∀ i, s+259 ≤ i → (i < target ∨ target+w ≤ i) → out i=starting i

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 14000 in
theorem recoverInverse_run (P : Program) (pc n x word target B : ℕ) (m original : Memory)
    (loc : Occurs P pc recoverInverse)
    (width : m span=(n.size+2:ℕ)) (inv : InverseWord m scanRemainder word (n.size+2) (x:ℤ))
    (wordLo : 259 ≤ word) (wordHi : word+(n.size+2) ≤ inverseCut n)
    (saved : ∀ i, untouchedScalar i → m (localStashBase n+i)=original i)
    (dstReg : original inverseOutputTarget=(target:ℤ))
    (space : localStashBase n+259 ≤ target) (room : target+(n.size+2) ≤ B)
    (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+51,out⟩ (3150+102*(n.size+2)) B ∧
      RecoveryFrame m out original (localStashBase n) target (n.size+2) x := by
  let W := n.size+2
  let s := localStashBase n
  let z := 16*W+6
  have ss : s=16*W+265 := by dsimp [s,localStashBase,inverseCut,W];omega
  have sc : inverseCut n+1=s := rfl
  have zs : 259+z=s := by dsimp [z];omega
  have sLo : 259 ≤ s := by omega
  have spl := ExtendedEuclid.occurs_seq loc rfl
  have readSplit := ExtendedEuclid.occurs_seq spl.2 rfl
  have resultSplit := ExtendedEuclid.occurs_seq readSplit.2 rfl
  have countSplit := ExtendedEuclid.occurs_seq resultSplit.2 rfl
  have endSplit := ExtendedEuclid.occurs_seq countSplit.2 rfl
  obtain ⟨u,start,base,firstFrame⟩ :=
    computeStash_run P pc W B m true spl.1 width (by simp; omega) safe
  have us : u savedControlBaseReg=(s:ℤ) := by simpa [ss] using base
  have sRead : u (s+inverseOutputTarget)=(target:ℤ) :=
    (firstFrame _ (by change s+182 ≠ 124;omega)).trans
      ((saved _ (by unfold untouchedScalar;decide)).trans dstReg)
  let v1 := Function.update u inverseTargetTemp ((s+inverseOutputTarget:ℕ):ℤ)
  let v := Function.update v1 inverseTargetTemp (target:ℤ)
  have addr : ControlTrace B fetchSavedTarget u v := by
    unfold fetchSavedTarget
    refine ControlTrace.next (z:=((s+inverseOutputTarget:ℕ):ℤ)) (congrArg some us) rfl ?_
      (by simpa only [Int.natAbs_natCast] using (show s+inverseOutputTarget ≤ B by change s+182 ≤ B;omega)) ?_
    · simp [arithmetic,Int.natCast_add]
    refine ControlTrace.next (x:=(target:ℤ)) (z:=(target:ℤ)) ?_ rfl (by simp [arithmetic])
      (by simpa only [Int.natAbs_natCast] using (show target ≤ B by omega)) (.empty _)
    change ANTLocal.IntRAM.read v1 (.indirect inverseTargetTemp)=some (target:ℤ)
    rw [ANTLocal.IntRAM.read,show v1 inverseTargetTemp=((s+inverseOutputTarget:ℕ):ℤ) by simp [v1],
      if_pos (Int.natCast_nonneg _),Int.toNat_natCast]
    rw [show v1 (s+inverseOutputTarget)=u (s+inverseOutputTarget) by
       simp only [v1,Function.update_of_ne (by change s+182 ≠ 185;omega)],sRead]
  have destWork : v inverseTargetTemp=(target:ℤ) := by simp [v]
  have prep : BoundedPath P ⟨pc+2,u⟩ ⟨pc+4,v⟩ 2 B :=
    controlTape_run P (pc+2) B _ u v readSplit.1 addr (boundedPath_final start)
  have vf (i : ℕ) (a : i ≠ inverseTargetTemp) (b : i ≠ savedControlBaseReg) : v i=m i :=
    (addr.frame i (by simpa [fetchSavedTarget] using a)).trans (firstFrame i b)
  have vSpan : v span=(W:ℤ) := (vf _ (by decide) (by decide)).trans width
  have vWord : v scanRemainder=(word:ℤ) := (vf _ (by decide) (by decide)).trans inv.addr
  obtain ⟨y,copy,copyFrame⟩ := stagedMove_run P (pc+4) word target W B v false
    (fromReg scanRemainder) (fromReg inverseTargetTemp) (fromReg span) resultSplit.1
    (by simp [fromReg,ANTLocal.IntRAM.read,vWord])
    (by simp [fromReg,ANTLocal.IntRAM.read,destWork])
    (by simp [fromReg,ANTLocal.IntRAM.read,vSpan])
    (.inr (by omega)) (.inr (by omega)) (by omega) room (.inr (by omega)) (boundedPath_final prep)
  have ySpan : y span=(W:ℤ) :=
    (copyFrame.frame _ (by decide) (by decide) (by decide) (.inl (by change 5 < target;omega))).trans vSpan
  let a1 := Function.update y inverseClearSize ((16*W:ℕ):ℤ)
  let a := Function.update a1 inverseClearSize (z:ℤ)
  have calculate : ControlTrace B computeClearSize y a := by
    unfold computeClearSize
    refine ControlTrace.next (z:=((16*W:ℕ):ℤ)) (congrArg some ySpan) rfl
      (by simp [arithmetic,Int.natCast_mul,mul_comm])
      (by simpa only [Int.natAbs_natCast] using (show 16*W ≤ B by omega)) ?_
    refine ControlTrace.next (x:=((16*W:ℕ):ℤ)) (z:=(z:ℤ)) (by simp [ANTLocal.IntRAM.read,a1]) rfl
      (by simp [arithmetic,z,Int.natCast_add])
      (by simpa only [Int.natAbs_natCast] using (show z ≤ B by omega)) (.empty _)
  have sized : BoundedPath P ⟨pc+13,y⟩ ⟨pc+15,a⟩ 2 B :=
    controlTape_run P (pc+13) B _ y a countSplit.1 calculate (boundedPath_final copy)
  have aLen : a inverseClearSize=(z:ℤ) := by simp [a]
  obtain ⟨e,scrub,zeros⟩ := stagedMove_run P (pc+15) 259 259 z B a true
    (fromNat 259) (fromNat 259) (fromReg inverseClearSize) endSplit.1
    (by simp [fromNat,ANTLocal.IntRAM.read]) (by simp [fromNat,ANTLocal.IntRAM.read])
    (by simp [fromReg,ANTLocal.IntRAM.read,aLen])
    (.inr (by decide)) (.inr (by decide)) (by omega) (by omega) (.inl le_rfl) (boundedPath_final sized)
  have back (i : ℕ) (hi : s ≤ i) (side : i < target ∨ target+W ≤ i) : e i = m i := by
    rw [zeros.frame _ (by change i ≠ 121;omega) (by change i ≠ 122;omega) (by change i ≠ 123;omega)
       (.inr (by omega)),calculate.frame _ (by simp [computeClearSize];change i ≠ 186;omega),
      copyFrame.frame _ (by change i ≠ 121;omega) (by change i ≠ 122;omega) (by change i ≠ 123;omega) side,
      vf _ (by change i ≠ 185;omega) (by change i ≠ 124;omega)]
  have savedAfter (i : ℕ) (hi : untouchedScalar i) : e (s+i)=original i :=
    (back _ (by omega) (.inl (by rcases hi with h|⟨h,j⟩ <;> omega))).trans (saved i hi)
  have eBase : e savedControlBaseReg=(s:ℤ) := by
    rw [zeros.frame _ (by decide) (by decide) (by decide) (.inl (by decide)),
      calculate.frame _ (by decide),
      copyFrame.frame _ (by decide) (by decide) (by decide) (.inl (by change 124 < target;omega)),
      addr.frame _ (by decide),us]
  obtain ⟨out,pages,restored⟩ := restoreControls_run P (pc+24) s B e original endSplit.2
    eBase savedAfter sLo (by omega) (boundedPath_final scrub)
  have ran := boundedPath_trans start (boundedPath_trans prep
    (boundedPath_trans copy (boundedPath_trans sized (boundedPath_trans scrub pages))))
  have oldWord : NaturalWord m word W x := NaturalWord.of_value inv.bits inv.value_eq
  have newWord : NaturalWord out target W x := oldWord.transport (fun i hi => by
    rw [restored.high _ (by omega) (.inr (by omega)),zeros.frame _ (by change target+i ≠ 121;omega)
      (by change target+i ≠ 122;omega) (by change target+i ≠ 123;omega) (.inr (by omega)),
      calculate.frame _ (by simp [computeClearSize];change target+i ≠ 186;omega),
      copyFrame.data i hi,if_neg (by decide : ¬ false = true),vf _ (by change word+i ≠ 185;omega) (by change word+i ≠ 124;omega)])
  have cost : 2+(2+((4+6*W)+(2+((4+6*z)+3096)))) ≤ 3150+102*W := by
    dsimp [z]
    omega
  refine ⟨out,boundedPath_mono ran cost,⟨newWord,restored.restored,?_,?_⟩⟩
  · intro i low hi
    by_cases part : i < s
    · rw [restored.high i low (.inl part)]
      have slot : i-259 < z := by omega
      have data := zeros.data (i-259) slot
      rw [show 259+(i-259)=i by omega] at data
      simpa using data
    · have slot : i-s < 259 := by omega
      have data := restored.erased (i-s) slot
      rwa [show s+(i-s)=i by omega] at data
  · intro i lo side
    exact (restored.high i (by omega) (.inr lo)).trans (back i (by omega) side)

end CRT.BinaryInverse
end

@[expose] public section
namespace CRT.BinaryInverse
open ANTLocal.IntRAM
open ANT.Ch4
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing
open AdaptiveDivision.StoreSafety InverseMachine
open CRT.BitRAM

def zeroScalarRange (first count : ℕ) : Block :=
  stagedMove true (fromNat first) (fromNat first) (fromNat count)

def inverseEntryRegister (i : ℕ) : Prop :=
  i=32 ∨ i=33 ∨ i=34 ∨ i=40 ∨ i=41

/-- Clear all low cells except the prepared inverse operand controls, even
when unrelated caller metadata previously contained large addresses. -/
def clearForInverse : Block :=
  blocks [zeroScalarRange 0 32,zeroScalarRange 35 5,zeroScalarRange 42 79,
    zeroScalarRange 125 134,put 124 (imm 0)]

private theorem zeroScalarRange_run (P : Program) (pc first count B : ℕ) (m : Memory)
    (loc : Occurs P pc (zeroScalarRange first count))
    (inside : first+count ≤ 121 ∨ 124 ≤ first)
    (room : first+count ≤ B) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+9,out⟩ (4+6*count) B ∧
      MoveFrame m out first first count true := by
  exact stagedMove_run P pc first first count B m true (fromNat first) (fromNat first) (fromNat count)
    loc (by simp [fromNat,ANTLocal.IntRAM.read]) (by simp [fromNat,ANTLocal.IntRAM.read])
    (by simp [fromNat,ANTLocal.IntRAM.read]) inside inside room room (.inl le_rfl) safe

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2200000 in
theorem clearForInverse_run (P : Program) (pc B : ℕ) (m : Memory)
    (loc : Occurs P pc clearForInverse) (room : 259 ≤ B) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+37,out⟩ 1517 B ∧
      (∀ i, inverseEntryRegister i ∨ 259 ≤ i → out i=m i) ∧
      (∀ i < 259, ¬inverseEntryRegister i → (out i).natAbs ≤ 259) := by
  have low : Occurs P pc (zeroScalarRange 0 32) := by
    simpa only [Nat.add_zero] using
      ExtendedEuclid.assembly_slice P pc 0 clearForInverse (zeroScalarRange 0 32) loc
        rfl rfl (by decide) rfl
  have middle : Occurs P (pc+9) (zeroScalarRange 35 5) :=
    ExtendedEuclid.assembly_slice P pc 9 clearForInverse (zeroScalarRange 35 5) loc
      rfl rfl (by decide) rfl
  have upper : Occurs P (pc+18) (zeroScalarRange 42 79) :=
    ExtendedEuclid.assembly_slice P pc 18 clearForInverse (zeroScalarRange 42 79) loc
      rfl rfl (by decide) rfl
  have beforeHeap : Occurs P (pc+27) (zeroScalarRange 125 134) :=
    ExtendedEuclid.assembly_slice P pc 27 clearForInverse (zeroScalarRange 125 134) loc
      rfl rfl (by decide) rfl
  have f36 : P.getD (pc+36) .halt=.arithmetic .add (imm 0) (imm 0) (.direct 124) :=
    loc ⟨36,by decide⟩
  obtain ⟨a,ranA,frameA⟩ :=
    zeroScalarRange_run P pc 0 32 B m low (.inl (by decide)) (by omega) safe
  obtain ⟨b,ranB,frameB⟩ :=
    zeroScalarRange_run P (pc+9) 35 5 B a middle (.inl (by decide)) (by omega) (bound_at_end ranA)
  have ranB' : BoundedPath P ⟨pc+9,a⟩ ⟨pc+18,b⟩ 34 B := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,Nat.reduceMul] using ranB
  obtain ⟨c,ranC,frameC⟩ :=
    zeroScalarRange_run P (pc+18) 42 79 B b upper (.inl (by decide)) (by omega) (bound_at_end ranB')
  have ranC' : BoundedPath P ⟨pc+18,b⟩ ⟨pc+27,c⟩ 478 B := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,Nat.reduceMul] using ranC
  obtain ⟨d,ranD,frameD⟩ :=
    zeroScalarRange_run P (pc+27) 125 134 B c beforeHeap (.inr (by decide)) (by omega) (bound_at_end ranC')
  have ranD' : BoundedPath P ⟨pc+27,c⟩ ⟨pc+36,d⟩ 808 B := by
    simpa only [Nat.add_assoc,Nat.reduceAdd,Nat.reduceMul] using ranD
  let out := Function.update d 124 0
  have last : BoundedPath P ⟨pc+36,d⟩ ⟨pc+37,out⟩ 1 B := by
    have path := registerWrite_path (m:=d) (x:=0) (y:=0) (z:=0)
      f36 rfl rfl rfl rfl (bound_at_end ranD') (by simp)
    simpa only [out,Nat.add_assoc,Nat.reduceAdd] using path
  have path := boundedPath_trans ranA (boundedPath_trans ranB' (boundedPath_trans ranC'
    (boundedPath_trans ranD' last)))
  have changed : ∀ i, i ≠ 124 → out i=d i := fun i ne => Function.update_of_ne ne ..
  have keep (i : ℕ) (condition : inverseEntryRegister i ∨ 259 ≤ i) : out i=m i := by
    have facts : (32 ≤ i) ∧ (i < 35 ∨ 40 ≤ i) ∧ (i < 42 ∨ 121 ≤ i) ∧
        (i < 125 ∨ 259 ≤ i) ∧ i ≠ 121 ∧ i ≠ 122 ∧ i ≠ 123 ∧ i ≠ 124 := by
      rcases condition with inReg|large
      · unfold inverseEntryRegister at inReg
        rcases inReg with rfl|rfl|rfl|rfl|rfl <;> decide
      · omega
    obtain ⟨i32,i35,i42,i125,i121,i122,i123,i124⟩ := facts
    exact (changed _ i124).trans
      ((frameD.frame i i121 i122 i123 (by omega)).trans
        ((frameC.frame i i121 i122 i123 (by omega)).trans
          ((frameB.frame i i121 i122 i123 (by omega)).trans
            (frameA.frame i i121 i122 i123 (by omega)))))
  have special (i : ℕ) (h : i=121 ∨ i=122 ∨ i=123 ∨ i=124) : (out i).natAbs ≤ 259 := by
    rcases h with rfl|rfl|rfl|rfl
    · rw [changed _ (by decide)]
      simpa only [cpFrom,Int.natAbs_natCast,Nat.reduceAdd] using (congrArg Int.natAbs frameD.finalFrom).le
    · rw [changed _ (by decide)]
      simpa only [cpTo,Int.natAbs_natCast,Nat.reduceAdd] using (congrArg Int.natAbs frameD.finalTo).le
    · rw [changed _ (by decide)]
      change (d cpLeft).natAbs ≤ 259
      simp [frameD.finalCount]
    · simp [out]
  have nonspecial (i : ℕ) (lim : i < 259) (notCtrl : ¬inverseEntryRegister i)
      (h : ¬(i=121 ∨ i=122 ∨ i=123 ∨ i=124)) : out i=0 := by
    unfold inverseEntryRegister at notCtrl
    have x121 : i ≠ 121 := by omega
    have x122 : i ≠ 122 := by omega
    have x123 : i ≠ 123 := by omega
    have x124 : i ≠ 124 := by omega
    rw [changed _ x124]
    by_cases hi : 125 ≤ i
    · have zero := frameD.data (i-125) (by omega)
      have idx : 125+(i-125)=i := by omega
      simpa only [idx,if_true] using zero
    rw [frameD.frame i x121 x122 x123 (.inl (by omega))]
    by_cases hi' : 42 ≤ i
    · have zero := frameC.data (i-42) (by omega)
      have idx : 42+(i-42)=i := by omega
      simpa only [idx,if_true] using zero
    rw [frameC.frame i x121 x122 x123 (.inl (by omega))]
    by_cases hi'' : 35 ≤ i
    · have zero := frameB.data (i-35) (by omega)
      have idx : 35+(i-35)=i := by omega
      simpa only [idx,if_true] using zero
    rw [frameB.frame i x121 x122 x123 (.inl (by omega))]
    simpa only [Nat.zero_add,if_true] using frameA.data i (by omega)
  refine ⟨out,by simpa only [Nat.reduceAdd,Nat.reduceMul] using path,keep,?_⟩
  intro i pos ctrl
  by_cases h : i=121 ∨ i=122 ∨ i=123 ∨ i=124
  · exact special i h
  · rw [nonspecial i pos ctrl h]
    decide

end CRT.BinaryInverse
end

@[expose] public section
namespace CRT.BinaryInverse

open ANTLocal.IntRAM
open ANT.Ch4
open ANTLocal.RandomIntRAM (deterministicCode)
open ANT.Ch4.TwoSquaresMachine.Assembly
open ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.AdaptiveDivision hiding BoundedPath
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine
open CRT.BitRAM

def jumpIntoInverse : Block := ⟨1, fun pc => [jump (pc+22)]⟩

def preparedInverse : Block :=
  seq saveControls (seq fillInverse (seq clearForInverse (seq jumpIntoInverse
    (seq inverseCallBlock recoverInverse))))

structure PreparedInverseFrame (starting out : Memory) (n b target stop : ℕ) : Prop where
  output : NaturalWord out target (n.size+2) (inverseMod n b).toNat
  low : ∀ i, untouchedScalar i → out i=starting i
  zero : ∀ i, 259 ≤ i → i < localStashBase n+259 → out i=0
  high : ∀ i, localStashBase n+259 ≤ i → (i < target ∨ target+(n.size+2) ≤ i) → out i=starting i
  heap : BinaryHeap stop out

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16000 in
/-- An actual call on arbitrary-width CRT operands. Low scalar state and
other high banks survive the run. The initially blank low heap is restored. -/
theorem preparedInverse_run (P : Program) (pc n b srcN srcR target stop B : ℕ) (m : Memory)
    (loc : Occurs P pc preparedInverse)
    (nReg : m inverseModulusSource=(srcN:ℤ)) (bReg : m inverseResidueSource=(srcR:ℤ))
    (dstReg : m inverseOutputTarget=(target:ℤ)) (width : m inverseModulusWidth=(n.size:ℤ))
    (nBits : NaturalWord m srcN n.size n)
    (bBits : NaturalWord m srcR (n.size+1) b)
    (positive : 0 < b) (order : b < n) (cop : b.Coprime n)
    (nLo : localStashBase n+259 ≤ srcN) (bLo : localStashBase n+259 ≤ srcR)
    (tLo : localStashBase n+259 ≤ target)
    (nHi : srcN+n.size ≤ B) (bHi : srcR+n.size+1 ≤ B) (tHi : target+(n.size+2) ≤ B)
    (heap : BinaryHeap stop m) (safe : StoreBound B m)
    (blank : ∀ i, 259 ≤ i → i ≤ inverseCut n → m i=0) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+373,out⟩
      (6240+120*(n.size+2)+4096*(bitLength (n:ℤ))^2) B ∧
      PreparedInverseFrame m out n b target stop := by
  let W := n.size+2
  let cut := inverseCut n
  let s := localStashBase n
  have cutEq : cut=264+16*W := rfl
  have sEq : s=cut+1 := rfl
  have stashPositions := ExtendedEuclid.occurs_seq loc rfl
  have fills := ExtendedEuclid.occurs_seq stashPositions.2 rfl
  have clears := ExtendedEuclid.occurs_seq fills.2 rfl
  have enters := ExtendedEuclid.occurs_seq clears.2 rfl
  have calls := ExtendedEuclid.occurs_seq enters.2 rfl
  obtain ⟨u,staged,saved⟩ := saveControls_run P pc n B m stashPositions.1 width (by omega) safe
  have su (i : ℕ) (hi : 259 ≤ i) (away : i < s ∨ s+259 ≤ i) : u i=m i := saved.high i hi away
  have loadedN : NaturalWord u srcN n.size n :=
    nBits.transport (fun i hi => su _ (by omega) (.inr (by omega)))
  have loadedR : NaturalWord u srcR (n.size+1) b :=
    bBits.transport (fun i hi => su _ (by omega) (.inr (by omega)))
  obtain ⟨v,filled,ready⟩ := fillInverse_run P (pc+20) n b srcN srcR B u fills.1
    ((saved.retained _ (by unfold untouchedScalar;decide)).trans nReg)
    ((saved.retained _ (by unfold untouchedScalar;decide)).trans bReg)
    ((saved.retained _ (by unfold untouchedScalar;decide)).trans width)
    loadedN loadedR order (by omega) (by omega) nHi bHi (by omega)
    (boundedPath_final staged) (fun i lo hi => (su _ lo (.inl (by omega))).trans (blank i lo hi))
  obtain ⟨q,zeroed,keeps,small⟩ :=
    clearForInverse_run P (pc+53) B v clears.1 (by omega) (boundedPath_final filled)
  have head (i : ℕ) (hr : inverseEntryRegister i) : q i=v i :=
    keeps i (.inl hr)
  have qHeap (i : ℕ) (hi : 259 ≤ i) : q i=v i := keeps i (.inr hi)
  have input : RoundReady q (259+2*W) (259+W) 259 n b := by
    refine ⟨(head _ (by unfold inverseEntryRegister;decide)).trans ready.ready.remPtr,
      (head _ (by unfold inverseEntryRegister;decide)).trans ready.ready.divPtr,
      (head _ (by unfold inverseEntryRegister;decide)).trans ready.ready.numPtr,
      (head _ (by unfold inverseEntryRegister;decide)).trans ready.ready.numWidth,
      (head _ (by unfold inverseEntryRegister;decide)).trans ready.ready.divWidth,?_,?_⟩
    · intro i hi
      exact (qHeap _ (by omega)).trans (ready.ready.numerator i hi)
    · intro i hi
      exact (qHeap _ (by omega)).trans (ready.ready.divisor i hi)
  have bodyBound (i : ℕ) (hi : i ≤ cut) : (q i).natAbs ≤ cut := by
    by_cases ge : 259 ≤ i
    · rw [qHeap i ge]
      obtain ⟨a,b⟩ := ready.binary i ge hi
      omega
    · by_cases entryReg : inverseEntryRegister i
      · unfold inverseEntryRegister at entryReg
        rcases entryReg with rfl|rfl|rfl|rfl|rfl
        · change (q scanRemainder).natAbs ≤ cut
          rw [input.remPtr,Int.natAbs_natCast]
          omega
        · change (q scanDivisor).natAbs ≤ cut
          rw [input.divPtr,Int.natAbs_natCast]
          omega
        · change (q scanNumerator).natAbs ≤ cut
          rw [input.numPtr,Int.natAbs_natCast]
          omega
        · change (q numeratorWidth).natAbs ≤ cut
          rw [input.numWidth,Int.natAbs_natCast]
          dsimp [W] at cutEq
          omega
        · change (q divisorWidth).natAbs ≤ cut
          rw [input.divWidth,Int.natAbs_natCast]
          have h := Nat.size_le_size order.le
          dsimp [W] at cutEq
          omega
      · exact (small i (by omega) entryReg).trans (by omega)
  have startCall : step P ⟨pc+90,q⟩=some ⟨pc+112,q⟩ := by
    have f : P.getD (pc+90+0) .halt=.branch .eq (imm 0) (imm 0) (pc+112) :=
      enters.1 ⟨0,by decide⟩
    have head : P.getD (pc+90) .halt=.branch .eq (imm 0) (imm 0) (pc+112) := by
      simpa only [Nat.add_zero] using f
    rw [step,head]
    rfl
  have peek : Occurs P (pc+91) inverseCallBlock := calls.1
  obtain ⟨w,p,applied,lower,upper,liveWidth,answer,protect⟩ :=
    inverse_call P (pc+91) n b B q peek positive order input (by omega)
      (boundedPath_final zeroed) bodyBound
      (fun i lo hi => by rw [qHeap _ lo]; exact ready.binary i lo hi)
      (fun i lo hi => (qHeap _ (by omega)).trans (ready.scratchZero i lo hi))
  have savedAtCall (i : ℕ) (hi : untouchedScalar i) : w (s+i)=m i :=
    (protect _ (by omega)).trans ((qHeap _ (by omega)).trans
      ((ready.high _ (by omega)).trans (saved.contents i hi)))
  have ans : InverseWord w scanRemainder p W ((inverseMod n b).toNat:ℤ) := by
    have sign := (inverseMod_spec n b (positive.trans order) order cop).1
    simpa only [Int.toNat_of_nonneg sign] using answer
  obtain ⟨out,recovered,final⟩ :=
    recoverInverse_run P (pc+322) n (inverseMod n b).toNat p target B w m
      calls.2 liveWidth ans lower (by omega) savedAtCall dstReg tLo tHi (boundedPath_final applied)
  have joined := boundedPath_trans staged (boundedPath_trans filled (boundedPath_trans zeroed
    (boundedPath_trans (unchangedStep startCall (boundedPath_final zeroed)) (boundedPath_trans applied recovered))))
  have top (i : ℕ) (hi : s+259 ≤ i) (apart : i < target ∨ target+W ≤ i) : out i=m i :=
    (final.high i hi apart).trans ((protect _ (by omega)).trans ((qHeap _ (by omega)).trans
      ((ready.high _ (by omega)).trans (su _ (by omega) (.inr hi)))))
  refine ⟨out,boundedPath_mono joined (by omega),⟨final.output,final.low,final.zero,top,?_⟩⟩
  intro i hi last
  by_cases lower : i < s+259
  · simp [final.zero i hi lower]
  · by_cases inWord : target ≤ i ∧ i < target+W
    · have atDigit := final.output.binary (i-target) (by omega)
      rw [show target+(i-target)=i by omega] at atDigit
      rcases atDigit with h|h <;> simp [h]
    · rw [top i (by omega) (by omega)]
      exact heap i hi last

set_option maxRecDepth 16000 in
theorem preparedInverse_length : preparedInverse.length=373 := by rfl

end CRT.BinaryInverse
end

@[expose] public section
namespace CRT.BitRAM
open ANTLocal.IntRAM
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.AdaptiveDivision (ScanBanks)
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final)
open ANT.Ch4.ExtendedEuclid (occurs_seq)
open CRT.BinaryMerge CRT.BinaryInverse

def newModPort (target source : ℕ) : ReduceRegisters :=
  ⟨220+target,222,220+source,214,203⟩

theorem reduce_at_modulus_run (P : Program) (pc S j i x d : ℕ) (m : Memory)
    (atJ : j < 14) (atI : i < 14) (jne : j ≠ 2) (ij : j ≠ i)
    (loc : Occurs P pc (reduce (newModPort j i))) (ctr : CalibratedControls m S)
    (dim : Dimensions m S d.size) (hs : d.size ≤ S) (dp : 0 < d)
    (numerator : NaturalWord m (bank S i) (widthFor S) x)
    (divisor : NaturalWord m (bank S 2) (d.size+1) d)
    (heap : BinaryHeap (heapEnd S) m) (safe : StoreBound (outerBound S) m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+69,out⟩
      (15+6*(d.size+1)+widthFor S*(20+32*(d.size+1))) (outerBound S) ∧
      NaturalWord out (bank S j) (d.size+1) (x%d) ∧ BinaryHeap (heapEnd S) out ∧
      (∀ k, 128 ≤ k → (k < bank S j ∨ bank S j+(d.size+1) ≤ k) → out k=m k) := by
  have wr := (active_widths S d.size hs).1
  have small := (active_widths S d.size hs).2.2.2
  have stable : (newModPort j i).Stable := by
    constructor <;> simp [newModPort,StablePort] <;> omega
  have fit2 : 2*(d:ℤ) ≤ 2^(d.size+1) := by
    have e : 2*d ≤ 2^(d.size+1) := by
      rw [pow_succ]
      have := Nat.lt_size_self d
      omega
    exact_mod_cast e
  have cap := inputs_in_bound S
  have raw := heap_before_raw S
  have hgap := heap_strict S
  have bnds : ScanBanks (bank S j) (bank S 2) (bank S i) (d.size+1) (widthFor S) :=
    ⟨(by have := bank_lower S j; omega),
     (by have := bank_lower S 2; omega),(by have := bank_lower S i; omega),
     slot_gap jne wr wr,slot_gap ij wr le_rfl⟩
  exact reduce_run P pc _ _ _ _ _ x d (scanEnvelope S) (heapEnd S) (outerBound S)
    (newModPort j i) m loc stable (ctr.bankAddr j atJ) (ctr.bankAddr 2 (by decide))
    (ctr.bankAddr i atI) dim.remainder ctr.width ctr.zero ctr.one ctr.seed
    (bank_guard S j (by omega)) (bank_guard S 2 (by decide)) (bank_guard S i (by omega))
    bnds numerator divisor dp fit2 (by omega) (by omega) hgap (by omega) heap safe

theorem Dimensions.transport {m out : Memory} {S h : ℕ} (d : Dimensions m S h)
    (frame : ∀ i, 128 ≤ i → i < 259 → out i=m i) : Dimensions out S h :=
  ⟨(frame _ (by decide) (by decide)).trans d.hReg,
    (frame _ (by decide) (by decide)).trans d.remainder,
    (frame _ (by decide) (by decide)).trans d.inverseWidth,
    (frame _ (by decide) (by decide)).trans d.productWidth,
    (frame _ (by decide) (by decide)).trans d.inverseM,
    (frame _ (by decide) (by decide)).trans d.inverseReduced,
    (frame _ (by decide) (by decide)).trans d.inverseDest,
    (frame _ (by decide) (by decide)).trans d.inverseH⟩

end CRT.BitRAM
end

@[expose] public section
namespace CRT.BitRAM
open ANTLocal.IntRAM
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.AdaptiveDivision.StoreSafety
open CRT.BinaryMerge CRT.BinaryInverse CRT.FramedCall

theorem inverse_phase_clock (S h : ℕ) (small : h ≤ S) (large : 2 ≤ h) :
    6240+120*(h+2)+4096*h^2 ≤ 8000*widthFor S*h := by
  have bound := (active_widths S h small).1
  have hw := widthFor_pos S
  have e : h ≤ widthFor S*h := Nat.le_mul_of_pos_left _ hw
  have quad : h*h ≤ widthFor S*h := Nat.mul_le_mul_right _ (by omega)
  rw [pow_two,Nat.mul_assoc]
  omega

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1600000 in
theorem inverse_for_crt_run (P : Program) (pc S n d : ℕ) (m : Memory)
    (loc : Occurs P pc preparedInverse) (dim : Dimensions m S d.size) (hs : d.size ≤ S) (hm : 1 < d)
    (cop : n.Coprime d) (den : NaturalWord m (bank S 2) d.size d)
    (rem : NaturalWord m (bank S 4) (d.size+1) (n%d))
    (padZero : NaturalWord m (bank S 6) (widthFor S) 0)
    (blank : ∀ i, 259 ≤ i → i < bank S 0 → m i=0)
    (heap : BinaryHeap (heapEnd S) m) (safe : StoreBound (outerBound S) m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+373,out⟩ (8000*widthFor S*d.size) (outerBound S) ∧
      NaturalWord out (bank S 6) (2*d.size+2) (ANT.Ch4.inverseMod d (n%d)).toNat ∧
      BinaryHeap (heapEnd S) out ∧
      (∀ i, 128 ≤ i → (i < bank S 6 ∨ bank S 6+(d.size+2) ≤ i) → out i=m i) := by
  let cutoff := localStashBase d+259
  have cb : cutoff < bank S 0 := local_inverse_separated S d.size hs
  have small : 2 ≤ d.size := Nat.lt_size.mpr (by change 2 ≤ d; omega)
  have eLen : bitLength (d:ℤ)=d.size := by
    simp [bitLength,max_eq_right (by omega : 1 ≤ d.size)]
  have aw := active_widths S d.size hs
  have low (j : ℕ) : cutoff ≤ bank S j := by
    have h : bank S 0 ≤ bank S j := by
      unfold bank
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    exact cb.le.trans h
  have empty : ∀ i, 259 ≤ i → i ≤ inverseCut d → m i=0 := by
    intro i lo hi
    apply blank _ lo
    change inverseCut d+1+259 < bank S 0 at cb
    omega
  obtain ⟨out,ran,frame⟩ := preparedInverse_run P pc d (n%d) (bank S 2) (bank S 4) (bank S 6)
    (heapEnd S) (outerBound S) m loc dim.inverseM dim.inverseReduced dim.inverseDest dim.inverseH den rem
    (merge_reduced_positive n d hm cop) (Nat.mod_lt _ hm.pos) (merge_reduced_coprime n d cop)
    (low 2) (low 4) (low 6) (fitBank (by decide) (by omega)) (fitBank (by decide) aw.1)
    (fitBank (by decide) aw.2.1) heap safe empty
  have keep (i : ℕ) (hi : 128 ≤ i) (outside : i < bank S 6 ∨ bank S 6+(d.size+2) ≤ i) :
      out i=m i := by
    by_cases scalar : i < 259
    · exact frame.low i (.inr ⟨by omega,scalar⟩)
    by_cases inside : i < cutoff
    · exact (frame.zero _ (by omega) inside).trans (blank _ (by omega) (inside.trans cb)).symm
    · exact frame.high _ (by omega) outside
  have padded : NaturalWord out (bank S 6) (2*d.size+2) (ANT.Ch4.inverseMod d (n%d)).toNat := by
    apply frame.output.pad (by omega)
    intro i lower upper
    rw [keep _ (by have := bank_lower S 6; omega) (.inr (by omega)),padZero.digits _ (upper.trans_le aw.2.2.1)]
    simp [bit]
  have elapsed := inverse_phase_clock S d.size hs small
  rw [eLen] at ran
  exact ⟨out,boundedPath_mono ran elapsed,padded,frame.heap,keep⟩

end CRT.BitRAM
end

@[expose] public section
namespace CRT.BitRAM

open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision (binaryDigits_width)
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.InverseMachine (boundedPath_final)
open ANT.Ch4.ExtendedEuclid (occurs_seq)
open CRT.BinaryMerge CRT.SerialIO

def OutsidePersistent (S i : ℕ) : Prop := i < bank S 2 ∨ bank S 13  ≤  i

private theorem bank_mono_index (S i j : ℕ) (le : i  ≤  j) : bank S i  ≤  bank S j := by
  rcases eq_or_lt_of_le le with rfl|lt
  · exact le_rfl
  · have h := banks_apart S i j lt
    omega

theorem interior_bank_outside {S j i : ℕ} (lo : 2 ≤ j) (hi : j < 13)
    (region : OutsidePersistent S i) : i < bank S j ∨ bank S j+widthFor S ≤ i := by
  rcases region with low|high
  · exact .inl (lt_of_lt_of_le low (bank_mono_index S 2 j lo))
  · exact .inr ((banks_apart S j 13 hi).trans high)

theorem LiveCRT.keepShape {S : ℕ} {m out : Memory} {s : Row} {xs ys : List Row}
    (old : LiveCRT S m s xs)
    (controls : CalibratedControls out S)
    (heap : BinaryHeap (heapEnd S) out)
    (frame : ∀ i, 259  ≤  i → OutsidePersistent S i → out i=m i)
    (input : ∃ start, inputOffset S+1  ≤  start ∧ ReadRemaining out start (rowsInput ys)) :
    LiveCRT S out s ys := by
  refine ⟨controls,heap,?_,?_,?_,?_,input⟩
  · intro i lo hi
    have plus := banks_apart S 0 2 (by decide)
    exact (frame _ lo (.inl (by omega))).trans (old.scratchBlank i lo hi)
  · apply old.modulus.transport
    intro i hi
    have lower := bank_lower S 0
    have plus := banks_apart S 0 2 (by decide)
    exact frame _ (by omega) (.inl (by omega))
  · apply old.value.transport
    intro i hi
    have lower := bank_lower S 1
    have plus := banks_apart S 1 2 (by decide)
    exact frame _ (by omega) (.inl (by omega))
  · apply old.zeroWord.transport
    intro i hi
    have lower := bank_lower S 13
    exact frame _ (by omega) (.inr (by omega))

theorem LiveCRT.keep {S : ℕ} {m out : Memory} {s : Row} {rows : List Row}
    (old : LiveCRT S m s rows)
    (frame : ∀ i, 128  ≤  i → OutsidePersistent S i → out i=m i)
    (heap : BinaryHeap (heapEnd S) out) : LiveCRT S out s rows := by
  have low := bank_lower S 2
  have b13 := bank_in_heap S 13 (by decide)
  have hiBase := bank_lower S 13
  refine old.keepShape (old.controls.transport (fun j a b => frame j a (.inl (by omega))))
    heap (fun j lo p => frame j (by omega) p) ?_
  obtain ⟨start,atleast,data⟩ := old.input
  refine ⟨start,atleast,CRT.BitRAM.ReadRemaining.underFrame data atleast ?_ (fun i hi => frame i (by omega) (.inr (by omega)))⟩
  exact ⟨frame _ (by decide) (.inl (by change 200 < bank S 2; omega)),
    frame _ (by decide) (.inl (by change 201 < bank S 2; omega))⟩

def readPhase : Block :=
  seq (clearBank 2) (seq (clearBank 3) (seq (clearBank 6) pairBlock))

theorem readPhase_length : readPhase.length=50 := rfl

private theorem readPhase_locations {P : Program} {pc : ℕ} (loc : Occurs P pc readPhase) :
    Occurs P pc (clearBank 2) ∧ Occurs P (pc+9) (clearBank 3) ∧
      Occurs P (pc+18) (clearBank 6) ∧ Occurs P (pc+27) pairBlock := by
  obtain ⟨first,tail⟩ := occurs_seq loc rfl
  obtain ⟨second,tail⟩ := occurs_seq tail rfl
  obtain ⟨third,last⟩ := occurs_seq tail rfl
  exact ⟨first,second,third,last⟩

structure ReadPhaseResult (S : ℕ) (out : Memory) (state head : Row) (rows : List Row) : Prop where
  live : LiveCRT S out state rows
  divisor : NaturalWord out (bank S 2) (widthFor S) head.1
  right : NaturalWord out (bank S 3) (widthFor S) head.2
  scratch : NaturalWord out (bank S 6) (widthFor S) 0
  width : out 212=(head.1.size:ℤ)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2800000 in
theorem readPhase_run (P : Program) (pc S : ℕ) (state row : Row) (rows : List Row) (m : Memory)
    (loc : Occurs P pc readPhase) (live : LiveCRT S m state (row::rows))
    (valid : ValidRow row) (size : row.1.size  ≤  S) (safe : StoreBound (outerBound S) m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+50,out⟩ (25+18*widthFor S+12*row.1.size) (outerBound S) ∧
      ReadPhaseResult S out state row rows := by
  let W := widthFor S
  let B := outerBound S
  let a := bank S 2
  let b := bank S 3
  let wa := (binaryDigits row.1).length
  let wb := (binaryDigits row.2).length
  have waSize : wa=row.1.size := by
    have one : 1  ≤  row.1.size := Nat.size_pos.mpr valid.1.pos
    simp [wa,binaryDigits_width,max_eq_right one]
  have wbSize : wb ≤ row.1.size := by
    dsimp [wb]
    rw [binaryDigits_width]
    exact max_le (Nat.size_pos.mpr valid.1.pos) (Nat.size_le_size valid.2.le)
  have wLo : row.1.size ≤ W := by dsimp [W,widthFor]; omega
  have wA : wa ≤ W := waSize.le.trans wLo
  have wB : wb ≤ W := wbSize.trans wLo
  have lowA : 259 ≤ a := bank_lower S 2
  have lowB : 259 ≤ b := bank_lower S 3
  have ab : a+W ≤ b := banks_apart S 2 3 (by decide)
  have ag : a+W ≤ bank S 6 := banks_apart S 2 6 (by decide)
  have bg : b+W ≤ bank S 6 := banks_apart S 3 6 (by decide)
  have ae : a+W ≤ heapEnd S := bank_in_heap S 2 (by decide)
  have be : b+W ≤ heapEnd S := bank_in_heap S 3 (by decide)
  have boundRaw := heap_before_raw S
  have sites := readPhase_locations loc
  obtain ⟨u,s1,za,h1,fr1⟩ :=
    clearBank_run P pc S 2 m (by decide) sites.1 live.controls live.heap safe
  have state1 := live.keep (fun i lo region => fr1 i lo (interior_bank_outside le_rfl (by decide) region)) h1
  obtain ⟨v,s2,zb,h2,fr2⟩ := clearBank_run P (pc+9) S 3 u (by decide) sites.2.1 state1.controls h1
    (boundedPath_final s1)
  have state2 := state1.keep (fun i lo region => fr2 i lo (interior_bank_outside (j:=3) (by decide) (by decide) region)) h2
  have za2 : NaturalWord v a W 0 :=
    interval_bank_frame za (by decide : 3≠2) le_rfl le_rfl fr2
  obtain ⟨z,s3,zc,h3,fr3⟩ := clearBank_run P (pc+18) S 6 v (by decide) sites.2.2.1 state2.controls h2
    (boundedPath_final s2)
  have lz := state2.keep (fun i lo region => fr3 i lo (interior_bank_outside (j:=6) (by decide) (by decide) region)) h3
  have za3 : NaturalWord z a W 0 :=
    interval_bank_frame za2 (by decide : 6≠2) le_rfl le_rfl fr3
  have zb3 : NaturalWord z b W 0 :=
    interval_bank_frame zb (by decide : 6≠3) le_rfl le_rfl fr3
  obtain ⟨start,startRaw,source⟩ := lz.input
  have sourcePair : ReadRemaining z start ((row.1:ℤ)::(row.2:ℤ)::rowsInput rows) := source
  obtain ⟨out,io,rawA,_,rest,modDigits,resDigits,frame⟩ :=
    read_pair_run P (pc+27) 210 211 start a b B row.1 row.2 (rowsInput rows) z
      (pairBlock_located sites.2.2.2) (by decide) (by decide) (by decide) (by decide)
      lz.controls.modulusAlias lz.controls.residueAlias lowA lowB (by change a+wa ≤ start; omega)
      (by change b+wb ≤ start; omega) (.inl (by change a+wa ≤ b;omega)) sourcePair
      (boundedPath_final s3)
  have c2 : pc+9+9=pc+18 := by omega
  have c3 : pc+18+9=pc+27 := by omega
  have c4 : pc+27+23=pc+50 := by omega
  rw [c2] at s2
  rw [c3] at s3
  rw [c4] at io
  have path := boundedPath_trans (boundedPath_trans (boundedPath_trans s1 s2) s3) io
  have ticks : (4+6*W+(4+6*W)+(4+6*W))+(6*wa+6*wb+13)  ≤  25+18*W+12*row.1.size := by
    omega
  have safeTime : BoundedPath P ⟨pc,m⟩ ⟨pc+50,out⟩ (25+18*W+12*row.1.size) B :=
    boundedPath_mono path ticks
  have cleanLo (i : ℕ) (hi : i < 259) (good : ¬ReadControl i ∧ i≠modulusWidth) :
      out i=z i := frame i good.1 good.2 (.inl (by omega)) (.inl (by omega))
  have cleanFixed (i : ℕ) (ok : 203 ≤ i ∧ i ≤ 205 ∨ i=209 ∨ i=210 ∨ i=211 ∨
      220 ≤ i ∧ i ≤ 233 ∨ 240 ≤ i ∧ i ≤ 242) : out i=z i := by
    apply cleanLo _ (by omega)
    change (¬(i=200 ∨ i=206 ∨ i=246 ∨ i=247 ∨ i=248)) ∧ i≠212
    omega
  have configured : CalibratedControls out S := by
    have c := lz.controls
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact (cleanFixed _ (by decide)).trans c.width
    · exact (cleanFixed _ (by decide)).trans c.scan
    · exact (cleanFixed _ (by decide)).trans c.limit
    · exact (cleanFixed _ (by decide)).trans c.sourceSize
    · intro i hi
      exact (cleanFixed _ (by omega)).trans (c.bankAddr i hi)
    · exact (cleanFixed _ (by decide)).trans c.modulusAlias
    · exact (cleanFixed _ (by decide)).trans c.residueAlias
    · exact (cleanFixed _ (by decide)).trans c.zero
    · exact (cleanFixed _ (by decide)).trans c.one
    · exact (cleanFixed _ (by decide)).trans c.seed
  have highClean (i : ℕ) (lo : 259 ≤ i)
      (oa : i < a ∨ a+wa ≤ i) (ob : i < b ∨ b+wb ≤ i) : out i=z i :=
    frame i (readControl_below (by omega)) (by change i≠212;omega) oa ob
  have heap : BinaryHeap (heapEnd S) out :=
    read_pair_binaryHeap h3 modDigits resDigits frame
  have lout : LiveCRT S out state rows := by
    apply lz.keepShape configured heap
    · intro i lo region
      have A := interior_bank_outside le_rfl (by decide : 2 < 13) region
      have B' := interior_bank_outside (by decide : 2 ≤ 3) (by decide : 3 < 13) region
      exact highClean i lo (A.imp_right (by change a+W  ≤  i → a+wa ≤ i;omega))
        (B'.imp_right (by change b+W  ≤  i → b+wb ≤ i;omega))
    · refine ⟨start+4+wa+wb,by omega,rest⟩
  have padA : NaturalWord out a W row.1 := by
    apply decoded_naturalWord wA modDigits
    intro i lo hi
    change wa ≤ i at lo
    rw [highClean _ (by omega) (.inr (by omega)) (.inl (by omega)),za3.digits i hi]
    simp [bit]
  have padB : NaturalWord out b W row.2 := by
    apply decoded_naturalWord wB resDigits
    intro i lo hi
    change wb ≤ i at lo
    rw [highClean _ (by omega) (.inr (by omega)) (.inr (by omega)),zb3.digits i hi]
    simp [bit]
  have clear6 : NaturalWord out (bank S 6) W 0 := by
    apply zc.transport
    intro i hi
    have low6 := bank_lower S 6
    exact highClean _ (by omega) (.inr (by omega)) (.inr (by omega))
  have widthReg : out 212=(row.1.size:ℤ) := by
    change out 212=(wa:ℤ) at rawA
    simpa only [waSize] using rawA
  exact ⟨out,safeTime,⟨lout,padA,padB,clear6,widthReg⟩⟩

end CRT.BitRAM
end

@[expose] public section
namespace CRT.BitRAM
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine

theorem NaturalWord.high_framed {m out : Memory} {base widths value dest count : ℕ}
    (word : NaturalWord m base widths value) (high : 128 ≤ base)
    (apart : base+widths ≤ dest ∨ dest+count ≤ base)
    (frame : ∀ i, 128 ≤ i → (i < dest ∨ dest+count ≤ i) → out i=m i) :
    NaturalWord out base widths value := by
  apply word.transport
  intro i hi
  exact frame _ (by omega) (by rcases apart with a|a <;> omega)

theorem NaturalWord.as_inverseWord {m : Memory} {reg addr w x : ℕ}
    (word : NaturalWord m addr w x) (address : m reg=(addr:ℤ)) :
    InverseWord m reg addr w (x:ℤ) := ⟨address,word.binary,word.value⟩

theorem NaturalWord.of_inverseWord {m : Memory} {reg addr w x : ℕ}
    (word : InverseWord m reg addr w (x:ℤ)) : NaturalWord m addr w x :=
  NaturalWord.of_value word.bits word.value_eq

/-- The high frame of an arithmetic block and the bits it overwrites
suffice to preserve the entire shared binary heap. -/
theorem heap_after_frame {m out : Memory} {base width stop : ℕ}
    (heap : BinaryHeap stop m)
    (bits : ∀ j < width, out (base+j)=0 ∨ out (base+j)=1)
    (frame : ∀ i, 128 ≤ i → (i < base ∨ base+width ≤ i) → out i=m i) :
    BinaryHeap stop out := by
  intro i hi cap
  by_cases here : base ≤ i ∧ i < base+width
  · have ix : i=base+(i-base) := by omega
    rcases bits (i-base) (by omega) with zero|one
    · rw [ix,zero]
      decide
    · rw [ix,one]
      decide
  · rw [frame i (by omega) (by omega)]
    exact heap i hi cap

theorem heap_after_naturalWord {m out : Memory} {base width stop x : ℕ}
    (heap : BinaryHeap stop m) (word : NaturalWord out base width x)
    (frame : ∀ i, 128 ≤ i → (i < base ∨ base+width ≤ i) → out i=m i) :
    BinaryHeap stop out := heap_after_frame heap word.binary frame

end CRT.BitRAM
end

@[expose] public section
namespace CRT.BitRAM
open ANTLocal.IntRAM
open ANT.Ch4
open TwoSquaresMachine.Assembly TwoSquaresMachine.Timing TwoSquaresMachine.Multiplication
open AdaptiveDivision hiding BoundedPath
open AdaptiveDivision.StoreSafety InverseMachine
open CRT.BinaryMerge

def correctionSumPorts : AddPorts := ⟨223,222,227,214⟩
def correctionDifferencePorts : AddPorts := ⟨227,225,228,214⟩
def correctionProductPorts : MultiplyPorts := ⟨228,226,229,233,214,216⟩
def correctionReductionPorts : ReduceRegisters := ⟨230,222,229,214,216⟩

def correctionBlock : Block :=
  seq (stagedCombine correctionSumPorts false)
    (seq (stagedCombine correctionDifferencePorts true)
      (seq (configuredMultiplyAdd correctionProductPorts) (reduce correctionReductionPorts)))

theorem correctionBlock_length : correctionBlock.length=179 := rfl

def correctionClock (h : ℕ) : ℕ :=
  (7+15*(h+1)) + ((7+15*(h+1)) + ((18+20*(2*h+2)+(h+1)*(12+23*(2*h+2))) +
    (15+6*(h+1)+(2*h+2)*(20+32*(h+1)))))

structure CorrectionControls (mem : Memory) (S h : ℕ) : Prop where
  ptr : ∀ j ∈ [2,3,5,6,7,8,9,10,13], mem (220+j)=(bank S j:ℤ)
  narrow : mem 214=((h+1:ℕ):ℤ)
  twice : mem 216=((2*h+2:ℕ):ℤ)
  zero : mem regZero=0
  one : mem regOne=1
  seed : mem regSeed=260

theorem CorrectionControls.framed {m out : Memory} {S h : ℕ}
    (controls : CorrectionControls m S h)
    (same : ∀ i, 128 ≤ i → i < 259 → out i=m i) :
    CorrectionControls out S h := by
  refine ⟨?_,(same _ (by decide) (by decide)).trans controls.narrow,
    (same _ (by decide) (by decide)).trans controls.twice,
    (same _ (by decide) (by decide)).trans controls.zero,
    (same _ (by decide) (by decide)).trans controls.one,
    (same _ (by decide) (by decide)).trans controls.seed⟩
  intro j which
  have hi : j ≤ 13 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at which
    rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  rw [same _ (by omega) (by omega)]
  exact controls.ptr j which

def OutsideCorrectionBanks (S i : ℕ) : Prop :=
  ∀ j ∈ [7,8,9,10], i < bank S j ∨ bank S j+widthFor S ≤ i

private theorem correction_sites {P : Program} {pc : ℕ} (loc : Occurs P pc correctionBlock) :
    Occurs P pc (stagedCombine correctionSumPorts false) ∧
    Occurs P (pc+21) (stagedCombine correctionDifferencePorts true) ∧
    Occurs P (pc+42) (configuredMultiplyAdd correctionProductPorts) ∧
    Occurs P (pc+110) (reduce correctionReductionPorts) := by
  obtain ⟨first,second⟩ := ExtendedEuclid.occurs_seq loc rfl
  obtain ⟨sub,tail⟩ := ExtendedEuclid.occurs_seq second rfl
  obtain ⟨mul,last⟩ := ExtendedEuclid.occurs_seq tail rfl
  exact ⟨first,sub,mul,last⟩

private theorem bankBound (S i w : ℕ) (idx : i ≤ 20) (hw : w ≤ widthFor S) :
    bank S i+w ≤ outerBound S := by
  have bankIn := bank_in_heap S i idx
  have heapIn := heap_before_raw S
  have inputIn := inputs_in_bound S
  omega

private theorem beforeBank (S i j w : ℕ) (order : i < j) (hw : w ≤ widthFor S) :
    bank S i+w ≤ bank S j :=
  (Nat.add_le_add_left hw _).trans (banks_apart S i j order)

private theorem otherBank {m out : Memory} (S i j w v x : ℕ)
    (distinct : i ≠ j) (wFit : w ≤ widthFor S) (vFit : v ≤ widthFor S)
    (word : NaturalWord m (bank S i) w x)
    (frame : ∀ q, 128 ≤ q → (q < bank S j ∨ bank S j+v ≤ q) → out q=m q) :
    NaturalWord out (bank S i) w x := by
  apply outside_word word frame (by unfold bank; omega)
  rcases lt_or_gt_of_ne distinct with less|greater
  · exact .inl (beforeBank S i j w less wFit)
  · exact .inr (beforeBank S j i v greater vFit)

private theorem controlKept {m out : Memory} {S j v : ℕ}
    (frame : ∀ i, 128 ≤ i → (i < bank S j ∨ bank S j+v ≤ i) → out i=m i) :
    ∀ i, 128 ≤ i → i < 259 → out i=m i := by
  intro i hi il
  apply frame i hi
  left
  unfold bank
  omega

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
/-- A single bounded tape computes the natural correction. It performs two
signed-free additions/subtractions, one rectangular bit product, and the
single remaining Euclidean reduction. It preserves unrelated caller banks. -/
theorem correction_run (P : Program) (pc S n m a b : ℕ) (mem : Memory)
    (loc : Occurs P pc correctionBlock)
    (width : m.size ≤ S) (valid : ValidRow (m,b))
    (ctrl : CorrectionControls mem S m.size)
    (modulus : NaturalWord mem (bank S 2) (m.size+1) m)
    (residue : NaturalWord mem (bank S 3) (m.size+1) b)
    (oldRemainder : NaturalWord mem (bank S 5) (m.size+1) (a%m))
    (inverse : NaturalWord mem (bank S 6) (2*m.size+2) (ANT.Ch4.inverseMod m (n%m)).toNat)
    (empty : NaturalWord mem (bank S 13) (2*m.size+2) 0)
    (heap : BinaryHeap (heapEnd S) mem) (safe : StoreBound (outerBound S) mem) :
    ∃ out, BoundedPath P ⟨pc,mem⟩ ⟨pc+179,out⟩ (correctionClock m.size) (outerBound S) ∧
      NaturalWord out (bank S 10) (m.size+1) (correction n m a b) ∧
      BinaryHeap (heapEnd S) out ∧
      ∀ i, 128 ≤ i → OutsideCorrectionBanks S i → out i=mem i := by
  let h := m.size
  let w := h+1
  let u := 2*h+2
  let B := outerBound S
  let L := scanEnvelope S
  let stop := heapEnd S
  let delta := b+m-a%m
  let iv := (ANT.Ch4.inverseMod m (n%m)).toNat
  have dim := active_widths S h width
  have ws : w ≤ widthFor S := dim.1
  have us : u ≤ widthFor S := dim.2.2.1
  have small := raw_correction_fits n m a b valid.1 valid.2
  have pos : 0 < m := valid.1.pos
  have fitProd : delta*iv < 2^u :=
    small.2.2.2.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp [u,h];omega))
  have frameSmall (i : ℕ) (hi : i ≤ 20) : 259 ≤ bank S i := (bank_guard S i hi).1
  obtain ⟨sumAt,diffAt,productAt,reduceAt⟩ := correction_sites loc
  obtain ⟨plus,sumPath,sumWord,sumFrame⟩ :=
    stagedCombine_run P pc (bank S 3) (bank S 2) (bank S 7) w b m B correctionSumPorts mem false sumAt
      (by decide) (by decide) (by decide) (by decide)
      (ctrl.ptr 3 (by decide)) (ctrl.ptr 2 (by decide)) (ctrl.ptr 7 (by decide)) ctrl.narrow
      (frameSmall 3 (by decide)) (frameSmall 2 (by decide)) (frameSmall 7 (by decide))
      (.inr (.inl (beforeBank S 3 7 w (by decide) ws)))
      (.inr (.inl (beforeBank S 2 7 w (by decide) ws)))
      residue modulus small.1 safe
      (bankBound S 3 w (by decide) ws) (bankBound S 2 w (by decide) ws)
      (bankBound S 7 w (by decide) ws)
  have ctrl₁ := ctrl.framed (controlKept sumFrame)
  have mod₁ := otherBank S 2 7 w w m (by decide) ws ws modulus sumFrame
  have old₁ := otherBank S 5 7 w w (a%m) (by decide) ws ws oldRemainder sumFrame
  have iv₁ := otherBank S 6 7 u w iv (by decide) us ws inverse sumFrame
  have empty₁ := otherBank S 13 7 u w 0 (by decide) us ws empty sumFrame
  have heap₁ := heap_after_word sumWord sumFrame heap
  obtain ⟨minus,diffPath,diffWord,diffFrame⟩ :=
    stagedCombine_run P (pc+21) (bank S 7) (bank S 5) (bank S 8) w (b+m) (a%m) B
      correctionDifferencePorts plus true diffAt (by decide) (by decide) (by decide) (by decide)
      (ctrl₁.ptr 7 (by decide)) (ctrl₁.ptr 5 (by decide)) (ctrl₁.ptr 8 (by decide)) ctrl₁.narrow
      (frameSmall 7 (by decide)) (frameSmall 5 (by decide)) (frameSmall 8 (by decide))
      (.inr (.inl (beforeBank S 7 8 w (by decide) ws)))
      (.inr (.inl (beforeBank S 5 8 w (by decide) ws)))
      sumWord old₁ small.2.1 (bound_at_end sumPath)
      (bankBound S 7 w (by decide) ws) (bankBound S 5 w (by decide) ws)
      (bankBound S 8 w (by decide) ws)
  have diffPath' : BoundedPath P ⟨pc+21,plus⟩ ⟨pc+42,minus⟩ (7+15*w) B := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using diffPath
  have ctrl₂ := ctrl₁.framed (controlKept diffFrame)
  have mod₂ := otherBank S 2 8 w w m (by decide) ws ws mod₁ diffFrame
  have iv₂ := otherBank S 6 8 u w iv (by decide) us ws iv₁ diffFrame
  have empty₂ := otherBank S 13 8 u w 0 (by decide) us ws empty₁ diffFrame
  have heap₂ := heap_after_word diffWord diffFrame heap₁
  have geom : MulAddGeometry (bank S 8) (bank S 6) (bank S 9) (bank S 13) w u B :=
    ⟨⟨frameSmall 8 (by decide),frameSmall 6 (by decide),frameSmall 9 (by decide),
      bankBound S 8 w (by decide) ws,bankBound S 6 u (by decide) us,bankBound S 9 u (by decide) us,
      .inl (beforeBank S 8 9 w (by decide) ws),.inl (beforeBank S 6 9 u (by decide) us)⟩,
      frameSmall 13 (by decide),bankBound S 13 u (by decide) us,
      .inr (beforeBank S 9 13 u (by decide) us)⟩
  obtain ⟨multiplied,productPath,rawWord,productFrame⟩ :=
    configuredMultiplyAdd_run P (pc+42) (bank S 8) (bank S 6) (bank S 9) (bank S 13)
      w u delta iv 0 B minus correctionProductPorts productAt
      (by constructor <;> decide) (by decide) geom
      (ctrl₂.ptr 8 (by decide)) (iv₂.as_inverseWord (ctrl₂.ptr 6 (by decide)))
      (ctrl₂.ptr 9 (by decide)) (empty₂.as_inverseWord (ctrl₂.ptr 13 (by decide)))
      ctrl₂.twice ctrl₂.narrow diffWord.digits small.2.2.1
      (by simpa only [Nat.zero_add] using fitProd) (bound_at_end diffPath')
  have productPath' : BoundedPath P ⟨pc+42,minus⟩ ⟨pc+110,multiplied⟩
      (18+20*u+w*(12+23*u)) B := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using productPath
  have product : NaturalWord multiplied (bank S 9) u (delta*iv) := by
    simpa only [Nat.zero_add] using NaturalWord.of_inverseWord rawWord
  have ctrl₃ := ctrl₂.framed (controlKept productFrame)
  have mod₃ := otherBank S 2 9 w u m (by decide) ws us mod₂ productFrame
  have heap₃ := heap_after_word product productFrame heap₂
  have geomDiv : ScanBanks (bank S 10) (bank S 2) (bank S 9) w u :=
    ⟨(show 64 ≤ 259 by decide).trans (frameSmall 10 (by decide)),
      (show 64 ≤ 259 by decide).trans (frameSmall 2 (by decide)),
      (show 64 ≤ 259 by decide).trans (frameSmall 9 (by decide)),
      .inr (beforeBank S 2 10 w (by decide) ws), .inr (beforeBank S 9 10 u (by decide) us)⟩
  have divisorBound : 2*(m:ℤ)≤2^w := by
    dsimp only [w,h]
    rw [pow_succ]
    have hw := Nat.lt_size_self m
    exact_mod_cast (show 2*m ≤ (2:ℕ)^m.size*2 by omega)
  have envW : widthFor S ≤ L := dim.2.2.2
  have heapRoom : 264+5*L ≤ B := by
    have hh := heap_strict S
    have hh' := heap_before_raw S
    have hb := inputs_in_bound S
    dsimp [L,B] at *
    omega
  obtain ⟨out,reducePath,correctionWord,heap₄,reduceFrame⟩ :=
    reduce_run P (pc+110) (bank S 10) (bank S 2) (bank S 9) w u (delta*iv) m L stop B
      correctionReductionPorts multiplied reduceAt (by constructor <;> unfold StablePort <;> decide)
      (ctrl₃.ptr 10 (by decide)) (ctrl₃.ptr 2 (by decide)) (ctrl₃.ptr 9 (by decide))
      ctrl₃.narrow ctrl₃.twice ctrl₃.zero ctrl₃.one ctrl₃.seed
      (bank_guard S 10 (by decide)) (bank_guard S 2 (by decide)) (bank_guard S 9 (by decide))
      geomDiv product mod₃ pos divisorBound ⟨by dsimp [w]; omega,by omega⟩ (by omega)
      (heap_strict S) heapRoom heap₃ (bound_at_end productPath')
  have data : NaturalWord out (bank S 10) (m.size+1) (correction n m a b) := by
    rw [correction_raw]
    exact correctionWord
  have tailPath : BoundedPath P ⟨pc+110,multiplied⟩ ⟨pc+179,out⟩
      (15+6*w+u*(20+32*w)) B := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using reducePath
  have joined := boundedPath_trans sumPath (boundedPath_trans diffPath'
    (boundedPath_trans productPath' tailPath))
  refine ⟨out,joined,data,heap₄,?_⟩
  intro i hi apart
  exact (reduceFrame i hi (by have t := apart 10 (by decide);omega)).trans
    ((productFrame i hi (by have t := apart 9 (by decide);omega)).trans
      ((diffFrame i hi (by have t := apart 8 (by decide);omega)).trans
        (sumFrame i hi (by have t := apart 7 (by decide);omega))))


/-- The two linear passes and both rectangular operations fit one
per-modulus-width budget. -/
theorem correctionClock_le (h W : ℕ) (hPos : 0 < h) (space : 2*h+2 ≤ W) :
    correctionClock h ≤ 256*W*h := by
  let w := h+1
  let u := 2*h+2
  have uW : u ≤ W := space
  have wW : w ≤ W := by dsimp [w]; omega
  have wp : 0 < W := by omega
  have ww : w ≤ 2*h := by dsimp [w]; omega
  have rect : w*u ≤ 2*(W*h) := by
    exact (Nat.mul_le_mul ww uW).trans_eq (by ring)
  have rect' : u*w ≤ 2*(W*h) := by simpa only [Nat.mul_comm u w] using rect
  have linear : 7+15*w ≤ 22*(W*h) := by
    simpa using rectangular_budget 7 15 0 0 0 w 1 1 2 W h wp hPos
      (by simpa using wW) (by simp) (by simp)
  have product : 18+20*u+w*(12+23*u) ≤ 96*(W*h) := by
    simpa using rectangular_budget 18 20 12 23 w u 1 1 2 W h wp hPos
      (by simpa using uW) (by simpa using wW) rect
  have reduceCost : 15+6*w+u*(20+32*w) ≤ 105*(W*h) := by
    simpa using rectangular_budget 15 6 20 32 u w 1 1 2 W h wp hPos
      (by simpa using wW) (by simpa using uW) rect'
  change (7+15*w)+((7+15*w)+((18+20*u+w*(12+23*u))+
    (15+6*w+u*(20+32*w)))) ≤256*W*h
  rw [Nat.mul_assoc]
  omega

theorem outsideCorrection_word {m out : Memory} (S j w x : ℕ)
    (distinct : j ∉ [7,8,9,10]) (span : w ≤ widthFor S)
    (word : NaturalWord m (bank S j) w x)
    (frame : ∀ i, 128 ≤ i → OutsideCorrectionBanks S i → out i=m i) :
    NaturalWord out (bank S j) w x := by
  apply word.transport
  intro i hi
  apply frame _ (by unfold bank;omega)
  intro k mem
  have diff : j ≠ k := fun eq => distinct (eq ▸ mem)
  rcases lt_or_gt_of_ne diff with small|large
  · have h := beforeBank S j k w small span
    exact .inl (by omega)
  · have h := banks_apart S k j large
    exact .inr (by omega)

theorem correctionControls_keep {m out : Memory} {S : ℕ}
    (frame : ∀ i, 128 ≤ i → OutsideCorrectionBanks S i → out i=m i)
    (i : ℕ) (hi : 128 ≤ i) (small : i < 259) : out i=m i := by
  apply frame i hi
  intro j inBank
  left
  unfold bank
  omega

end CRT.BitRAM
end

@[expose] public section
namespace CRT.BitRAM
open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (deterministicCode)
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final)
open ANT.Ch4.ExtendedEuclid (occurs_seq)
open CRT.BinaryMerge CRT.BinaryInverse CRT.SerialIO

def roundCore : Block :=
  seq (reduce (newModPort 4 0)) (seq (reduce (newModPort 5 1))
    (seq preparedInverse (seq correctionBlock commitMerge)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3200000 in
theorem roundCore_sites {P : Program} {pc : ℕ} (loc : Occurs P pc roundCore) :
    Occurs P pc (reduce (newModPort 4 0)) ∧ Occurs P (pc+69) (reduce (newModPort 5 1)) ∧
    Occurs P (pc+138) preparedInverse ∧ Occurs P (pc+511) correctionBlock ∧
    Occurs P (pc+690) commitMerge := by
  obtain ⟨reduceN,next⟩ := occurs_seq loc rfl
  obtain ⟨reduceA,next⟩ := occurs_seq next rfl
  obtain ⟨inverse,next⟩ := occurs_seq next rfl
  obtain ⟨correct,last⟩ := occurs_seq next rfl
  exact ⟨reduceN,reduceA,inverse,correct,last⟩

private theorem narrowWord {m : Memory} {p x w : ℕ} {S : ℕ}
    (source : NaturalWord m p (widthFor S) x) (limit : w ≤ widthFor S) (need : x.size ≤ w) :
    NaturalWord m p w x :=
  source.fit_narrow limit ((Nat.lt_size_self x).trans_le (Nat.pow_le_pow_right (by decide) need))

private theorem bankframe_small {m out : Memory} {S j w : ℕ}
    (frame : ∀ i, 128 ≤ i → (i < bank S j ∨ bank S j+w ≤ i) → out i=m i)
    (i : ℕ) (hi : 128 ≤ i) (lo : i < 259) :
    out i=m i :=
  frame i hi (.inl (lo.trans_le (bank_lower S j)))

private theorem persistence_slots {S i j w : ℕ} (lo : 2 ≤ j) (hi : j < 13)
    (short : w ≤ widthFor S) (h : OutsidePersistent S i) :
    i < bank S j ∨ bank S j+w ≤ i := by
  rcases h with before|after
  · by_cases eq : j=2
    · simpa [eq] using (Or.inl before : i < bank S 2 ∨ bank S 2+w ≤ i)
    · have gap := banks_apart S 2 j (by omega)
      exact .inl (by omega)
  · have gap := banks_apart S j 13 hi
    exact .inr (by omega)

theorem wide_scan_clock (S h : ℕ) (one : 0 < h) (short : h+1 ≤ widthFor S) :
    15+6*(h+1)+widthFor S*(20+32*(h+1)) ≤ 120*widthFor S*h := by
  let W := widthFor S
  have pos : 0 < W := widthFor_pos S
  have w : W ≤ W*h := Nat.le_mul_of_pos_right _ one
  have u : h ≤ W*h := Nat.le_mul_of_pos_left _ pos
  change 15+6*(h+1)+W*(20+32*(h+1)) ≤ 120*W*h
  rw [Nat.mul_assoc,show W*(20+32*(h+1))=52*W+32*(W*h) by ring]
  omega

theorem commit_clock (S h : ℕ) (one : 0 < h) :
    44+52*widthFor S+2*h*(12+23*widthFor S) ≤ 200*widthFor S*h := by
  let W := widthFor S
  have pos : 0 < W := widthFor_pos S
  have w : W ≤ W*h := Nat.le_mul_of_pos_right _ one
  have u : h ≤ W*h := Nat.le_mul_of_pos_left _ pos
  change 44+52*W+2*h*(12+23*W) ≤ 200*W*h
  rw [show 2*h*(12+23*W)=24*h+46*(W*h) by ring,Nat.mul_assoc 200 W h]
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem roundCore_run (P : Program) (pc S N : ℕ) (m : Memory) (s r : Row) (rows : List Row)
    (loc : Occurs P pc roundCore) (live : LiveCRT S m s rows)
    (dim : Dimensions m S r.1.size) (narrow : r.1.size ≤ S) (global : N.size ≤ S)
    (hr : ValidRow r) (range : s.2 < s.1) (cop : s.1.Coprime r.1) (cap : s.1*r.1 ≤ N)
    (modWord : NaturalWord m (bank S 2) (widthFor S) r.1)
    (resWord : NaturalWord m (bank S 3) (widthFor S) r.2)
    (invBlank : NaturalWord m (bank S 6) (widthFor S) 0)
    (safe : StoreBound (outerBound S) m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+844,out⟩ (9000*widthFor S*r.1.size) (outerBound S) ∧
      LiveCRT S out (merge s r) rows := by
  let h := r.1.size
  let W := widthFor S
  have hPos : 0 < h := Nat.size_pos.mpr hr.1.pos
  have Wpos : 0 < W := widthFor_pos S
  have w1 : h+1 ≤ W := (active_widths S h narrow).1
  have w2 : h+2 ≤ W := (active_widths S h narrow).2.1
  have w3 : 2*h+2 ≤ W := (active_widths S h narrow).2.2.1
  have modShort := narrowWord modWord w1 (by omega : r.1.size ≤ h+1)
  have resShort := narrowWord resWord w1 ((Nat.size_le_size hr.2.le).trans (by omega : r.1.size ≤ h+1))
  have sites := roundCore_sites loc
  obtain ⟨u,divN,remN,hU,fU⟩ :=
    reduce_at_modulus_run P pc S 4 0 s.1 r.1 m (by decide) (by decide) (by decide) (by decide)
      sites.1 live.controls dim narrow hr.1.pos live.modulus modShort live.heap safe
  have lU := live.keep (fun i hi p => fU i hi (persistence_slots (by decide : 2 ≤ 4) (by decide) w1 p)) hU
  have dU := dim.transport (bankframe_small fU)
  have mU := interval_bank_frame modShort (by decide : 4 ≠ 2) w1 w1 fU
  have rU := interval_bank_frame resShort (by decide : 4 ≠ 3) w1 w1 fU
  have bU := interval_bank_frame invBlank (by decide : 4 ≠ 6) w1 le_rfl fU
  obtain ⟨v,divA,remA,hV,fV⟩ :=
    reduce_at_modulus_run P (pc+69) S 5 1 s.2 r.1 u (by decide) (by decide) (by decide) (by decide)
      sites.2.1 lU.controls dU narrow hr.1.pos lU.value mU lU.heap (boundedPath_final divN)
  have lV := lU.keep (fun i hi p => fV i hi (persistence_slots (by decide : 2 ≤ 5) (by decide) w1 p)) hV
  have dV := dU.transport (bankframe_small fV)
  have mV := interval_bank_frame mU (by decide : 5 ≠ 2) w1 w1 fV
  have rV := interval_bank_frame rU (by decide : 5 ≠ 3) w1 w1 fV
  have rNV := interval_bank_frame remN (by decide : 5 ≠ 4) w1 w1 fV
  have bV := interval_bank_frame bU (by decide : 5 ≠ 6) w1 le_rfl fV
  have denV : NaturalWord v (bank S 2) h r.1 :=
    mV.fit_narrow (by omega) (Nat.lt_size_self _)
  obtain ⟨x,runInv,inv,hX,fX⟩ :=
    inverse_for_crt_run P (pc+138) S s.1 r.1 v sites.2.2.1 dV narrow hr.1 cop
      denV rNV bV lV.scratchBlank lV.heap (boundedPath_final divA)
  have lX := lV.keep (fun i hi p => fX i hi (persistence_slots (by decide : 2 ≤ 6) (by decide) w2 p)) hX
  have dX := dV.transport (bankframe_small fX)
  have mX := interval_bank_frame mV (by decide : 6 ≠ 2) w2 w1 fX
  have rX := interval_bank_frame rV (by decide : 6 ≠ 3) w2 w1 fX
  have aX := interval_bank_frame remA (by decide : 6 ≠ 5) w2 w1 fX
  have zX := narrowWord lX.zeroWord w3 (by simp)
  have cX : CorrectionControls x S h := by
    refine ⟨?_,dX.remainder,dX.productWidth,lX.controls.zero,lX.controls.one,lX.controls.seed⟩
    intro j member
    apply lX.controls.bankAddr j
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨y,runCorrection,correct,hY,fY⟩ :=
    correction_run P (pc+511) S s.1 r.1 s.2 r.2 x sites.2.2.2.1 narrow hr cX
      mX rX aX inv zX lX.heap (boundedPath_final runInv)
  have lY := lX.keep (fun i hi p => fY i hi (by
    intro j inside
    have lower : 2 ≤ j := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
      rcases inside with rfl|rfl|rfl|rfl <;> decide
    have upper : j < 13 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
      rcases inside with rfl|rfl|rfl|rfl <;> decide
    exact persistence_slots lower upper le_rfl p)) hY
  have dY := dX.transport (correctionControls_keep fY)
  have mY := outsideCorrection_word S 2 (h+1) r.1 (by decide) w1 mX fY
  have mFinal : NaturalWord y (bank S 2) h r.1 := mY.fit_narrow (by omega) (Nat.lt_size_self _)
  have cFinal : NaturalWord y (bank S 10) h (correction s.1 r.1 s.2 r.2) :=
    correct.fit_narrow (by omega) ((correction_lt s.1 r.1 s.2 r.2 hr.1.pos).trans (Nat.lt_size_self _))
  have outFits := merged_output_fits s r range hr cop N W cap (by unfold W widthFor;omega)
  obtain ⟨out,commit,wordN,wordA,heapOut,frameOut⟩ :=
    commitMerge_run P (pc+690) S s.1 s.2 r.1 (correction s.1 r.1 s.2 r.2) h y sites.2.2.2.2
      lY.controls dY.hReg (by omega) lY.modulus lY.value mFinal cFinal lY.zeroWord
      outFits.1 outFits.2 lY.heap (boundedPath_final runCorrection)
  have low (i : ℕ) (hi : 128 ≤ i) (upper : i < 259) : out i=y i :=
    frameOut i hi (.inl (upper.trans_le (bank_lower S 0)))
  have formula := merge_correction s r hr
  have final : LiveCRT S out (merge s r) rows := by
    rw [formula]
    refine ⟨lY.controls.transport low,heapOut,?_,wordN,wordA,lY.zeroWord.transport ?_,?_⟩
    · intro i li hi
      rw [frameOut i (by omega) (.inl hi)]
      exact lY.scratchBlank i li hi
    · intro i hi
      have e := bank_lower S 13
      exact frameOut _ (by omega) (.inr (by omega))
    · obtain ⟨start,lim,rd⟩ := lY.input
      exact ⟨start,lim,ReadRemaining.underFrame rd lim
        ⟨low _ (by decide) (by decide),low _ (by decide) (by decide)⟩
        (fun i hi => by
          have e := bank_in_heap S 13 (by decide)
          have k := bank_lower S 13
          exact frameOut i (by omega) (.inr (by omega)))⟩
  let scan := 15+6*(h+1)+W*(20+32*(h+1))
  let pay := 44+52*W+2*h*(12+23*W)
  have bscan : scan ≤ 120*(W*h) := by
    simpa only [Nat.mul_assoc] using wide_scan_clock S h hPos w1
  have bcorr : correctionClock h ≤ 256*(W*h) := by
    simpa only [Nat.mul_assoc] using correctionClock_le h W hPos w3
  have bcommit : pay ≤ 200*(W*h) := by simpa only [Nat.mul_assoc 200 (widthFor S) h] using commit_clock S h hPos
  have all := boundedPath_trans divN (boundedPath_trans divA
    (boundedPath_trans runInv (boundedPath_trans runCorrection commit)))
  refine ⟨out,boundedPath_mono all ?_,final⟩
  change scan+(scan+(8000*W*h+(correctionClock h+pay))) ≤ 9000*W*h
  rw [Nat.mul_assoc 8000 W h,Nat.mul_assoc 9000 W h]
  omega

end CRT.BitRAM
end

@[expose] public section
namespace CRT.BitRAM

open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.TwoSquaresMachine.Assembly
open CRT.BinaryMerge
open CRT.SerialIO (sourceSize)

def calibrateWidthWrites : List ControlWrite :=
  [⟨203,.mul,reg sourceSize,imm 2⟩,⟨203,.add,reg 203,imm 6⟩,
   ⟨204,.mul,reg 203,imm 64⟩,⟨205,.mul,reg 204,imm 5⟩,
   ⟨205,.add,reg 205,imm 265⟩]

def calibrateBankWrites (j : ℕ) : List ControlWrite :=
  [⟨220+j,.mul,reg 203,imm (64+j:ℕ)⟩,⟨220+j,.add,reg (220+j),imm 259⟩]

def calibrateAliasWrites : List ControlWrite :=
  [ControlWrite.copy 210 222, ControlWrite.copy 211 223,
   ControlWrite.literal 240 0,ControlWrite.literal 241 1,ControlWrite.literal 242 260]

def calibrateWrites : List ControlWrite :=
  calibrateWidthWrites ++ (List.range 14).flatMap calibrateBankWrites ++ calibrateAliasWrites

theorem calibration_append {B : ℕ} {l r : List ControlWrite} {m z out : Memory}
    (left : ControlTrace B l m z) (right : ControlTrace B r z out) :
    ControlTrace B (l++r) m out := by
  induction left with
  | empty _ => exact right
  | next a b c d rest ih => exact .next a b c d (ih right)

private theorem calibration_bound (S : ℕ) :
    heapEnd S ≤ outerBound S := by
  have h := heap_before_raw S
  have r := inputs_in_bound S
  omega

private theorem calibration_width_bounds (S : ℕ) :
    2*S ≤ outerBound S ∧ 2*S+6 ≤ outerBound S ∧ 64*widthFor S ≤ outerBound S ∧
      5*scanEnvelope S ≤ outerBound S ∧ heapEnd S ≤ outerBound S := by
  have h := calibration_bound S
  simp only [heapEnd,scanEnvelope,widthFor] at *
  omega

set_option maxHeartbeats 1400000 in
theorem calibration_width_trace (S : ℕ) (m : Memory) (s : m sourceSize=(S:ℤ)) :
    ∃ out, ControlTrace (outerBound S) calibrateWidthWrites m out ∧
      out 203=(widthFor S:ℤ) ∧ out 204=(scanEnvelope S:ℤ) ∧ out 205=(heapEnd S:ℤ) := by
  let a := Function.update m 203 ((2*S:ℕ):ℤ)
  let b := Function.update a 203 (widthFor S:ℤ)
  let c := Function.update b 204 (scanEnvelope S:ℤ)
  let d := Function.update c 205 ((5*scanEnvelope S:ℕ):ℤ)
  let out := Function.update d 205 (heapEnd S:ℤ)
  obtain ⟨long,wide,scale,fiveCap,full⟩ := calibration_width_bounds S
  refine ⟨out,?_,?_,?_,?_⟩
  · apply ControlTrace.next (x:=(S:ℤ)) (y:=2) (z:=(2*S:ℕ))
    · exact congrArg some s
    · rfl
    · change some ((S:ℤ)*2)=some ((2*S:ℕ):ℤ)
      simp [Nat.cast_mul,mul_comm]
    · simpa only [Int.natAbs_natCast] using long
    apply ControlTrace.next (x:=(2*S:ℕ)) (y:=6) (z:=(widthFor S:ℤ))
    · change some (a 203)=some ((2*S:ℕ):ℤ)
      simp [a]
    · rfl
    · change some (((2*S:ℕ):ℤ)+6)=some ((widthFor S:ℕ):ℤ)
      simp [widthFor,Nat.cast_add]
    · simpa only [Int.natAbs_natCast,widthFor] using wide
    apply ControlTrace.next (x:=(widthFor S:ℤ)) (y:=64) (z:=(scanEnvelope S:ℤ))
    · change some (b 203)=some (widthFor S:ℤ)
      simp [b]
    · rfl
    · change some ((widthFor S:ℤ)*64)=some (scanEnvelope S:ℤ)
      simp [scanEnvelope,Nat.cast_mul,mul_comm]
    · simpa only [Int.natAbs_natCast,scanEnvelope] using scale
    apply ControlTrace.next (x:=(scanEnvelope S:ℤ)) (y:=5) (z:=(5*scanEnvelope S:ℕ))
    · change some (c 204)=some (scanEnvelope S:ℤ)
      simp [c]
    · rfl
    · change some ((scanEnvelope S:ℤ)*5)=some ((5*scanEnvelope S:ℕ):ℤ)
      simp [Nat.cast_mul,mul_comm]
    · simpa only [Int.natAbs_natCast] using fiveCap
    apply ControlTrace.next (x:=(5*scanEnvelope S:ℕ)) (y:=265) (z:=(heapEnd S:ℤ))
    · change some (d 205)=some ((5*scanEnvelope S:ℕ):ℤ)
      simp [d]
    · rfl
    · change some (((5*scanEnvelope S:ℕ):ℤ)+265)=some (heapEnd S:ℤ)
      simp [heapEnd,Nat.cast_add,add_comm]
    · simpa only [Int.natAbs_natCast] using full
    exact .empty _
  · simp [out,d,c,b]
  · simp [out,d,c]
  · simp [out]

private theorem calibration_one_bank (S i : ℕ) (m : Memory)
    (upper : i < 14) (width : m 203=(widthFor S:ℤ)) :
    ControlTrace (outerBound S) (calibrateBankWrites i) m
      (Function.update (Function.update m (220+i) (((64+i)*widthFor S:ℕ):ℤ))
        (220+i) (bank S i:ℤ)) := by
  let n := (64+i)*widthFor S
  let q := Function.update m (220+i) (n:ℤ)
  have room : bank S i ≤ outerBound S :=
    (by have s := bank_in_heap S i (by omega); omega : bank S i≤heapEnd S).trans
      (calibration_bound S)
  have num : n ≤ outerBound S := by
    change 259+n≤outerBound S at room
    omega
  apply ControlTrace.next (x:=(widthFor S:ℤ)) (y:=(64+i:ℕ)) (z:=(n:ℤ))
  · exact congrArg some width
  · rfl
  · change some ((widthFor S:ℤ)*((64+i:ℕ):ℤ))=some (n:ℤ)
    simp [n,Nat.cast_mul,mul_comm]
  · simpa only [Int.natAbs_natCast] using num
  apply ControlTrace.next (x:=(n:ℤ)) (y:=259) (z:=(bank S i:ℤ))
  · change some (q (220+i))=some (n:ℤ)
    simp [q]
  · rfl
  · change some ((n:ℤ)+259)=some (bank S i:ℤ)
    change some ((n:ℤ)+259)=some ((259+n:ℕ):ℤ)
    simp [Nat.cast_add,add_comm]
  · simpa only [Int.natAbs_natCast] using room
  exact .empty _

set_option maxHeartbeats 1800000 in
theorem calibration_banks_trace (S : ℕ) (is : List ℕ) (m : Memory)
    (upper : ∀ i∈is, i < 14) (width : m 203=(widthFor S:ℤ)) :
    ∃ out, ControlTrace (outerBound S) (is.flatMap calibrateBankWrites) m out ∧
      (∀ j∈is, out (220+j)=(bank S j:ℤ)) ∧
      (∀ r, (∀ j∈is, r≠220+j) → out r=m r) := by
  induction is generalizing m with
  | nil => exact ⟨m,.empty m,by simp,fun _ _ => rfl⟩
  | cons i is ih =>
    let a := Function.update m (220+i) (((64+i)*widthFor S:ℕ):ℤ)
    let b := Function.update a (220+i) (bank S i:ℤ)
    have step := calibration_one_bank S i m (upper i (by simp)) width
    have same : b 203=(widthFor S:ℤ) := by
      simp [a,b,Function.update_of_ne (by omega : 203≠220+i),width]
    obtain ⟨out,tr,banks,untouched⟩ := ih b (fun j hj => upper j (by simp [hj])) same
    refine ⟨out,calibration_append step tr,?_,?_⟩
    · intro j hj
      by_cases inTail : j∈is
      · exact banks j inTail
      · have eq : j=i := (List.mem_cons.mp hj).resolve_right inTail
        subst j
        rw [untouched _ (fun j h n => inTail (by rwa [show j=i by omega] at h))]
        simp [b]
    · intro r hr
      have each : ∀ j∈is, r≠220+j := fun j hj => hr j (by simp [hj])
      have nei : r≠220+i := hr i (by simp)
      rw [untouched r each]
      simp [a,b,Function.update_of_ne nei]

set_option maxHeartbeats 1200000 in
theorem calibration_alias_trace (S : ℕ) (m : Memory)
    (bm : m 222=(bank S 2:ℤ)) (br : m 223=(bank S 3:ℤ)) :
    ∃ out, ControlTrace (outerBound S) calibrateAliasWrites m out ∧
      out 210=(bank S 2:ℤ) ∧ out 211=(bank S 3:ℤ) ∧ out 240=0 ∧ out 241=1 ∧ out 242=260 := by
  let a := Function.update m 210 (bank S 2:ℤ)
  let b := Function.update a 211 (bank S 3:ℤ)
  let c := Function.update b 240 0
  let d := Function.update c 241 1
  let out := Function.update d 242 260
  have limit (i : ℕ) (h : i≤20) : bank S i≤outerBound S :=
    (by have h := bank_in_heap S i h; omega : bank S i≤heapEnd S).trans (calibration_bound S)
  have pos : 260≤outerBound S := by have h := inputs_in_bound S; omega
  have aRem : a 223=(bank S 3:ℤ) := by simp [a,br]
  refine ⟨out,?_,?_,?_,?_,?_,?_⟩
  · apply ControlTrace.next (x:=(bank S 2:ℤ)) (y:=0) (z:=(bank S 2:ℤ))
    · exact congrArg some bm
    · rfl
    · simp [ControlWrite.copy,arithmetic]
    · simpa only [Int.natAbs_natCast] using limit 2 (by decide)
    apply ControlTrace.next (x:=(bank S 3:ℤ)) (y:=0) (z:=(bank S 3:ℤ))
    · exact congrArg some aRem
    · rfl
    · simp [ControlWrite.copy,arithmetic]
    · simpa only [Int.natAbs_natCast] using limit 3 (by decide)
    apply ControlTrace.literal
    · simp
    apply ControlTrace.literal
    · simpa using (show 1≤outerBound S by omega)
    apply ControlTrace.literal
    · simpa using pos
    exact .empty _
  · simp [out,d,c,b,a]
  · simp [out,d,c,b]
  · simp [out,d,c]
  · simp [out,d]
  · simp [out]

end CRT.BitRAM
end

@[expose] public section
namespace CRT.BitRAM

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (deterministicCode)
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.TwoSquaresMachine.Assembly
open ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.InverseMachine (boundedPath_final registerWrite_path)
open CRT.BinaryMerge
open CRT.SerialIO

def seedProduct : Instruction :=
  .arithmetic .add (imm 1) (imm 0) (.indirect 220)

def calibrateBlock : Block :=
  seq (controlTape calibrateWrites) (op seedProduct)

theorem calibrateBlock_length : calibrateBlock.length=39 := rfl

structure Calibrated (xs : List ℤ) (m : Memory) : Prop where
  width : m 203=(widthFor (serialize xs).length:ℤ)
  workWidth : m 204=(scanEnvelope (serialize xs).length:ℤ)
  limit : m 205=(heapEnd (serialize xs).length:ℤ)
  size : m 209=((serialize xs).length:ℤ)
  banks : ∀ i, i < 14 → m (220+i)=(bank (serialize xs).length i:ℤ)
  modPtr : m 210=(bank (serialize xs).length 2:ℤ)
  resPtr : m 211=(bank (serialize xs).length 3:ℤ)
  const0 : m 240=0
  const1 : m 241=1
  const260 : m 242=260
  raw : ReadRemaining m (inputOffset (serialize xs).length+1) xs
  heap : BinaryHeap (heapEnd (serialize xs).length) m
  zeros : ∀ j, 259 ≤ j → j < bank (serialize xs).length 0 → m j=0
  prod : NaturalWord m (bank (serialize xs).length 0) (widthFor (serialize xs).length) 1
  residue : NaturalWord m (bank (serialize xs).length 1) (widthFor (serialize xs).length) 0
  scratch : NaturalWord m (bank (serialize xs).length 13) (widthFor (serialize xs).length) 0

theorem calibrateWrites_safe_index (j : ℕ)
    (mem : j∈calibrateWrites.map ControlWrite.dst) :
    (203 ≤ j ∧ j ≤ 205) ∨ (j=210 ∨ j=211) ∨
    (220 ≤ j ∧ j ≤ 233) ∨ (240≤j ∧ j≤242) := by
  simp only [calibrateWrites,List.map_append,List.mem_append] at mem
  rcases mem with (lo|banks)|hi
  · simp [calibrateWidthWrites] at lo
    omega
  · rw [List.mem_map] at banks
    obtain ⟨c,cs,eq⟩ := banks
    obtain ⟨i,hi,ci⟩ := List.mem_flatMap.mp cs
    have h : i < 14 := List.mem_range.mp hi
    simp [calibrateBankWrites] at ci
    rcases ci with eq'|eq' <;> subst c <;> simp [ControlWrite.dst] at eq <;> omega
  · simp [calibrateAliasWrites,ControlWrite.copy,ControlWrite.literal] at hi
    omega

set_option maxRecDepth 14000 in
set_option maxHeartbeats 2500000 in
theorem calibrate_run (P : Program) (entry : ℕ) (xs : List ℤ) (m : Memory)
    (loc : Occurs P entry calibrateBlock) (ready : InputReady xs m)
    (safe : StoreBound (outerBound (serialize xs).length) m) :
    ∃ out, BoundedPath P ⟨entry,m⟩ ⟨entry+39,out⟩ 39 (outerBound (serialize xs).length) ∧
      Calibrated xs out := by
  let S := (serialize xs).length
  let B := outerBound S
  let W := widthFor S
  let base := bank S 0
  have startLo : 259 ≤ base := (bank_guard S 0 (by decide)).1
  have H : base + W ≤ heapEnd S := bank_in_heap S 0 (by decide)
  have below : heapEnd S+4 ≤ inputOffset S := heap_before_raw S
  have cap : inputOffset S+S+260 ≤ B := inputs_in_bound S
  have slots : 0 < W := widthFor_pos S
  obtain ⟨u,widthTrace,u0,u1,u2⟩ := calibration_width_trace S m ready.size
  obtain ⟨v,bankTrace,maps,vKeep⟩ :=
    calibration_banks_trace S (List.range 14) u (fun i h => List.mem_range.mp h) u0
  have has2 : v 222=(bank S 2:ℤ) := maps 2 (by decide)
  have has3 : v 223=(bank S 3:ℤ) := maps 3 (by decide)
  obtain ⟨w,aliasTrace,mAlias,rAlias,zLit,oLit,sLit⟩ := calibration_alias_trace S v has2 has3
  have controls : ControlTrace B calibrateWrites m w :=
    calibration_append (calibration_append widthTrace bankTrace) aliasTrace
  have sites : Occurs P entry (controlTape calibrateWrites) ∧
      Occurs P (entry+38) (op seedProduct) := by
    apply ANT.Ch4.ExtendedEuclid.occurs_seq loc
    rfl
  have controlPath := controlTape_run P entry B calibrateWrites m w sites.1 controls safe
  have controlCount : calibrateWrites.length=38 := rfl
  rw [controlCount] at controlPath
  let out := Function.update w base 1
  have setOne : P.getD (entry+38) .halt=.arithmetic .add (imm 1) (imm 0) (.indirect 220) := by
    have h := sites.2 ⟨0,by decide⟩
    change P.getD (entry+38+0) .halt = _ at h
    exact h
  have aliasKeeps (j : ℕ)
      (ne0 : j≠210) (ne1 : j≠211) (ne2 : j≠240) (ne3 : j≠241) (ne4 : j≠242) : w j=v j := by
    exact aliasTrace.frame j (by simp [calibrateAliasWrites,ControlWrite.copy,ControlWrite.literal,ne0,ne1,ne2,ne3,ne4])
  have banksAll (i : ℕ) (hi : i < 14) : w (220+i)=(bank S i:ℤ) :=
    (aliasKeeps _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (maps i (List.mem_range.mpr hi))
  have seedRun : BoundedPath P ⟨entry+38,w⟩ ⟨entry+39,out⟩ 1 B := by
    apply registerWrite_path setOne (x:=1) (y:=0)
    · rfl
    · rfl
    · rfl
    · have stored : w 220=(base:ℤ) := banksAll 0 (by decide)
      rw [address,stored,if_pos (Int.natCast_nonneg _),Int.toNat_natCast]
    · exact boundedPath_final controlPath
    · rw [show Int.natAbs (1:ℤ)=1 by decide]
      omega
  have path : BoundedPath P ⟨entry,m⟩ ⟨entry+39,out⟩ 39 B :=
    boundedPath_trans controlPath seedRun
  have fullFrame (j : ℕ) (skip : j≠base) (off : j∉calibrateWrites.map ControlWrite.dst) :
      out j=m j := (Function.update_of_ne skip _ _).trans (controls.frame j off)
  have outside (j : ℕ) (hi : 259 ≤ j) : j∉calibrateWrites.map ControlWrite.dst := by
    intro mem
    have h := calibrateWrites_safe_index j mem
    omega
  have atOther (i : ℕ) (hi : i < 259) : out i=w i :=
    Function.update_of_ne (by omega) _ _
  have boundRegs (j : ℕ) (within : 203≤j ∧ j≤205) : w j=u j := by
    have vFrame := vKeep j (fun i _ => by omega)
    exact (aliasKeeps j (by omega) (by omega) (by omega) (by omega) (by omega)).trans vFrame
  have lowPure (j : ℕ) (hi : 259 ≤ j) (small : j < inputOffset S+2) (off : j≠base) : out j=0 :=
    (fullFrame j off (outside j hi)).trans (ready.zeroHeap j hi small)
  have one : out base=1 := by simp [out]
  have bankZero (i : ℕ) (aboveZero : 0 < i) (last : i < 14) (j : ℕ) (hj : j < W) :
      out (bank S i+j)=0 := by
    have lower := (bank_guard S i (by omega)).1
    have apart := banks_apart S 0 i aboveZero
    have inside := bank_in_heap S i (by omega)
    exact lowPure _ (by omega) (by omega) (by omega)
  have remaining := ready.remaining
  have keepOriginalControls (i : ℕ) (pick : i=sourceCursor ∨ i=sourceEnd ∨ i=sourceSize) :
      out i=m i := by
    have small : i < 259 := by rcases pick with rfl|rfl|rfl <;> decide
    have off : i ∉ calibrateWrites.map ControlWrite.dst := by
      rcases pick with rfl|rfl|rfl <;> decide
    exact fullFrame i (by omega) off
  have r0 : ReadRemaining out (inputOffset S+1) xs := by
    refine ⟨?_,?_,?_⟩
    · exact (keepOriginalControls _ (.inl rfl)).trans remaining.cursor
    · exact (keepOriginalControls _ (.inr (.inl rfl))).trans remaining.finish
    · intro i lo hi
      change out (inputOffset S+1+i) = _
      have hi' : inputOffset S+1+i ≠ base := by omega
      rw [fullFrame _ hi' (outside _ (by omega))]
      exact remaining.data i lo hi
  refine ⟨out,path,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,r0,?_,?_,?_,?_,?_⟩⟩
  · exact (atOther _ (by decide)).trans ((boundRegs _ (by decide)).trans u0)
  · exact (atOther _ (by decide)).trans ((boundRegs _ (by decide)).trans u1)
  · exact (atOther _ (by decide)).trans ((boundRegs _ (by decide)).trans u2)
  · exact (keepOriginalControls _ (.inr (.inr rfl))).trans ready.size
  · intro i hi
    exact (atOther _ (by omega)).trans (banksAll _ hi)
  · exact (atOther _ (by decide)).trans mAlias
  · exact (atOther _ (by decide)).trans rAlias
  · exact (atOther _ (by decide)).trans zLit
  · exact (atOther _ (by decide)).trans oLit
  · exact (atOther _ (by decide)).trans sLit
  · intro j low upper
    change j < heapEnd S at upper
    by_cases eq : j=base
    · rw [eq,one]
      omega
    · rw [lowPure j low (by omega) eq]
      omega
  · intro j low upper
    change j < base at upper
    exact lowPure j low (by omega) (by omega)
  · change NaturalWord out base W 1
    apply decoded_naturalWord (n:=1)
    · change 1≤W
      omega
    · intro j hj
      change j < 1 at hj
      have jz : j=0 := by omega
      subst j
      change out base=1
      exact one
    · intro j nz hj
      change 1≤j at nz
      change j < W at hj
      exact lowPure _ (by omega) (by omega) (by omega)
  · exact NaturalWord.zero (bankZero 1 (by decide) (by decide))
  · exact NaturalWord.zero (bankZero 13 (by decide) (by decide))

end CRT.BitRAM
end

@[expose] public section
namespace CRT.BitRAM

open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.TwoSquaresMachine.Assembly
open ANT.Ch4.TwoSquaresMachine.Timing
open CRT.BinaryMerge

def emptyAnswerWrites : List ControlWrite :=
  [ControlWrite.literal 0 1, ControlWrite.literal 1 0,
    ControlWrite.literal 2 1, ControlWrite.literal 3 0]

def emptyAnswerBlock : Block :=
  seq (controlTape emptyAnswerWrites) (op .halt)

theorem emptyAnswerBlock_length : emptyAnswerBlock.length=5 := rfl

/-- The zero-pair CRT input has the unique residue zero modulo one.
This branch writes its full canonical encoding and reaches halt. -/
theorem emptyAnswer_run (P : Program) (pc B : ℕ) (m : Memory)
    (occurs : Occurs P pc emptyAnswerBlock) (cap : 1≤B) (safe : StoreBound B m) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+4,out⟩ 4 B ∧
      P.getD (pc+4) .halt=.halt ∧ outputMatches out [0] := by
  let a := Function.update m 0 1
  let b := Function.update a 1 0
  let c := Function.update b 2 1
  let out := Function.update c 3 0
  have trace : ControlTrace B emptyAnswerWrites m out :=
    .literal (by exact cap) (.literal (by simp) (.literal (by exact cap) (.literal (by simp) (.empty out))))
  obtain ⟨writes,halt⟩ := ANT.Ch4.ExtendedEuclid.occurs_seq occurs rfl
  have found : P.getD (pc+4) .halt=.halt := halt ⟨0,by decide⟩
  refine ⟨out,controlTape_run P pc B emptyAnswerWrites m out writes trace safe,found,?_⟩
  intro j hi
  change j < 4 at hi
  interval_cases j <;> simp [out,c,b,a,serialize,serializeInteger,binaryDigits]

end CRT.BitRAM
end

@[expose] public section
namespace CRT.BitRAM

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (Instr deterministicCode)
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.TwoSquaresMachine.Assembly
open ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.InverseMachine (boundedPath_final)
open CRT.SerialIO

def serialBootBlock : Block :=
  ⟨28, fun e => (bootCode e).map Instr.deterministic⟩

def startupBlock : Block := seq serialBootBlock calibrateBlock

theorem startupBlock_length : startupBlock.length=67 := rfl

set_option maxHeartbeats 1300000 in
theorem startup_run (P : Program) (pc : ℕ) (xs : List ℤ)
    (loc : Occurs P pc startupBlock) (nonempty : xs≠[]) :
    ∃ out, BoundedPath P ⟨pc,inputMemory xs⟩ ⟨pc+67,out⟩
      (14*(serialize xs).length+56) (outerBound (serialize xs).length) ∧
      Calibrated xs out := by
  let S := (serialize xs).length
  have room := inputs_in_bound S
  obtain ⟨raw,config⟩ := ANT.Ch4.ExtendedEuclid.occurs_seq loc rfl
  have placed : BootLocated P pc := boot_located_of_fetch (by
    intro i hi
    have e := raw ⟨i,hi⟩
    simpa [serialBootBlock,deterministicCode,List.map_map,Function.comp_def] using e)
  have cap : serialOffset S+S+1≤outerBound S := by
    change inputOffset S+S+1≤outerBound S
    omega
  obtain ⟨s,start,h⟩ := input_boot_run P pc (outerBound S) xs placed nonempty cap
  obtain ⟨out,done,final⟩ := calibrate_run P (pc+28) xs s config h (boundedPath_final start)
  have endpoint : pc+28+39=pc+67 := by omega
  rw [endpoint] at done
  have small := bootTicks_linear xs
  exact ⟨out,boundedPath_mono (boundedPath_trans start done) (by omega),final⟩

def serialPairBlock (m r : ℕ) : Block :=
  ⟨23,fun e => (readPairCode e m r).map Instr.deterministic⟩

theorem pairLocated_of_occurs {P : Program} {pc m r : ℕ}
    (loc : Occurs P pc (serialPairBlock m r)) :
    PairLocated P pc m r := pair_located_of_fetch (by
  intro i hi
  have e := loc ⟨i,hi⟩
  simpa [serialPairBlock,deterministicCode,List.map_map,Function.comp_def] using e)

end CRT.BitRAM
end

@[expose] public section
namespace CRT.BitRAM

open ANTLocal.IntRAM ANT.Ch4.AdaptiveDivision.StoreSafety CRT.BinaryMerge

/-- Convert an actual, bounded run to the original source contract. The
extra charged step is exactly the final HALT in IntRAM's Executes. -/
theorem sourceEffective_of_bounded (P : Program) (K C d : ℕ) (capPositive : 0 < C)
    (exec : ∀ (k : ℕ) (moduli residues : Fin k → ℕ),
      (∀ i, 1 < moduli i ∧ residues i < moduli i) →
      Pairwise (fun i j => (moduli i).Coprime (moduli j)) →
      let n : ℕ := ∏ i,moduli i
      let input := rowsInput (inputRows moduli residues)
      ∃ pc out,
        BoundedPath P ⟨0,inputMemory input⟩ ⟨pc,out⟩ (K*bitLength n^2)
          (C*((serialize input).length+1)^d) ∧
        P.getD pc .halt=.halt ∧ outputMatches out [(CRT.sourceReconstruct moduli residues:ℤ)]) :
    ∃ program : Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧
      ∀ (k : ℕ) (moduli residues : Fin k → ℕ),
        (∀ i, 1 < moduli i ∧ residues i < moduli i) →
        Pairwise (fun i j ↦ Nat.Coprime (moduli i) (moduli j)) →
        let n : ℕ := ∏ i, moduli i
        let a := CRT.sourceReconstruct moduli residues
        a < n ∧ (∀ i, a ≡ residues i [MOD moduli i]) ∧
        (∀ w : ℕ, w < n → (∀ i, w ≡ residues i [MOD moduli i]) → w = a) ∧
        ComputesWithin program
          ((List.ofFn fun i ↦ [(moduli i : ℤ), (residues i : ℤ)]).flatten) [(a : ℤ)]
          (K * (bitLength n : ℝ) ^ 2) C d := by
  have positive : 0 < (((K+1:ℕ):ℝ)) := by positivity
  refine ⟨P,((K+1:ℕ):ℝ),positive,C,d,capPositive,?_⟩
  intro k moduli residues bounds pairwise
  obtain ⟨range,congruences,unique⟩ := CRT.sourceReconstruct_spec moduli residues bounds pairwise
  refine ⟨range,congruences,unique,?_⟩
  rw [←inputRows_input]
  let n : ℕ := ∏ i,moduli i
  let input := rowsInput (inputRows moduli residues)
  obtain ⟨pc,out,⟨fuel,clock,run,safe⟩,halt,result⟩ := exec k moduli residues bounds pairwise
  have l : 1 ≤ bitLength (n:ℤ) := Nat.le_max_left _ _
  have sq : 1 ≤ bitLength (n:ℤ)^2 := by
    rw [pow_two]
    simpa using Nat.mul_le_mul l l
  have total : fuel+1 ≤ (K+1)*bitLength (n:ℤ)^2 := by
    change fuel ≤ K*bitLength (n:ℤ)^2 at clock
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add clock sq
  refine ⟨fuel+1,by exact_mod_cast total,fuel,⟨pc,out⟩,rfl,run,halt,result,?_⟩
  intro elapsed e s reached j
  have smaller : (serialize input).length+1 ≤ (serialize input).length+elapsed+1 := by omega
  exact (safe _ e _ reached j).trans
    (Nat.mul_le_mul_left C (Nat.pow_le_pow_left smaller _))

end CRT.BitRAM
end

@[expose] public section
namespace CRT.BitRAM

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (deterministicCode Instr)
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.AdaptiveDivision hiding BoundedPath
open ANT.Ch4.AdaptiveDivision.StoreSafety
open CRT.BinaryMerge

private theorem textWidth (r : ℕ) :
    r.size ≤ (serializeInteger (r:ℤ)).length := by
  simp [serializeInteger,binaryDigits_width]
  omega

theorem modulusWidths_le_serialization (rows : List Row) :
    1+rowWidths rows ≤ (serialize (rowsInput rows)).length := by
  rw [serialize_rowsInput,List.length_cons]
  induction rows with
  | nil => decide
  | cons r rows ih =>
    have w := textWidth r.1
    simp only [rowWidths,rowsPayload,List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append] at *
    omega

theorem rowProduct_size_le_widths (rows : List Row) :
    (rowsProduct rows).size ≤ 1+rowWidths rows := by
  induction rows with
  | nil => decide
  | cons r rows ih =>
    rw [rowsProduct_cons]
    have h : (r.1*rowsProduct rows).size ≤ r.1.size+(rowsProduct rows).size := by
      apply Nat.size_le.mpr
      rw [pow_add]
      exact Nat.mul_lt_mul'' (Nat.lt_size_self _) (Nat.lt_size_self _)
    simp only [rowWidths,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem inputSize_le_serialization {k : ℕ} (m a : Fin k → ℕ) :
    (∏ i,m i).size ≤ (serialize (rowsInput (inputRows m a))).length := by
  rw [←inputRows_product m a]
  exact (rowProduct_size_le_widths _).trans (modulusWidths_le_serialization _)

def finishCRT : Block := seq (serializeResult 221 203) (op .halt)

def positiveCRT (body : Block) : Block :=
  seq startupBlock (seq (crtLoop body) finishCRT)

def crtTape (body : Block) : Program :=
  .branch .eq (reg 0) (imm 0) (1+(positiveCRT body).length) ::
    (deterministicCode ((positiveCRT body).emit 1) ++
      deterministicCode (emptyAnswerBlock.emit (1+(positiveCRT body).length)))

def SizedBlock (body : Block) : Prop :=
  ∀ pc, (deterministicCode (body.emit pc)).length=body.length

theorem seq_sized {a b : Block} (A : SizedBlock a) (B : SizedBlock b) :
    SizedBlock (seq a b) := by
  intro pc
  have x : (a.emit pc).length=a.length := by simpa [deterministicCode] using A pc
  have y : (b.emit (pc+a.length)).length=b.length := by
    simpa [deterministicCode] using B (pc+a.length)
  simp [seq,deterministicCode,x,y]

theorem crtLoop_sized {b : Block} (body : SizedBlock b) : SizedBlock (crtLoop b) := by
  intro pc
  have len : (b.emit (pc+1)).length = b.length := by
    simpa [deterministicCode] using body (pc+1)
  simp [crtLoop,loopUntil,deterministicCode,len]

theorem positiveCRT_sized {b : Block} (body : SizedBlock b) : SizedBlock (positiveCRT b) := by
  exact seq_sized (fun _ => rfl) (seq_sized (crtLoop_sized body) (fun _ => rfl))

private theorem placed_in_concat (before after : Program) (b : Block) (pc : ℕ)
    (beforeLen : before.length=pc)
    (length : (deterministicCode (b.emit pc)).length=b.length) :
    Occurs (before ++ (deterministicCode (b.emit pc) ++ after)) pc b := by
  intro i
  have low : before.length ≤ pc+i.val := by omega
  have up : i.val < (deterministicCode (b.emit pc)).length := by rw [length];exact i.isLt
  change (before ++ (deterministicCode (b.emit pc) ++ after)).getD (pc+i.val) .halt =
    (deterministicCode (b.emit pc)).getD i.val .halt
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right low,beforeLen,
    Nat.add_sub_cancel_left,List.getElem?_append_left up]

theorem crtTape_located {body : Block} (size : SizedBlock body) :
    Occurs (crtTape body) 1 (positiveCRT body) ∧
    Occurs (crtTape body) (1+(positiveCRT body).length) emptyAnswerBlock := by
  let entryCode : Program := [.branch .eq (reg 0) (imm 0) (1+(positiveCRT body).length)]
  let middle := deterministicCode ((positiveCRT body).emit 1)
  let tail := deterministicCode (emptyAnswerBlock.emit (1+(positiveCRT body).length))
  have middleLen : middle.length=(positiveCRT body).length := positiveCRT_sized size 1
  have length : (entryCode++middle).length=1+(positiveCRT body).length := by
    rw [List.length_append,middleLen]
    rfl
  have pos : Occurs (entryCode ++ (middle ++ tail)) 1 (positiveCRT body) :=
    placed_in_concat entryCode tail _ 1 rfl middleLen
  have empty : Occurs ((entryCode++middle) ++ (tail++[])) (1+(positiveCRT body).length) emptyAnswerBlock :=
    placed_in_concat (entryCode++middle) [] _ _ length rfl
  refine ⟨pos,?_⟩
  simpa only [crtTape,entryCode,middle,tail,List.append_nil,List.append_assoc,List.cons_append,List.nil_append] using empty

end CRT.BitRAM
end

@[expose] public section
namespace CRT.BitRAM

open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (deterministicCode)
open ANT.Ch4
open ANT.Ch4.TwoSquaresMachine.Assembly
open ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.AdaptiveDivision hiding BoundedPath
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (InverseWord boundedPath_final)
open CRT.BinaryMerge

theorem Calibrated.initialState {m : Memory} {rows : List Row}
    (initial : Calibrated (rowsInput rows) m) :
    LiveCRT (serialize (rowsInput rows)).length m (1,0) rows := by
  exact ⟨⟨initial.width,initial.workWidth,initial.limit,initial.size,initial.banks,
      initial.modPtr,initial.resPtr,initial.const0,initial.const1,initial.const260⟩,
    initial.heap,initial.zeros,initial.prod,initial.residue,initial.scratch,
    ⟨_,le_rfl,initial.raw⟩⟩

/-- The actual body must read one row, compute its CRT merge, and advance
only the input cursor while retaining the operating layout. -/
def CRTRoundCertificate (body : Block) (rate : ℕ) : Prop :=
  ∀ (P : Program) (pc S n : ℕ) (m : Memory) (s r : Row) (rows : List Row),
    Occurs P pc body → n.size ≤ S → LiveCRT S m s (r::rows) → StoreBound (outerBound S) m →
    s.2 < s.1 → ValidRow r → s.1.Coprime r.1 → s.1*r.1 ≤ n →
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+body.length,out⟩ (rate*widthFor S*r.1.size) (outerBound S) ∧
      LiveCRT S out (merge s r) rows

def crtPositiveClockConstant (rate : ℕ) : ℕ := 500+2*(2+24*rate)

private theorem driverPhase_le {S n rate : ℕ} (cap : widthFor S ≤ 24*n.size) (nPos : 0<n)
    (s r : Row) (valid : ValidRow r) :
    driverRoundCost (widthFor S) rate s r ≤ (2+24*rate)*n.size*r.1.size := by
  have h1 : 1 ≤ n.size := Nat.size_pos.mpr nPos
  have h2 : 1 ≤ r.1.size := Nat.size_pos.mpr valid.1.pos
  have up := Nat.mul_le_mul_right r.1.size (Nat.mul_le_mul_left rate cap)
  have low := Nat.mul_le_mul h1 h2
  have two : 2 ≤ 2*n.size*r.1.size := by
    have d := Nat.mul_le_mul_left 2 low
    simpa [Nat.mul_assoc] using d
  unfold driverRoundCost
  calc
    _ ≤ 2*n.size*r.1.size + rate*(24*n.size)*r.1.size := Nat.add_le_add two up
    _ = _ := by ring

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 16000 in
theorem positiveCRT_run (P : Program) (pc rate k : ℕ) (body : Block) (moduli residues : Fin k → ℕ)
    (loc : Occurs P pc (positiveCRT body)) (sized : SizedBlock body)
    (oneRound : CRTRoundCertificate body rate)
    (valid : ∀ i, 1 < moduli i ∧ residues i < moduli i)
    (cop : Pairwise (fun i j => (moduli i).Coprime (moduli j)))
    (active : rowsInput (inputRows moduli residues) ≠ []) :
    let n := ∏ i,moduli i
    let input := rowsInput (inputRows moduli residues)
    ∃ out, BoundedPath P ⟨pc,inputMemory input⟩ ⟨pc+94+body.length,out⟩
        (crtPositiveClockConstant rate*bitLength n^2) (outerBound (serialize input).length) ∧
      P.getD (pc+94+body.length) .halt=.halt ∧
      outputMatches out [(sourceReconstruct moduli residues:ℤ)] := by
  let n := ∏ i, moduli i
  let rows := inputRows moduli residues
  let input := rowsInput rows
  let S := (serialize input).length
  let W := widthFor S
  let B := outerBound S
  let phase := driverRoundCost W rate
  let K := 2+24*rate
  let finishPC := pc+67+body.length+2
  have nBound : n.size ≤ S := inputSize_le_serialization moduli residues
  have np : 0 < n := Finset.prod_pos (fun i _ => (valid i).1.pos)
  have rs := widthFor_linear moduli residues valid
  have sCapRaw := source_serialized_width moduli residues valid
  have sCap : S ≤ 1+8*n.size := by simpa [S,input,rows,n,inputRows_input] using sCapRaw
  have widthCap : W ≤ 24*n.size := rs
  obtain ⟨bootSite,tailSite⟩ := ExtendedEuclid.occurs_seq loc rfl
  obtain ⟨loopSite,finishSite⟩ := ExtendedEuclid.occurs_seq tailSite ((crtLoop_sized sized) (pc+67))
  have ioSite : Occurs P finishPC finishCRT := finishSite
  obtain ⟨writeSite,haltSite⟩ := ExtendedEuclid.occurs_seq ioSite rfl
  obtain ⟨start,boot,setup⟩ := startup_run P pc input bootSite active
  have started : LiveCRT S start (1,0) rows := setup.initialState
  have whole : (1,0).1*rowsProduct rows ≤ n := by simp [n,rows,inputRows_product]
  have bodySite := (ExtendedEuclid.occurs_loop loopSite (sized _)).2.1
  obtain ⟨last,main,live⟩ :=
    crtLoop_run P (pc+67) B W rate n body (LiveCRT S) loopSite (sized _) (fun _ _ _ => live_cursor)
      (fun m s r rs => oneRound P (pc+67+1) S n m s r rs bodySite nBound)
      start (1,0) rows started (boundedPath_final boot) (by decide)
      (inputRows_valid moduli residues valid) (inputRows_pairwise moduli residues cop) (by simp) whole
  let target := sourceReconstruct moduli residues
  have eq : rows.foldl merge (1,0)=(n,target) := inputRows_reconstruction moduli residues valid cop
  rw [eq] at live
  have valueWord : InverseWord last 221 (bank S 1) W (target:ℤ) :=
    ⟨live.controls.bankAddr 1 (by decide),live.value.binary,live.value.value⟩
  have upper : target.size+2 ≤ W := by
    have range := (sourceReconstruct_spec moduli residues valid cop).1
    have small := Nat.size_le_size range.le
    change target.size ≤ n.size at small
    change target.size+2 ≤ widthFor S
    unfold widthFor
    omega
  obtain ⟨out,serialized,result⟩ := serializeResult_run P finishPC 221 203 (bank S 1) W target B last
    writeSite (by decide) (by have h := (bank_guard S 1 (by decide)).1;omega)
    (fitBank (S:=S) (i:=1) (by decide) le_rfl) upper valueWord live.controls.width
    (boundedPath_final main)
  have extra : 14*S+56+(1+(16+11*W)) ≤ 500*n.size := by
    have one := Nat.size_pos.mpr np
    omega
  have clock := sourceFold_clock phase K 500 moduli residues valid cop
    (fun s r _ h _ _ => driverPhase_le widthCap np s r h)
  have time : 14*S+56+(1+foldClock phase (1,0) rows+(16+11*W)) ≤
      crtPositiveClockConstant rate*bitLength (n:ℤ)^2 := by
    have count : 500*n.size+foldClock phase (1,0) rows ≤
        (500+2*K)*bitLength (n:ℤ)^2 := clock
    change _ ≤ (500+2*K)*bitLength (n:ℤ)^2
    omega
  have ends : finishPC+25=pc+94+body.length := by dsimp [finishPC];omega
  have halted : P.getD (finishPC+25+0) .halt=.halt := haltSite ⟨0,by decide⟩
  rw [ends] at serialized
  have haltFinal : P.getD (pc+94+body.length) .halt=.halt := by
    simpa only [Nat.add_zero,ends] using halted
  exact ⟨out,boundedPath_mono (boundedPath_trans boot (boundedPath_trans main serialized)) time,haltFinal,result⟩

private theorem crtInputHeader (input : List ℤ) :
    inputMemory input 0=(input.length:ℤ) := rfl

private theorem path_initial_bound {P : Program} {s t : State} {ticks B : ℕ}
    (done : BoundedPath P s t ticks B) : StoreBound B s.memory := by
  obtain ⟨fuel,_,_,safe⟩ := done
  exact safe 0 (Nat.zero_le fuel) s rfl

def crtTapeClockConstant (rate : ℕ) : ℕ := crtPositiveClockConstant rate+1

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 12000 in
theorem crtTape_run (body : Block) (rate k : ℕ) (moduli residues : Fin k → ℕ)
    (sized : SizedBlock body) (oneRound : CRTRoundCertificate body rate)
    (valid : ∀ i, 1 < moduli i ∧ residues i < moduli i)
    (cop : Pairwise (fun i j => (moduli i).Coprime (moduli j))) :
    let n := ∏ i,moduli i
    let input := rowsInput (inputRows moduli residues)
    ∃ pc out, BoundedPath (crtTape body) ⟨0,inputMemory input⟩ ⟨pc,out⟩
        (crtTapeClockConstant rate*bitLength n^2) (outerBound (serialize input).length) ∧
      (crtTape body).getD pc .halt=.halt ∧
      outputMatches out [(sourceReconstruct moduli residues:ℤ)] := by
  let P := crtTape body
  let rows := inputRows moduli residues
  let input := rowsInput rows
  let n := ∏ i,moduli i
  let x := sourceReconstruct moduli residues
  let B := outerBound (serialize input).length
  let E := 1+(positiveCRT body).length
  have site := crtTape_located sized
  have fetch : P.getD 0 .halt=.branch .eq (reg 0) (imm 0) E := rfl
  have cell := crtInputHeader input
  have one : 1 ≤ bitLength (n:ℤ) := Nat.le_max_left _ _
  have sq : 1 ≤ bitLength (n:ℤ)^2 := by
    rw [pow_two]
    simpa using Nat.mul_le_mul one one
  by_cases zero : input=[]
  · have rowZero : rows=[] := by
      have len := rowsInput_length rows
      change input.length=2*rows.length at len
      rw [zero,List.length_nil] at len
      exact List.length_eq_zero_iff.mp (by omega)
    have resultZero : x=0 := by
      have endRows := inputRows_reconstruction moduli residues valid cop
      change rows.foldl merge (1,0)=(n,x) at endRows
      rw [rowZero,List.foldl_nil] at endRows
      exact (congrArg Prod.snd endRows).symm
    have zeroCell : inputMemory input 0=0 := by rw [cell,zero]; rfl
    have quick : step P ⟨0,inputMemory input⟩=some ⟨E,inputMemory input⟩ := by
      rw [step,fetch]
      simp [ANTLocal.IntRAM.read,comparison,zeroCell]
    have emptyBound : StoreBound B (inputMemory input) := by
      intro i
      rw [zero]
      cases i <;> simp [inputMemory,serialize]
    have cap : 1 ≤ B := Nat.succ_le_of_lt (show 0 < B by unfold B outerBound; positivity)
    obtain ⟨out,write,halt,result⟩ := emptyAnswer_run P E B (inputMemory input) site.2 cap emptyBound
    have clock : 1+4 ≤ crtTapeClockConstant rate*bitLength (n:ℤ)^2 := by
      have big : 1+4 ≤ crtTapeClockConstant rate := by unfold crtTapeClockConstant crtPositiveClockConstant;omega
      exact big.trans (Nat.le_mul_of_pos_right _ (by omega))
    refine ⟨E+4,out,boundedPath_mono (boundedPath_trans (unchangedStep quick emptyBound) write) clock,halt,?_⟩
    change outputMatches out [(x:ℤ)]
    simpa only [resultZero,Int.natCast_zero] using result
  · obtain ⟨out,write,halt,result⟩ := positiveCRT_run P 1 rate k body moduli residues site.1 sized
      oneRound valid cop zero
    have initial : StoreBound B (inputMemory input) := path_initial_bound write
    have branch : step P ⟨0,inputMemory input⟩=some ⟨1,inputMemory input⟩ := by
      rw [step,fetch]
      have nonempty : input.length≠0 := by simpa using zero
      simp [ANTLocal.IntRAM.read,comparison,cell,nonempty]
    have cost : 1+crtPositiveClockConstant rate*bitLength (n:ℤ)^2 ≤
        crtTapeClockConstant rate*bitLength (n:ℤ)^2 := by
      rw [crtTapeClockConstant,Nat.add_mul,Nat.one_mul]
      omega
    exact ⟨_,out,boundedPath_mono (boundedPath_trans (unchangedStep branch initial) write) cost,halt,result⟩

/-- The remaining premise consists only of the physical per-row merge. -/
theorem sourceEffective_of_round (body : Block) (rate : ℕ) (sized : SizedBlock body)
    (oneRound : CRTRoundCertificate body rate) :
    ∃ program : Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧
      ∀ (k : ℕ) (moduli residues : Fin k → ℕ),
        (∀ i, 1 < moduli i ∧ residues i < moduli i) →
        Pairwise (fun i j ↦ Nat.Coprime (moduli i) (moduli j)) →
        let n : ℕ := ∏ i, moduli i
        let a := sourceReconstruct moduli residues
        a < n ∧ (∀ i, a ≡ residues i [MOD moduli i]) ∧
        (∀ w : ℕ, w < n → (∀ i, w ≡ residues i [MOD moduli i]) → w = a) ∧
        ComputesWithin program
          ((List.ofFn fun i ↦ [(moduli i : ℤ), (residues i : ℤ)]).flatten) [(a : ℤ)]
          (K * (bitLength n : ℝ) ^ 2) C d := by
  exact sourceEffective_of_bounded (crtTape body) (crtTapeClockConstant rate) 1048576 2 (by decide)
    (fun k m a => crtTape_run body rate k m a sized oneRound)

end CRT.BitRAM
end

@[expose] public section
namespace CRT.BitRAM
open ANTLocal.IntRAM
open ANTLocal.RandomIntRAM (deterministicCode)
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final)
open ANT.Ch4.ExtendedEuclid (occurs_seq)
open CRT.BinaryMerge CRT.SerialIO

def crtMergeRound : Block :=
  seq readPhase (seq sizeConfig roundCore)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1800000 in
theorem crtMergeRound_length : crtMergeRound.length=901 := rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3700000 in
theorem crtMergeRound_sized : SizedBlock crtMergeRound := by
  apply seq_sized (fun _ => rfl)
  exact seq_sized (fun _ => rfl) (fun _ => rfl)

private theorem dimensionsKeepControls {m out : Memory} {S : ℕ} (cal : CalibratedControls m S)
    (frame : ∀ i, ¬SizeScratch i → out i=m i) :
    CalibratedControls out S := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (frame 203 (by unfold SizeScratch; omega)).trans cal.width
  · exact (frame 204 (by unfold SizeScratch; omega)).trans cal.scan
  · exact (frame 205 (by unfold SizeScratch; omega)).trans cal.limit
  · exact (frame 209 (by unfold SizeScratch; omega)).trans cal.sourceSize
  · intro i hi
    exact (frame (220+i) (by unfold SizeScratch; omega)).trans (cal.bankAddr i hi)
  · exact (frame 210 (by unfold SizeScratch; omega)).trans cal.modulusAlias
  · exact (frame 211 (by unfold SizeScratch; omega)).trans cal.residueAlias
  · exact (frame 240 (by unfold SizeScratch; omega)).trans cal.zero
  · exact (frame 241 (by unfold SizeScratch; omega)).trans cal.one
  · exact (frame 242 (by unfold SizeScratch; omega)).trans cal.seed

private theorem read_setup_clock (S h : ℕ) (pos : 0 < h) :
    25+18*widthFor S+12*h+(7+9000*widthFor S*h) ≤ 10000*widthFor S*h := by
  let W := widthFor S
  have posW : 0 < W := widthFor_pos S
  have first : W ≤ W*h := Nat.le_mul_of_pos_right _ pos
  have last : h ≤ W*h := Nat.le_mul_of_pos_left _ posW
  change 25+18*W+12*h+(7+9000*W*h) ≤ 10000*W*h
  rw [Nat.mul_assoc 9000 W h,Nat.mul_assoc 10000 W h]
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4200000 in
theorem crtMergeRound_checked : CRTRoundCertificate crtMergeRound 10000 := by
  intro P pc S N mem state row rows place global live safe range valid cop bound
  have modBound : row.1 ≤ N :=
    (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt range)).trans bound
  have enough : row.1.size ≤ S := (Nat.size_le_size modBound).trans global
  obtain ⟨atRead,afterRead⟩ := occurs_seq place rfl
  obtain ⟨atSetup,atCore⟩ := occurs_seq afterRead rfl
  obtain ⟨u,read,uData⟩ := readPhase_run P pc S state row rows mem atRead live valid enough safe
  obtain ⟨v,configured,dims,frame⟩ :=
    sizeConfig_run P (pc+50) S row.1.size u atSetup uData.live.controls uData.width enough (boundedPath_final read)
  have kept (i : ℕ) (hi : 259 ≤ i) : v i=u i := frame i (by unfold SizeScratch;omega)
  have bh : BinaryHeap (heapEnd S) v := by
    intro i lo hi
    rw [kept i lo]
    exact uData.live.heap i lo hi
  have ct := dimensionsKeepControls uData.live.controls frame
  have src : ∃ start, inputOffset S+1 ≤ start ∧ ReadRemaining v start (rowsInput rows) := by
    obtain ⟨start,base,encoded⟩ := uData.live.input
    refine ⟨start,base,ReadRemaining.underFrame encoded base ⟨?_,?_⟩ ?_⟩
    · exact frame 200 (by unfold SizeScratch;omega)
    · exact frame 201 (by unfold SizeScratch;omega)
    · intro i hi
      exact kept i (by unfold heapEnd at hi; omega)
  have alive := uData.live.keepShape ct bh (fun i hi _ => kept i hi) src
  have fetched (j : ℕ) {x : ℕ} (word : NaturalWord u (bank S j) (widthFor S) x):
      NaturalWord v (bank S j) (widthFor S) x :=
    word.transport (fun i _ => kept _ (by have := bank_lower S j;omega))
  obtain ⟨out,doMerge,next⟩ := roundCore_run P (pc+57) S N v state row rows atCore
    alive dims enough global valid range cop bound (fetched 2 uData.divisor)
    (fetched 3 uData.right) (fetched 6 uData.scratch) (boundedPath_final configured)
  have path := boundedPath_trans read (boundedPath_trans configured doMerge)
  refine ⟨out,?_,next⟩
  rw [crtMergeRound_length]
  apply boundedPath_mono path
  exact read_setup_clock S row.1.size (Nat.size_pos.mpr valid.1.pos)

end CRT.BitRAM
end

@[expose] public section
namespace CRT
open ANTLocal.IntRAM in
theorem source_effective_chinese_remainder :
    ∃ program : Program, ∃ K : ℝ, 0 < K ∧ ∃ C d : ℕ, 0 < C ∧
      ∀ (k : ℕ) (moduli residues : Fin k → ℕ),
        (∀ i, 1 < moduli i ∧ residues i < moduli i) →
        Pairwise (fun i j ↦ Nat.Coprime (moduli i) (moduli j)) →
        let n : ℕ := ∏ i, moduli i
        let a := sourceReconstruct moduli residues
        a < n ∧ (∀ i, a ≡ residues i [MOD moduli i]) ∧
        (∀ w : ℕ, w < n → (∀ i, w ≡ residues i [MOD moduli i]) → w = a) ∧
        ComputesWithin program
          ((List.ofFn fun i ↦ [(moduli i : ℤ), (residues i : ℤ)]).flatten) [(a : ℤ)]
          (K * (bitLength n : ℝ) ^ 2) C d :=
  CRT.BitRAM.sourceEffective_of_round CRT.BitRAM.crtMergeRound 10000 CRT.BitRAM.crtMergeRound_sized CRT.BitRAM.crtMergeRound_checked
end CRT
end
