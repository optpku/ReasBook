/-
Authors: Yankun Wang
-/

module
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Size
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch17.Theorem_17_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomFieldRAM
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.UniqueFactorization
@[expose] public section
open Polynomial ANTLocal.Computation
open scoped ENNReal

namespace ANTLocal.Ch20

private theorem ipt_irreducible_dvd_frobenius {F : Type*} [Field F] [Fintype F]
    {g : F[X]} (hg : Irreducible g) : g ∣ X ^ (Fintype.card F ^ g.natDegree) - X := by
  letI : Fact (Irreducible g) := ⟨hg⟩
  haveI : FiniteDimensional F (AdjoinRoot g) := (AdjoinRoot.powerBasis hg.ne_zero).finite
  haveI : Finite (AdjoinRoot g) := Module.finite_of_finite F
  letI := Fintype.ofFinite (AdjoinRoot g)
  have hc : Fintype.card (AdjoinRoot g) = Fintype.card F ^ g.natDegree := by
    rw [Module.card_eq_pow_finrank (K := F), (AdjoinRoot.powerBasis hg.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim]
  apply AdjoinRoot.mk_eq_zero.mp
  rw [← AdjoinRoot.aeval_eq]
  simp only [map_sub, map_pow, aeval_X, sub_eq_zero]
  rw [← hc]
  exact FiniteField.pow_card _

private theorem ipt_small_irreducible_divisor {F : Type*} [Field F] {f : F[X]}
    (hf : f.Monic) (hd : 0 < f.natDegree) (hi : ¬ Irreducible f) :
    ∃ g : F[X], Irreducible g ∧ g ∣ f ∧ 0 < g.natDegree ∧
      g.natDegree ≤ f.natDegree / 2 := by
  classical
  have hfnu : ¬ IsUnit f := not_isUnit_of_natDegree_pos f hd
  have hfail : ¬ (∀ a b : F[X], f = a * b → IsUnit a ∨ IsUnit b) :=
    fun h ↦ hi ⟨hfnu, h⟩
  push Not at hfail
  obtain ⟨a, b, he, ha, hb⟩ := hfail
  have hane : a ≠ 0 := by
    intro h
    exact hf.ne_zero (by simp [he, h])
  have hbne : b ≠ 0 := by
    intro h
    exact hf.ne_zero (by simp [he, h])
  have hdeg : f.natDegree = a.natDegree + b.natDegree := by
    rw [he, natDegree_mul hane hbne]
  by_cases hle : a.natDegree ≤ b.natDegree
  · obtain ⟨g, hg, hga⟩ := WfDvdMonoid.exists_irreducible_factor ha hane
    have hgaDeg := natDegree_le_of_dvd hga hane
    exact ⟨g, hg, hga.trans (he.symm ▸ dvd_mul_right _ _), hg.natDegree_pos, by omega⟩
  · obtain ⟨g, hg, hgb⟩ := WfDvdMonoid.exists_irreducible_factor hb hbne
    have hgbDeg := natDegree_le_of_dvd hgb hbne
    exact ⟨g, hg, hgb.trans (he.symm ▸ dvd_mul_left _ _), hg.natDegree_pos, by omega⟩

private theorem ipt_frobenius_coprime_criterion {F : Type*} [Field F] [Fintype F]
    {f : F[X]} (hf : f.Monic) (hd : 0 < f.natDegree) :
    (∀ k, 0 < k → k ≤ f.natDegree / 2 →
      IsCoprime (X ^ (Fintype.card F ^ k) - X) f) ↔ Irreducible f := by
  classical
  constructor
  · intro h
    by_contra hNot
    obtain ⟨g, hg, hgf, hpos, hle⟩ := ipt_small_irreducible_divisor hf hd hNot
    exact hg.not_isUnit ((h g.natDegree hpos hle).isUnit_of_dvd'
      (ipt_irreducible_dvd_frobenius hg) hgf)
  · intro hi k hk hle
    apply IsCoprime.symm
    apply hi.coprime_iff_not_dvd.mpr
    intro hdiv
    have hdvd := hi.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X
      (by simpa only [Nat.card_eq_fintype_card] using hdiv)
    have hdeg := Nat.le_of_dvd hk hdvd
    omega

/-- The polynomial reached after `k` reduced Frobenius updates in the source IPT loop. -/
noncomputable def iptFrobeniusResidue {F : Type*} [Field F] (q : ℕ) (f : F[X]) : ℕ → F[X]
  | 0 => X %ₘ f
  | k + 1 => (iptFrobeniusResidue q f k ^ q) %ₘ f

private theorem ipt_mk_reduce {F : Type*} [Field F] (p f : F[X]) :
    AdjoinRoot.mk f (p %ₘ f) = AdjoinRoot.mk f p :=
  AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub p f)

theorem iptFrobeniusResidue_correct {F : Type*} [Field F] (q : ℕ) (f : F[X]) (k : ℕ) :
    AdjoinRoot.mk f (iptFrobeniusResidue q f k) = AdjoinRoot.mk f (X ^ (q ^ k)) := by
  induction k with
  | zero => simp [iptFrobeniusResidue, ipt_mk_reduce]
  | succ k ih =>
    rw [iptFrobeniusResidue, ipt_mk_reduce, map_pow, ih, ← map_pow, ← pow_mul, pow_succ]

private theorem ipt_gcd_test_correct {F : Type*} [Field F] [DecidableEq F] (q : ℕ) {f : F[X]}
    (hf : f.Monic) (k : ℕ) :
    (EuclideanDomain.gcd (iptFrobeniusResidue q f k - X) f).natDegree = 0 ↔
      IsCoprime (X ^ (q ^ k) - X) f := by
  have hgcd : EuclideanDomain.gcd (iptFrobeniusResidue q f k - X) f ≠ 0 := by
    intro h
    have hdiv := EuclideanDomain.gcd_dvd_right (iptFrobeniusResidue q f k - X) f
    rw [h, zero_dvd_iff] at hdiv
    exact hf.ne_zero hdiv
  have hd : f ∣ iptFrobeniusResidue q f k - X ^ (q ^ k) :=
    AdjoinRoot.mk_eq_mk.mp (iptFrobeniusResidue_correct q f k)
  obtain ⟨d, h⟩ := hd
  have he : iptFrobeniusResidue q f k - X = (X ^ (q ^ k) - X) + f * d := by
    linear_combination h
  calc
    _ ↔ IsUnit (EuclideanDomain.gcd (iptFrobeniusResidue q f k - X) f) := by
      rw [Polynomial.isUnit_iff_degree_eq_zero, degree_eq_natDegree hgcd]
      simp
    _ ↔ IsCoprime (iptFrobeniusResidue q f k - X) f := EuclideanDomain.gcd_isUnit_iff
    _ ↔ IsCoprime (X ^ (q ^ k) - X) f := by
      rw [he, IsCoprime.add_mul_left_left_iff]

/-- Algebraic IPT verdict. The Boolean check compares natural degrees of the
computed gcds. The polynomial operations use mathlib's abstract polynomial representation. -/
noncomputable def iptAlgebraVerdict {F : Type*} [Field F] [Fintype F] [DecidableEq F] (f : F[X]) : Bool :=
  (List.range (f.natDegree / 2)).all fun k ↦
    decide ((EuclideanDomain.gcd (iptFrobeniusResidue (Fintype.card F) f (k + 1) - X) f).natDegree = 0)

theorem iptAlgebraVerdict_eq_true_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {f : F[X]} (hf : f.Monic) (hd : 0 < f.natDegree) :
    iptAlgebraVerdict f = true ↔ Irreducible f := by
  rw [← ipt_frobenius_coprime_criterion hf hd]
  simp only [iptAlgebraVerdict, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    ipt_gcd_test_correct _ hf]
  constructor
  · intro hc k hk hle
    have hnext : k - 1 + 1 = k := by omega
    simpa only [hnext] using hc (k - 1) (by omega)
  · intro hc k hk
    exact hc (k + 1) (by omega) (by omega)

private theorem ipt_coeff_polynomialOfList {F : Type*} [Field F] (xs : List F) (i : ℕ) :
    (polynomialOfList xs).coeff i = (xs[i]?).getD 0 := by
  unfold polynomialOfList
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  by_cases hi : i < xs.length
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne
      simp [hne]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr hi)).elim
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt hi)]
    simp only [Option.getD_none]
    apply Finset.sum_eq_zero
    intro j hj
    have hne : j ≠ i := by
      intro h
      subst j
      exact hi (Finset.mem_range.mp hj)
    simp [hne]

/-- A dense gcd is a unit when it has a nonzero constant coefficient and all
its positive-degree coefficients vanish. Trailing zero coefficients are allowed. -/
def iptGcdCoeffsAccept {F : Type*} [Zero F] [DecidableEq F] : List F → Bool
  | [] => false
  | a :: tail => decide (a ≠ 0) && tail.all (fun c ↦ decide (c = 0))

theorem iptGcdCoeffsAccept_eq_true_iff {F : Type*} [Field F] [DecidableEq F]
    (xs : List F) : iptGcdCoeffsAccept xs = true ↔ IsUnit (polynomialOfList xs) := by
  cases xs with
  | nil => simp [iptGcdCoeffsAccept, polynomialOfList]
  | cons a tail =>
    simp only [iptGcdCoeffsAccept, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    have hconst : (polynomialOfList (a :: tail)).coeff 0 = a := by
      rw [ipt_coeff_polynomialOfList]
      rfl
    constructor
    · rintro ⟨ha, hz⟩
      have hp : polynomialOfList (a :: tail) = C a := by
        ext i
        cases i with
        | zero => simpa only [coeff_C_zero] using hconst
        | succ i =>
          rw [ipt_coeff_polynomialOfList]
          simp only [List.getElem?_cons_succ, coeff_C_succ]
          by_cases hi : i < tail.length
          · rw [List.getElem?_eq_getElem hi, Option.getD_some]
            exact hz tail[i] (List.getElem_mem hi)
          · simp [List.getElem?_eq_none (Nat.le_of_not_gt hi)]
      rw [hp, isUnit_C]
      exact ha.isUnit
    · intro h
      have hp := eq_C_of_degree_eq_zero (degree_eq_zero_of_isUnit h)
      rw [hconst] at hp
      constructor
      · intro h0
        exact h.ne_zero (by rw [hp, h0, C_0])
      · intro x hx
        obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp hx
        have hm := congrArg (fun f : F[X] ↦ f.coeff (i + 1)) hp
        have hz : tail[i] = 0 := by
          simpa only [ipt_coeff_polynomialOfList, List.getElem?_cons_succ,
            List.getElem?_eq_getElem hi, Option.getD_some, coeff_C_succ] using hm
        exact hxi.symm.trans hz

section
open ANTLocal.Computation.FieldRAM

/-- Test a dense gcd coefficient table for being a unit. Natural cell 0 contains its
length, field cells `0..n-1` its coefficients. Natural cell 2 accumulates the verdict
while the loop scans from the highest coefficient down to the constant coefficient. -/
def iptGcdUnitProgram : Program :=
  [.natConst 1 1, .natConst 2 1, .branchNatLt 1 0 3 7,
   .natSub 0 0 1, .branchFieldZero 0 6 5, .natConst 2 0, .jump 2,
   .natConst 3 0, .branchNatEq 0 3 10 9, .branchFieldZero 3 10 11,
   .natConst 2 0, .natConst 0 1, .natConst 1 0, .halt]

private noncomputable abbrev scanSteps {F : Type*} [Ring F] (s : State F) (n : ℕ) :=
  (step iptGcdUnitProgram)^[n] s

private theorem scan_add {F : Type*} [Ring F] (s : State F) (m n : ℕ) :
    scanSteps s (m+n) = scanSteps (scanSteps s m) n := by
  rw [Nat.add_comm]
  exact Function.iterate_add_apply ..

private abbrev ScanPost {F : Type*} (s : State F) (b : Bool) (ops space : ℕ) : Prop :=
  s.status = .done ∧ readOutput s = ⟨[b.toNat], []⟩ ∧ s.fieldOps = ops ∧ s.fieldSpace = space

private theorem scan_finish {F : Type*} [Field F] (s : State F) (b : Bool)
    (hpc : s.pc = 11) (hs : s.status = .running) (hv : s.naturals 2 = b.toNat) :
    ScanPost (scanSteps s 3) b s.fieldOps s.fieldSpace := by
  classical
  simp [scanSteps, Function.iterate_succ_apply, step, iptGcdUnitProgram, hpc, hs, hv,
    nextNat, readOutput, List.ofFn_succ, ScanPost]

set_option maxHeartbeats 900000 in
private theorem scan_small {F : Type*} [Field F] [DecidableEq F] (s : State F) (xs : List F)
    (b : Bool) (hp : s.pc = 2) (hst : s.status = .running) (h0 : s.naturals 0 = xs.length)
    (h1 : s.naturals 1 = 1) (h2 : s.naturals 2 = b.toNat) (hn : xs.length ≤ 1)
    (hb : xs.length ≤ s.fieldSpace) (hc : ∀ i (hi : i < xs.length), s.fields i = xs[i]) :
    ∃ fuel ≤ 9, ScanPost (scanSteps s fuel) (b && iptGcdCoeffsAccept xs)
        (s.fieldOps + xs.length) s.fieldSpace := by
  classical
  cases xs with
  | nil =>
    refine ⟨7, by decide, ?_⟩
    have eq := scan_finish (scanSteps s 4) false
    rw [show (7:ℕ) = 4+3 by decide, scan_add]
    simpa [scanSteps, Function.iterate_succ_apply, iptGcdUnitProgram, step, nextNat, hp,
      hst, h0, h1, iptGcdCoeffsAccept] using eq (by simp [scanSteps, Function.iterate_succ_apply,
        step, iptGcdUnitProgram, nextNat,hp,hst,h0,h1]) (by simp [scanSteps,
        Function.iterate_succ_apply,step,iptGcdUnitProgram,nextNat,hp,hst,h0,h1])
        (by simp [scanSteps,Function.iterate_succ_apply,step,iptGcdUnitProgram,nextNat,hp,hst,h0,h1])
  | cons a tail =>
    have ht : tail = [] := List.length_eq_zero_iff.mp (by simpa using hn)
    subst tail
    have hz : s.fields 0 = a := hc 0 (by simp)
    have hbound : 1 ≤ s.fieldSpace := by simpa using hb
    let t := scanSteps s 3
    have ht : t.pc=9 ∧ t.status=.running ∧ t.naturals 3=0 ∧ t.naturals 2=b.toNat ∧
        t.fields=s.fields ∧ t.fieldOps=s.fieldOps ∧ t.fieldSpace=s.fieldSpace := by
      simp [t,scanSteps,Function.iterate_succ_apply,iptGcdUnitProgram,step,nextNat,hp,hst,h0,h2,h1]
    obtain ⟨tp,ts,t3,t2,tf,to',tw⟩ := ht
    by_cases ha : a = 0
    · let u := scanSteps t 2
      have hu : u.pc=11 ∧ u.status=.running ∧ u.naturals 2=0 ∧
          u.fieldOps=s.fieldOps+1 ∧ u.fieldSpace=s.fieldSpace := by
        simp [u,scanSteps,Function.iterate_succ_apply,iptGcdUnitProgram,step,nextNat,
          touch,tp,ts,t3,t2,tf,to',tw,hz,ha,max_eq_left hbound]
      obtain ⟨up,us,u2,uo,uw⟩ := hu
      have hfinal := scan_finish u false up us u2
      refine ⟨8,by decide,?_⟩
      rw [show (8:ℕ)= (3+2)+3 by decide,scan_add,scan_add]
      simpa only [iptGcdCoeffsAccept,ha,ne_eq,not_true_eq_false,decide_false,Bool.false_and,
        Bool.and_false,List.length_cons,List.length_nil,Nat.zero_add,uo,uw] using hfinal
    · let u := scanSteps t 1
      have hu : u.pc=11 ∧ u.status=.running ∧ u.naturals 2=b.toNat ∧
          u.fieldOps=s.fieldOps+1 ∧ u.fieldSpace=s.fieldSpace := by
        simp [u,scanSteps,Function.iterate_succ_apply,iptGcdUnitProgram,step,nextNat,
          touch,tp,ts,t3,t2,tf,to',tw,hz,ha,max_eq_left hbound]
      obtain ⟨up,us,u2,uo,uw⟩ := hu
      have hfinal := scan_finish u b up us u2
      refine ⟨7,by decide,?_⟩
      rw [show (7:ℕ)= (3+1)+3 by decide,scan_add,scan_add]
      simpa [iptGcdCoeffsAccept,ha,uo,uw] using hfinal


set_option maxHeartbeats 900000 in
private theorem scan_cycle {F : Type*} [Field F] [DecidableEq F] (s : State F) (b : Bool)
    (n : ℕ) (a : F) (hp : s.pc = 2) (hst : s.status = .running)
    (h0 : s.naturals 0 = n+1) (h1 : s.naturals 1 = 1) (h2 : s.naturals 2 = b.toNat)
    (hn : 0 < n) (hspace : n+1 ≤ s.fieldSpace) (ha : s.fields n = a) :
    ∃ k ≤ 5, let t := scanSteps s k
      t.pc = 2 ∧ t.status = .running ∧ t.naturals 0 = n ∧ t.naturals 1 = 1 ∧
      t.naturals 2 = (b && decide (a = 0)).toNat ∧ t.fields = s.fields ∧
      t.fieldOps = s.fieldOps + 1 ∧ t.fieldSpace = s.fieldSpace := by
  classical
  have hn' : 1 < n+1 := by omega
  by_cases hz : a = 0
  · refine ⟨4, by decide, ?_⟩
    simp [scanSteps, Function.iterate_succ_apply, iptGcdUnitProgram, step, nextNat, touch,
      hp, hst, h0, h1, h2, hn', ha, hz, max_eq_left hspace]
  · refine ⟨5, by decide, ?_⟩
    simp [scanSteps, Function.iterate_succ_apply, iptGcdUnitProgram, step, nextNat, touch,
      hp, hst, h0, h1, h2, hn', ha, hz, max_eq_left hspace]

set_option maxHeartbeats 900000 in
private theorem scan_loop {F : Type*} [Field F] [DecidableEq F] (xs : List F) (s : State F)
    (b : Bool) (hp : s.pc = 2) (hst : s.status = .running) (h0 : s.naturals 0 = xs.length)
    (h1 : s.naturals 1 = 1) (h2 : s.naturals 2 = b.toNat)
    (hb : xs.length ≤ s.fieldSpace) (hc : ∀ i (hi : i < xs.length), s.fields i = xs[i]) :
    ∃ fuel ≤ 5*xs.length+9, ScanPost (scanSteps s fuel) (b && iptGcdCoeffsAccept xs)
        (s.fieldOps + xs.length) s.fieldSpace := by
  classical
  induction xs using List.reverseRecOn generalizing s b with
  | nil =>
    simpa using scan_small s [] b hp hst h0 h1 h2 (by simp) hb hc
  | append_singleton xs a ih =>
    by_cases hn : xs = []
    · subst xs
      obtain ⟨k,hk,ht⟩ := scan_small s ([] ++ [a]) b hp hst h0 h1 h2 (by simp) hb hc
      exact ⟨k,by simpa using (show k ≤ 14 by omega),ht⟩
    have hx : 0 < xs.length := List.length_pos_iff.mpr hn
    have hlast : s.fields xs.length = a := by
      have hi : xs.length < (xs ++ [a]).length := by simp
      simpa [List.getElem_append_right le_rfl] using hc xs.length hi
    obtain ⟨k,hk,kpc,krun,k0,k1,k2,kf,ko,ks⟩ := scan_cycle s b xs.length a hp hst
      (by simpa using h0) h1 h2 hx (by simpa using hb) hlast
    obtain ⟨m,hm,hmout⟩ := ih (scanSteps s k) (b && decide (a = 0)) kpc krun k0 k1 k2
      (by rw [ks]; simpa using le_trans (show xs.length ≤ (xs++[a]).length by simp) hb)
      (fun i hi => by
        rw [kf]
        exact (hc i (by simp; omega)).trans (List.getElem_append_left hi))
    have hverdict : ((b && decide (a = 0)) && iptGcdCoeffsAccept xs) =
        (b && iptGcdCoeffsAccept (xs ++ [a])) := by
      cases xs with
      | nil => contradiction
      | cons v tail =>
        simp [iptGcdCoeffsAccept, Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]
    refine ⟨k+m, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]
      omega
    · rw [scan_add, ← hverdict]
      simpa [ko, ks, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hmout

/-- The instruction program tests every supplied coefficient exactly once (including
the empty input), takes at most `5n+11` instructions, and never extends the input field array. -/
theorem iptGcdUnitProgram_executes {F : Type*} [Field F] [DecidableEq F] (xs : List F) :
    ∃ fuel ≤ 5*xs.length+11,
      Executes iptGcdUnitProgram ⟨[xs.length], xs⟩
        ⟨[(iptGcdCoeffsAccept xs).toNat], []⟩ fuel xs.length xs.length := by
  classical
  let input : Input F := ⟨[xs.length], xs⟩
  let s := initial input
  let t := scanSteps s 2
  have init : t.pc = 2 ∧ t.status = .running ∧ t.naturals 0 = xs.length ∧
      t.naturals 1 = 1 ∧ t.naturals 2 = 1 ∧ t.fieldSpace = xs.length ∧ t.fieldOps = 0 ∧
      ∀ i (hi : i < xs.length), t.fields i = xs[i] := by
    simp [t,scanSteps,Function.iterate_succ_apply,step,iptGcdUnitProgram,nextNat,
      s,input,initial]
    intro i hi
    rw [List.getElem?_eq_getElem hi]
    rfl
  obtain ⟨a,b,c,d,e,f,g,h⟩ := init
  obtain ⟨k,hk,q⟩ := scan_loop xs t true a b c d e f.ge h
  have run_eq (j : ℕ) : run iptGcdUnitProgram input j = scanSteps s j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change _ = (step iptGcdUnitProgram)^[j+1] s
      rw [run,ih,Function.iterate_succ_apply']
  refine ⟨2+k,by omega,?_⟩
  change ScanPost (run iptGcdUnitProgram input (2+k)) (iptGcdCoeffsAccept xs) xs.length xs.length
  rw [run_eq,scan_add]
  simpa [g,f] using q

/-- Semantic interpretation of the program's output for the gcd unit test in IPT. -/
theorem iptGcdUnitProgram_correct {F : Type*} [Field F] [DecidableEq F] (xs : List F) :
    ∃ verdict : Bool, (verdict = true ↔ IsUnit (polynomialOfList xs)) ∧
      ComputesWithWorkspace iptGcdUnitProgram ⟨[xs.length],xs⟩ ⟨[verdict.toNat],[]⟩ xs.length 0 := by
  refine ⟨iptGcdCoeffsAccept xs,iptGcdCoeffsAccept_eq_true_iff xs,?_⟩
  obtain ⟨fuel,_,hex⟩ := iptGcdUnitProgram_executes xs
  exact ⟨fuel,xs.length,xs.length,hex,le_rfl,by simp⟩

end

end ANTLocal.Ch20

@[expose] public section
namespace ANTLocal.Ch20

open ANTLocal.Ch17.DenseBezout ANTLocal.Ch17.LongRemainder

/-- Once the reduced Frobenius coefficients have been supplied, the packed
Euclidean program computes the comparison gcd. Its actual field output feeds
the verified unit scan and implements the book's coprimality check. -/
theorem iptFrobeniusGcdKernels {F : Type*} [Field F]
    (q k : ℕ) (f : F[X]) (monic : f.Monic) (positive : 0 < f.natDegree) :
    let n := f.natDegree+1
    let a := iptFrobeniusResidue q f k - X
    let input : FieldRAM.Input F := ⟨[n,n],(List.ofFn fun i : Fin n ↦ a.coeff i)++
      List.ofFn (fun i : Fin n ↦ f.coeff i)⟩
    ∃ mid : FieldRAM.Output F, ∃ verdict : Bool,
      FieldRAM.ComputesWithin denseGcdProgram input mid ((2*n+4)*(2*n)+n+1) (2*n+2) ∧
      FieldRAM.ComputesWithWorkspace iptGcdUnitProgram ⟨[mid.fields.length],mid.fields⟩
        ⟨[verdict.toNat],[]⟩ mid.fields.length 0 ∧
      (verdict=true ↔ IsCoprime (X^(q^k)-X) f) := by
  classical
  let n := f.natDegree+1
  let a := iptFrobeniusResidue q f k - X
  have frob : (iptFrobeniusResidue q f k).natDegree ≤ f.natDegree := by
    cases k with
    | zero =>
      exact natDegree_le_natDegree (degree_modByMonic_lt (X : F[X]) monic).le
    | succ k =>
      exact natDegree_le_natDegree
        (degree_modByMonic_lt (iptFrobeniusResidue q f k ^ q) monic).le
  have adeg : a.natDegree ≤ f.natDegree :=
    (natDegree_sub_le _ _).trans (max_le frob (natDegree_X_le.trans positive))
  have ok : width a ≤ n := by
    unfold width
    split_ifs
    · simp
    · have := Nat.succ_le_succ adeg
      exact this
  have wf : width f=n := by simp [width,monic.ne_zero,n]
  obtain ⟨mid,_,decoded,computed⟩ :=
    denseGcdProgram_executes a f monic.ne_zero n ok wf.le
  obtain ⟨v,verdict,scanned⟩ := iptGcdUnitProgram_correct mid.fields
  refine ⟨mid,v,?_,scanned,?_⟩
  · simp only [wf] at computed
    exact computed
  · rw [verdict,decoded]
    have congruence : f ∣ iptFrobeniusResidue q f k - X^(q^k) :=
      AdjoinRoot.mk_eq_mk.mp (iptFrobeniusResidue_correct q f k)
    obtain ⟨d,h⟩ := congruence
    have expression : a = (X^(q^k)-X)+f*d := by
      dsimp [a]
      linear_combination h
    calc
      IsUnit (packedGcd a f) ↔ IsCoprime f a := by
        unfold packedGcd
        apply EuclideanDomain.gcd_isUnit_iff
      _ ↔ IsCoprime a f := isCoprime_comm
      _ ↔ IsCoprime (X^(q^k)-X) f := by rw [expression,IsCoprime.add_mul_left_left_iff]

end ANTLocal.Ch20
end

@[expose] public section
namespace ANTLocal.Ch20.FrobeniusMachine

open ANTLocal.Computation.FieldRAM

/--
A relocatable schoolbook row subroutine.

On entry, registers `0,...,5` contain `n,A,B,C,i,T`. Registers `6,7`
are scratch natural registers; field cell `T` is scratch space.
The subroutine returns, still running, at `entry + 11`.
-/
def schoolbookRowCode (entry : ℕ) : Program :=
  [.natAdd 1 1 4,
   .natAdd 3 3 4,
   .natConst 6 0,
   .natConst 7 1,
   .branchNatLt 6 0 (entry + 5) (entry + 11),
   .fieldMul 5 1 2,
   .fieldAdd 3 3 5,
   .natAdd 2 2 7,
   .natAdd 3 3 7,
   .natAdd 6 6 7,
   .jump (entry + 4)]

private def sbRegs (r : ℕ → ℕ) (n a b c i t j u : ℕ) : ℕ → ℕ :=
  fun k =>
    if k = 0 then n else
    if k = 1 then a else
    if k = 2 then b else
    if k = 3 then c else
    if k = 4 then i else
    if k = 5 then t else
    if k = 6 then j else
    if k = 7 then u else r k

section Registers

variable (r : ℕ → ℕ) (n a b c i t j u : ℕ)

@[simp] private theorem sbRegs_0 :
    sbRegs r n a b c i t j u 0 = n := rfl
@[simp] private theorem sbRegs_1 :
    sbRegs r n a b c i t j u 1 = a := rfl
@[simp] private theorem sbRegs_2 :
    sbRegs r n a b c i t j u 2 = b := rfl
@[simp] private theorem sbRegs_3 :
    sbRegs r n a b c i t j u 3 = c := rfl
@[simp] private theorem sbRegs_4 :
    sbRegs r n a b c i t j u 4 = i := rfl
@[simp] private theorem sbRegs_5 :
    sbRegs r n a b c i t j u 5 = t := rfl
@[simp] private theorem sbRegs_6 :
    sbRegs r n a b c i t j u 6 = j := rfl
@[simp] private theorem sbRegs_7 :
    sbRegs r n a b c i t j u 7 = u := rfl

@[simp] private theorem sbRegs_set1 (v : ℕ) :
    Function.update (sbRegs r n a b c i t j u) 1 v =
      sbRegs r n v b c i t j u := by
  funext k
  by_cases h : k = 1 <;> simp [Function.update, sbRegs, h]

@[simp] private theorem sbRegs_set2 (v : ℕ) :
    Function.update (sbRegs r n a b c i t j u) 2 v =
      sbRegs r n a v c i t j u := by
  funext k
  by_cases h : k = 2 <;> simp [Function.update, sbRegs, h]

@[simp] private theorem sbRegs_set3 (v : ℕ) :
    Function.update (sbRegs r n a b c i t j u) 3 v =
      sbRegs r n a b v i t j u := by
  funext k
  by_cases h : k = 3 <;> simp [Function.update, sbRegs, h]

@[simp] private theorem sbRegs_set6 (v : ℕ) :
    Function.update (sbRegs r n a b c i t j u) 6 v =
      sbRegs r n a b c i t v u := by
  funext k
  by_cases h : k = 6 <;> simp [Function.update, sbRegs, h]

@[simp] private theorem sbRegs_set7 (v : ℕ) :
    Function.update (sbRegs r n a b c i t j u) 7 v =
      sbRegs r n a b c i t j v := by
  funext k
  by_cases h : k = 7 <;> simp [Function.update, sbRegs, h]

end Registers

private theorem sbRegs_restore (r : ℕ → ℕ) :
    sbRegs r (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7) = r := by
  funext k
  unfold sbRegs
  split_ifs <;> simp_all

private def sbState {F : Type*} (r : ℕ → ℕ)
    (pc n a b c i t j u : ℕ) (f : ℕ → F) (ops high : ℕ) : State F where
  pc := pc
  naturals := sbRegs r n a b c i t j u
  fields := f
  status := .running
  fieldOps := ops
  fieldSpace := high

private theorem sbState_restore {F : Type*} (s : State F)
    (entry n a b c i t j u : ℕ)
    (hpc : s.pc = entry) (hstatus : s.status = .running)
    (hregs : sbRegs s.naturals n a b c i t j u = s.naturals) :
    sbState s.naturals entry n a b c i t j u
      s.fields s.fieldOps s.fieldSpace = s := by
  cases s
  simp_all [sbState]

private noncomputable def sbAdvance {F : Type*} [Ring F]
    (code : Program) : ℕ → State F → State F
  | 0, s => s
  | k + 1, s => sbAdvance code k (step code s)

private theorem sbAdvance_add {F : Type*} [Ring F]
    (code : Program) (u v : ℕ) (s : State F) :
    sbAdvance code (u + v) s =
      sbAdvance code v (sbAdvance code u s) := by
  induction u generalizing s with
  | zero => simp [sbAdvance]
  | succ u ih =>
      simpa only [Nat.succ_add, sbAdvance] using ih (step code s)

private theorem sbAdvance_run {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time k : ℕ) :
    sbAdvance code k (run code input time) = run code input (time + k) := by
  induction k generalizing time with
  | zero => rfl
  | succ k ih =>
      change sbAdvance code k (run code input (time + 1)) =
        run code input (time + (k + 1))
      simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        ih (time + 1)

private def sbOne {F : Type*} [Ring F]
    (f : ℕ → F) (a b c t : ℕ) : ℕ → F :=
  Function.update (Function.update f t (f a * f b))
    c (f c + f a * f b)

private def sbMem {F : Type*} [Ring F]
    (f : ℕ → F) (a b c t : ℕ) : ℕ → ℕ → F
  | 0 => f
  | k + 1 => sbMem (sbOne f a b c t) a (b + 1) (c + 1) t k

-- The six touches, in execution order: mul's destination and two operands,
-- followed by add's destination and two operands.
private def sbSpan (high a b c t : ℕ) : ℕ :=
  max (max (max (max (max (max high (t + 1)) (a + 1))
    (b + 1)) (c + 1)) (c + 1)) (t + 1)

private def sbSpace (high a b c t : ℕ) : ℕ → ℕ
  | 0 => high
  | k + 1 => sbSpace (sbSpan high a b c t) a (b + 1) (c + 1) t k

private theorem sbSpace_le (high a b c t n cap : ℕ)
    (hh : high ≤ cap) (ha : a+1 ≤ cap) (hb : b+n ≤ cap)
    (hc : c+n ≤ cap) (ht : t+1 ≤ cap) :
    sbSpace high a b c t n ≤ cap := by
  induction n generalizing high b c with
  | zero => exact hh
  | succ n ih =>
      rw [sbSpace]
      apply ih
      · simp only [sbSpan,max_le_iff]
        repeat constructor <;> omega
      · omega
      · omega

private theorem sbInitialize {F : Type*} [Ring F]
    (code : Program) (entry : ℕ) (r : ℕ → ℕ)
    (n A B C i t j u : ℕ) (f : ℕ → F) (ops high : ℕ)
    (hfetch : ∀ k, k < 11 →
      code[entry + k]? = (schoolbookRowCode entry)[k]?) :
    sbAdvance code 4
      (sbState r entry n A B C i t j u f ops high) =
    sbState r (entry + 4) n (A + i) B (C + i) i t 0 1 f ops high := by
  have h0 := hfetch 0 (by decide)
  have h1 := hfetch 1 (by decide)
  have h2 := hfetch 2 (by decide)
  have h3 := hfetch 3 (by decide)
  simp only [schoolbookRowCode, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Nat.add_zero] at h0 h1 h2 h3
  simp [sbAdvance, step, sbState, nextNat, h0, h1, h2, h3,
    Nat.add_assoc]

private theorem sbIteration {F : Type*} [Ring F]
    (code : Program) (entry : ℕ) (r : ℕ → ℕ)
    (n a b c i t j : ℕ) (f : ℕ → F) (ops high : ℕ)
    (hfetch : ∀ k, k < 11 →
      code[entry + k]? = (schoolbookRowCode entry)[k]?)
    (hlt : j < n) (hct : c ≠ t) :
    sbAdvance code 7
      (sbState r (entry + 4) n a b c i t j 1 f ops high) =
    sbState r (entry + 4) n a (b + 1) (c + 1) i t (j + 1) 1
      (sbOne f a b c t) (ops + 2) (sbSpan high a b c t) := by
  have h4 := hfetch 4 (by decide)
  have h5 := hfetch 5 (by decide)
  have h6 := hfetch 6 (by decide)
  have h7 := hfetch 7 (by decide)
  have h8 := hfetch 8 (by decide)
  have h9 := hfetch 9 (by decide)
  have h10 := hfetch 10 (by decide)
  simp only [schoolbookRowCode, List.getElem?_cons_zero,
    List.getElem?_cons_succ] at h4 h5 h6 h7 h8 h9 h10
  simp [sbAdvance, step, sbState, nextNat, nextField, touch,
    sbOne, sbSpan, h4, h5, h6, h7, h8, h9, h10, hlt, hct,
    Nat.add_assoc]

private theorem sbLoop {F : Type*} [Ring F]
    (code : Program) (entry : ℕ) (r : ℕ → ℕ)
    (a b c i t j : ℕ) (f : ℕ → F) (ops high : ℕ)
    (hfetch : ∀ k, k < 11 →
      code[entry + k]? = (schoolbookRowCode entry)[k]?)
    (n : ℕ) :
    (∀ k, k < n → c + k ≠ t) →
    sbAdvance code (7 * n + 1)
      (sbState r (entry + 4) (j + n) a b c i t j 1 f ops high) =
    sbState r (entry + 11) (j + n) a (b + n) (c + n) i t (j + n) 1
      (sbMem f a b c t n) (ops + 2 * n) (sbSpace high a b c t n) := by
  induction n generalizing j b c f ops high with
  | zero =>
      intro hc
      have h4 := hfetch 4 (by decide)
      simp only [schoolbookRowCode, List.getElem?_cons_zero,
        List.getElem?_cons_succ] at h4
      simp [sbAdvance, step, sbState, sbMem, sbSpace, h4]
  | succ n ih =>
      intro hc
      have hlt : j < j + (n + 1) := by omega
      have hc0 : c ≠ t := by simpa using hc 0 (by omega)
      have htail : ∀ k, k < n → (c + 1) + k ≠ t := by
        intro k hk
        simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          hc (k + 1) (by omega)
      rw [show 7 * (n + 1) + 1 = 7 + (7 * n + 1) by omega,
        sbAdvance_add]
      rw [sbIteration code entry r (j + (n + 1)) a b c i t j
        f ops high hfetch hlt hc0]
      simpa only [sbMem, sbSpace, Nat.mul_succ,
        Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        (ih (j := j + 1) (b := b + 1) (c := c + 1)
          (f := sbOne f a b c t) (ops := ops + 2)
          (high := sbSpan high a b c t) htail)

private theorem sbMem_spec {F : Type*} [Ring F]
    (f : ℕ → F) (a b c t : ℕ) (hat : a ≠ t) (n : ℕ) :
    (∀ k, k < n → b + k ≠ t) →
    (∀ k, k < n → c + k ≠ a) →
    (∀ j, j < n → ∀ k, k < n → c + j ≠ b + k) →
    (∀ k, k < n → c + k ≠ t) →
    (∀ k, k < n →
      sbMem f a b c t n (c + k) = f (c + k) + f a * f (b + k)) ∧
    (∀ x, x ≠ t → (∀ k, k < n → x ≠ c + k) →
      sbMem f a b c t n x = f x) := by
  induction n generalizing f b c with
  | zero =>
      intro hbt hca hcb hct
      constructor
      · intro k hk
        omega
      · intro x hxt hx
        rfl
  | succ n ih =>
      intro hbt hca hcb hct
      let g := sbOne f a b c t
      have hca0 : c ≠ a := by simpa using hca 0 (by omega)
      have hct0 : c ≠ t := by simpa using hct 0 (by omega)
      have hbc : ∀ k, k < n + 1 → b + k ≠ c := by
        intro k hk
        simpa using Ne.symm (hcb 0 (by omega) k hk)
      have ga : g a = f a := by
        simp [g, sbOne, hat, Ne.symm hca0]
      have gb : ∀ k, k < n + 1 → g (b + k) = f (b + k) := by
        intro k hk
        simp [g, sbOne, hbt k hk, hbc k hk]
      have gc : g c = f c + f a * f b := by
        simp [g, sbOne]
      have gother : ∀ x, x ≠ t → x ≠ c → g x = f x := by
        intro x hxt hxc
        simp [g, sbOne, hxt, hxc]
      have hbt' : ∀ k, k < n → (b + 1) + k ≠ t := by
        intro k hk
        simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          hbt (k + 1) (by omega)
      have hca' : ∀ k, k < n → (c + 1) + k ≠ a := by
        intro k hk
        simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          hca (k + 1) (by omega)
      have hcb' : ∀ j, j < n → ∀ k, k < n →
          (c + 1) + j ≠ (b + 1) + k := by
        intro j hj k hk
        simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          hcb (j + 1) (by omega) (k + 1) (by omega)
      have hct' : ∀ k, k < n → (c + 1) + k ≠ t := by
        intro k hk
        simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          hct (k + 1) (by omega)
      obtain ⟨hout, hframe⟩ :=
        ih (f := g) (b := b + 1) (c := c + 1) hbt' hca' hcb' hct'
      constructor
      · intro k hk
        cases k with
        | zero =>
            have hcaway : ∀ k, k < n → c ≠ (c + 1) + k := by
              intro k hk
              omega
            change sbMem g a (b + 1) (c + 1) t n c =
              f c + f a * f b
            rw [hframe c hct0 hcaway, gc]
        | succ k =>
            have hh := hout k (by omega)
            have hgC : g ((c + 1) + k) = f ((c + 1) + k) := by
              apply gother
              · exact hct' k (by omega)
              · omega
            have hgB : g ((b + 1) + k) = f ((b + 1) + k) := by
              simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
                gb (k + 1) (by omega)
            rw [hgC, ga, hgB] at hh
            simpa only [sbMem, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hh
      · intro x hxt hx
        have hxc : x ≠ c := by simpa using hx 0 (by omega)
        have hx' : ∀ k, k < n → x ≠ (c + 1) + k := by
          intro k hk
          simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
            hx (k + 1) (by omega)
        change sbMem g a (b + 1) (c + 1) t n x = f x
        rw [hframe x hxt hx', gother x hxt hxc]

/--
Actual execution of one schoolbook multiplication row, embedded at any entry
of any program satisfying the exact-fetch hypothesis.

The separation assumptions concern only cells used by this row. In particular,
the two input arrays need not be mutually disjoint. The output row and scratch
cell must not overwrite a required input cell.

The fuel is exactly `5 + 7*n`, the additional field-operation count is exactly
`2*n`, and the field-space bound includes every address accessed. Every field
cell outside the output row and `T` is framed.
-/
theorem schoolbookRow_correct {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time entry n A B C i T : ℕ)
    (s : State F)
    (hs : run code input time = s)
    (hfetch : ∀ k, k < 11 →
      code[entry + k]? = (schoolbookRowCode entry)[k]?)
    (hpc : s.pc = entry)
    (hstatus : s.status = .running)
    (hregisters :
      s.naturals 0 = n ∧ s.naturals 1 = A ∧ s.naturals 2 = B ∧
      s.naturals 3 = C ∧ s.naturals 4 = i ∧ s.naturals 5 = T)
    (hat : A + i ≠ T)
    (hbt : ∀ k, k < n → B + k ≠ T)
    (hca : ∀ k, k < n → C + i + k ≠ A + i)
    (hcb : ∀ j, j < n → ∀ k, k < n → C + i + j ≠ B + k)
    (hct : ∀ k, k < n → C + i + k ≠ T) :
    let z := run code input (time + (5 + 7 * n))
    z.pc = entry + 11 ∧
    z.status = .running ∧
    z.fieldOps = s.fieldOps + 2 * n ∧
    z.fieldSpace ≤ max s.fieldSpace
      (max (A + i + 1) (max (B + n) (max (C + i + n) (T + 1)))) ∧
    (∀ k, k < n →
      z.fields (C + i + k) =
        s.fields (C + i + k) + s.fields (A + i) * s.fields (B + k)) ∧
    (∀ x, x ≠ T → (∀ k, k < n → x ≠ C + i + k) →
      z.fields x = s.fields x) ∧
    z.naturals 1 = A + i ∧
    z.naturals 2 = B + n ∧
    z.naturals 3 = C + i + n ∧
    z.naturals 6 = n ∧
    z.naturals 7 = 1 ∧
    (∀ r, r ≠ 1 → r ≠ 2 → r ≠ 3 → r ≠ 6 → r ≠ 7 →
      z.naturals r = s.naturals r) := by
  rcases hregisters with ⟨hn, hA, hB, hC, hi, hT⟩
  have hrestore :
      sbRegs s.naturals n A B C i T (s.naturals 6) (s.naturals 7) =
        s.naturals := by
    simpa only [hn, hA, hB, hC, hi, hT] using sbRegs_restore s.naturals
  have hform :=
    sbState_restore s entry n A B C i T
      (s.naturals 6) (s.naturals 7) hpc hstatus hrestore
  let finish := sbState s.naturals (entry+11) n (A+i) (B+n) (C+i+n)
    i T n 1 (sbMem s.fields (A+i) B (C+i) T n)
      (s.fieldOps+2*n) (sbSpace s.fieldSpace (A+i) B (C+i) T n)
  have runTo : run code input (time+(5+7*n)) = finish := by
    calc
      _ = sbAdvance code (5+7*n) s := by rw [← sbAdvance_run,hs]
      _ = _ := by
        rw [show 5+7*n=4+(7*n+1) by omega,sbAdvance_add]
        have start := sbInitialize code entry s.naturals n A B C i T
          (s.naturals 6) (s.naturals 7) s.fields s.fieldOps s.fieldSpace hfetch
        rw [hform] at start
        rw [start]
        simpa only [Nat.zero_add] using
          sbLoop code entry s.naturals (A+i) B (C+i) i T 0
            s.fields s.fieldOps s.fieldSpace hfetch n hct
  have out := sbMem_spec s.fields (A+i) B (C+i) T hat n hbt hca hcb hct
  dsimp only
  rw [runTo]
  have space : finish.fieldSpace ≤ max s.fieldSpace
      (max (A+i+1) (max (B+n) (max (C+i+n) (T+1)))) := by
    apply sbSpace_le <;> simp
  refine ⟨rfl,rfl,rfl,space,out.1,out.2,?_,?_,?_,?_,?_,?_⟩
  all_goals first | (solve | simp [finish,sbState,sbRegs]) |
    (intro r h1 h2 h3 h6 h7; simp [finish,sbState,sbRegs,h1,h2,h3,h6,h7]; split_ifs <;> simp_all)

end ANTLocal.Ch20.FrobeniusMachine
end

@[expose] public section
namespace ANTLocal.Ch20.FrobeniusMachine

open ANTLocal.Computation.FieldRAM
open scoped BigOperators

/-- All rows of dense schoolbook multiplication. Registers 8 through 11 hold
the first width and the three bases. Register 4 starts at zero. -/
def schoolbookMulCode (entry : ℕ) : Program :=
  [.branchNatLt 4 8 (entry + 1) (entry + 18), .natConst 6 0,
   .natAdd 1 9 6, .natAdd 2 10 6, .natAdd 3 11 6] ++
    schoolbookRowCode (entry + 5) ++
    [.natAdd 4 4 7, .jump entry]

private def rowSum {F : Type*} [Ring F] (f : ℕ → F)
    (A B n rows k : ℕ) : F :=
  ∑ i ∈ Finset.range rows,
    if i ≤ k ∧ k - i < n then f (A+i) * f (B+(k-i)) else 0

private structure MulReady {F : Type*} [Ring F] (s : State F)
    (entry m n A B C T i : ℕ) : Prop where
  pc : s.pc = entry
  running : s.status = .running
  widthA : s.naturals 8 = m
  widthB : s.naturals 0 = n
  row : s.naturals 4 = i
  baseA : s.naturals 9 = A
  baseB : s.naturals 10 = B
  baseC : s.naturals 11 = C
  scratch : s.naturals 5 = T

private theorem outer_header {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time entry m n A B C T i : ℕ)
    (hfetch : ∀ k, k < 18 → code[entry + k]? = (schoolbookMulCode entry)[k]?)
    (h : MulReady (run code input time) entry m n A B C T i) (hi : i < m) :
    let s := run code input time
    let z := run code input (time + 5)
    z.pc = entry + 5 ∧ z.status = .running ∧ z.fields = s.fields ∧
    z.fieldOps = s.fieldOps ∧ z.fieldSpace = s.fieldSpace ∧
    z.naturals 0 = n ∧ z.naturals 1 = A ∧ z.naturals 2 = B ∧
    z.naturals 3 = C ∧ z.naturals 4 = i ∧ z.naturals 5 = T ∧
    z.naturals 8 = m ∧ z.naturals 9 = A ∧ z.naturals 10 = B ∧ z.naturals 11 = C := by
  rcases h with ⟨hp, hs, hm, hn, hir, ha, hb, hc, ht⟩
  have e0 := hfetch 0 (by decide)
  have e1 := hfetch 1 (by decide)
  have e2 := hfetch 2 (by decide)
  have e3 := hfetch 3 (by decide)
  have e4 := hfetch 4 (by decide)
  simp only [schoolbookMulCode, List.cons_append, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Nat.add_zero] at e0 e1 e2 e3 e4
  simp only [show time+5 = (((((time+1)+1)+1)+1)+1) by omega, run]
  simp [step,nextNat,e0,e1,e2,e3,e4,hp,hs,hm,hn,hir,ha,hb,hc,ht,hi,
    Nat.add_assoc]

private theorem outer_next {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time entry m n A B C T i : ℕ)
    (hfetch : ∀ k, k < 18 → code[entry + k]? = (schoolbookMulCode entry)[k]?)
    (h : MulReady (run code input time) (entry+16) m n A B C T i)
    (inc : (run code input time).naturals 7 = 1) :
    let s := run code input time
    let z := run code input (time + 2)
    MulReady z entry m n A B C T (i+1) ∧ z.fields = s.fields ∧
      z.fieldOps = s.fieldOps ∧ z.fieldSpace = s.fieldSpace := by
  rcases h with ⟨hp, hs, hm, hn, hir, ha, hb, hc, ht⟩
  have e16 : code[entry+16]? = some (.natAdd 4 4 7) := by
    rw [hfetch 16 (by decide)]
    rfl
  have e17 : code[entry+17]? = some (.jump entry) := by
    rw [hfetch 17 (by decide)]
    rfl
  simp only [show time+2 = (time+1)+1 by omega, run]
  simp only [step,hs,ne_eq,not_true_eq_false,if_false,hp,e16,nextNat,hir,inc,
    Nat.add_assoc,show 16+1=17 by decide,e17]
  simp [step,hs,e17,hp] <;> (constructor <;> simp [hm,hn,ha,hb,hc,ht])

private theorem outer_exit {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time entry m n A B C T : ℕ)
    (hfetch : ∀ k, k < 18 → code[entry + k]? = (schoolbookMulCode entry)[k]?)
    (h : MulReady (run code input time) entry m n A B C T m) :
    let s := run code input time
    let z := run code input (time + 1)
    z.pc = entry + 18 ∧ z.status = .running ∧ z.fields = s.fields ∧
      z.fieldOps = s.fieldOps ∧ z.fieldSpace = s.fieldSpace ∧
      z.naturals = s.naturals := by
  rcases h with ⟨hp, hs, hm, hn, hir, ha, hb, hc, ht⟩
  have e0 : code[entry]? = some (.branchNatLt 4 8 (entry + 1) (entry + 18)) := by
    simpa [schoolbookMulCode] using hfetch 0 (by decide)
  simp only [run]
  simp [step,e0,hp,hs,hm,hir]

private theorem outer_cycle {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time entry m n A B C T i : ℕ)
    (hfetch : ∀ k, k < 18 → code[entry + k]? = (schoolbookMulCode entry)[k]?)
    (h : MulReady (run code input time) entry m n A B C T i)
    (hi : i < m) (ha : A+m ≤ C) (hb : B+n ≤ C) (ht : C+m+n ≤ T) :
    let s := run code input time
    let z := run code input (time+(12+7*n))
    MulReady z entry m n A B C T (i+1) ∧
      z.fieldOps = s.fieldOps + 2*n ∧
      z.fieldSpace ≤ max s.fieldSpace (T+1) ∧
      (∀ k < n, z.fields (C+i+k) =
        s.fields (C+i+k) + s.fields (A+i) * s.fields (B+k)) ∧
      (∀ x, x ≠ T → (∀ k < n, x ≠ C+i+k) → z.fields x = s.fields x) := by
  let t := time+5
  let s := run code input t
  have hrowFetch (k : ℕ) (hk : k < 11) :
      code[(entry+5)+k]? = (schoolbookRowCode (entry+5))[k]? := by
    rw [Nat.add_assoc,hfetch (5+k) (by omega)]
    unfold schoolbookMulCode
    simp only [List.cons_append, show 5+k = Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ k)))) by omega,
      List.getElem?_cons_succ]
    apply List.getElem?_append_left
    simpa [schoolbookRowCode] using hk
  obtain ⟨p,st,ff,op,sp,h0,h1,h2,h3,h4,h5,h8,h9,h10,h11⟩ :=
    outer_header code input time entry m n A B C T i hfetch h hi
  have rowExec := schoolbookRow_correct code input t (entry+5) n A B C i T s
    rfl hrowFetch p st ⟨h0,h1,h2,h3,h4,h5⟩
    (by omega) (fun j hj => by omega) (fun j hj => by omega)
    (fun j hj k hk => by omega) (fun j hj => by omega)
  let u := t+(5+7*n)
  obtain ⟨rp,rs,ro,rsp,cells,frame,_,_,_,_,r7,regs⟩ := rowExec
  have rReady : MulReady (run code input u) (entry+16) m n A B C T i := by
    refine ⟨rp,rs,?_,?_,?_,?_,?_,?_,?_⟩
    · exact (regs 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h8
    · exact (regs 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0
    · exact (regs 4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h4
    · exact (regs 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h9
    · exact (regs 10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h10
    · exact (regs 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h11
    · exact (regs 5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h5
  obtain ⟨ready,zf,zo,zsp⟩ := outer_next code input u entry m n A B C T i hfetch rReady r7
  change (run code input t).fields = _ at ff
  change (run code input t).fieldOps = _ at op
  change (run code input t).fieldSpace = _ at sp
  have et : time+(12+7*n) = u+2 := by dsimp [u,t]; omega
  simp only [et,zf,zo,zsp]
  refine ⟨ready,ro.trans (by simp [s,op]),?_,?_,?_⟩
  · exact rsp.trans (by simp [s, sp, max_le_iff]; omega)
  · intro k hk
    simpa only [s,ff] using cells k hk
  · intro x hx hne
    simpa only [s,ff] using frame x hx hne

private structure MulInvariant {F : Type*} [Ring F] (initial s : State F)
    (entry m n A B C T i : ℕ) : Prop where
  ready : MulReady s entry m n A B C T i
  charge : s.fieldOps = initial.fieldOps + 2*n*i
  space : s.fieldSpace ≤ max initial.fieldSpace (T+1)
  frame : ∀ x, x ≠ T → (x < C ∨ C+m+n ≤ x) → s.fields x = initial.fields x
  output : ∀ k < m+n,
    s.fields (C+k) = initial.fields (C+k) + rowSum initial.fields A B n i k

private theorem outer_loop {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time entry m n A B C T : ℕ)
    (hfetch : ∀ k, k < 18 → code[entry + k]? = (schoolbookMulCode entry)[k]?)
    (h : MulReady (run code input time) entry m n A B C T 0)
    (ha : A+m ≤ C) (hb : B+n ≤ C) (ht : C+m+n ≤ T)
    (i : ℕ) (hi : i ≤ m) :
    MulInvariant (run code input time) (run code input (time+i*(12+7*n)))
      entry m n A B C T i := by
  induction i with
  | zero =>
      simp only [Nat.zero_mul,Nat.add_zero]
      exact ⟨h,by simp,le_max_left _ _,fun _ _ _ => rfl,fun _ _ => by simp [rowSum]⟩
  | succ i ih =>
      let t := time+i*(12+7*n)
      let x := run code input time
      have r := ih (by omega)
      obtain ⟨zy, zo, zs, hit, miss⟩ :=
        outer_cycle code input t entry m n A B C T i hfetch r.ready (by omega) ha hb ht
      have eq : time+(i+1)*(12+7*n) = t+(12+7*n) := by
        simp [t,Nat.add_mul,Nat.add_assoc]
      rw [eq]
      refine ⟨zy,?_,?_,?_,?_⟩
      · rw [zo,r.charge]
        simp [Nat.mul_add,Nat.add_assoc]
      · exact zs.trans (max_le r.space (le_max_right _ _))
      · intro a at_ aside
        exact (miss a at_ (fun k hk => by omega)).trans (r.frame a at_ aside)
      · intro k hk
        have kT : C+k ≠ T := by omega
        have aF : (run code input t).fields (A+i) = x.fields (A+i) :=
          r.frame _ (by omega) (Or.inl (by omega))
        unfold rowSum
        rw [Finset.sum_range_succ]
        by_cases yes : i ≤ k ∧ k-i < n
        · have bij : C+i+(k-i) = C+k := by omega
          have bF : (run code input t).fields (B+(k-i)) = x.fields (B+(k-i)) :=
            r.frame _ (by omega) (Or.inl (by omega))
          have sumK := r.output k hk
          have stepK := hit (k-i) yes.2
          rw [bij,aF,bF,sumK] at stepK
          rw [stepK,if_pos yes,add_assoc]
          rfl
        · rw [miss _ kT (fun j hj => by intro eq; apply yes; omega),if_neg yes,add_zero]
          exact r.output k hk

/-- A relocatable dense multiplication on two finite coefficient arrays. Each
output coefficient accumulates the complete convolution and the charge is
exactly two field operations per pair of input coefficients. -/
theorem schoolbookMul_correct {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time entry m n A B C T : ℕ)
    (hfetch : ∀ k, k < 18 → code[entry + k]? = (schoolbookMulCode entry)[k]?)
    (hpc : (run code input time).pc = entry)
    (hrun : (run code input time).status = .running)
    (hm : (run code input time).naturals 8 = m)
    (hn : (run code input time).naturals 0 = n)
    (hi : (run code input time).naturals 4 = 0)
    (hA : (run code input time).naturals 9 = A)
    (hB : (run code input time).naturals 10 = B)
    (hC : (run code input time).naturals 11 = C)
    (hT : (run code input time).naturals 5 = T)
    (ha : A+m ≤ C) (hb : B+n ≤ C) (ht : C+m+n ≤ T) :
    let s := run code input time
    let z := run code input (time+m*(12+7*n)+1)
    z.pc = entry+18 ∧ z.status = .running ∧
      z.fieldOps = s.fieldOps+2*n*m ∧ z.fieldSpace ≤ max s.fieldSpace (T+1) ∧
      (∀ x, x ≠ T → (x < C ∨ C+m+n ≤ x) → z.fields x = s.fields x) ∧
      (∀ k < m+n, z.fields (C+k) = s.fields (C+k) +
        ∑ i ∈ Finset.range m,
          if i ≤ k ∧ k-i < n then s.fields (A+i)*s.fields (B+(k-i)) else 0) ∧
      (z.naturals 8 = m ∧ z.naturals 0 = n ∧ z.naturals 4 = m ∧
        z.naturals 9 = A ∧ z.naturals 10 = B ∧ z.naturals 11 = C ∧ z.naturals 5 = T) := by
  have r := outer_loop code input time entry m n A B C T hfetch
    ⟨hpc,hrun,hm,hn,hi,hA,hB,hC,hT⟩ ha hb ht m le_rfl
  obtain ⟨pc,st,ff,op,sp,reg⟩ :=
    outer_exit code input (time+m*(12+7*n)) entry m n A B C T hfetch r.ready
  refine ⟨pc,st,op.trans r.charge,sp ▸ r.space,?_,?_,?_⟩
  · intro x hx hI
    rw [ff]
    exact r.frame x hx hI
  · intro k hk
    rw [ff]
    exact r.output k hk
  · rw [reg]
    exact ⟨r.ready.widthA,r.ready.widthB,r.ready.row,
      r.ready.baseA,r.ready.baseB,r.ready.baseC,r.ready.scratch⟩

open Polynomial

private theorem coeff_mul_ranges {F : Type*} [Ring F]
    (a b : F[X]) (m n k : ℕ) (ma : a.natDegree < m) (nb : b.natDegree < n) :
    (a*b).coeff k = ∑ i ∈ Finset.range m,
      if i ≤ k ∧ k-i < n then a.coeff i * b.coeff (k-i) else 0 := by
  classical
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Finset.sum_filter]
  symm
  apply Finset.sum_subset
  · intro i hi
    have := (Finset.mem_filter.mp hi).2.1
    exact Finset.mem_range.mpr (by omega)
  · intro i hi not_in
    have hiK := Finset.mem_range.mp hi
    by_cases im : i < m
    · have ni : n ≤ k-i := by
        by_contra! h
        exact not_in (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr im,by omega,h⟩)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : b.natDegree < k-i),mul_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < i),zero_mul]

/-- If the two input ranges have standard zero-padded polynomial coefficients
and the result range starts at zero, the full multiplication computes the
coefficients of the product in one actual execution. -/
theorem schoolbookMul_polynomial_correct {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time entry m n A B C T : ℕ) (a b : F[X])
    (hfetch : ∀ k, k < 18 → code[entry + k]? = (schoolbookMulCode entry)[k]?)
    (initialPC : (run code input time).pc = entry)
    (hstatus : (run code input time).status = .running)
    (hm : (run code input time).naturals 8 = m)
    (hn : (run code input time).naturals 0 = n)
    (hi : (run code input time).naturals 4 = 0)
    (hA : (run code input time).naturals 9 = A)
    (hB : (run code input time).naturals 10 = B)
    (hC : (run code input time).naturals 11 = C)
    (hT : (run code input time).naturals 5 = T)
    (ha : A+m ≤ C) (hb : B+n ≤ C) (ht : C+m+n ≤ T)
    (wa : a.natDegree < m) (wb : b.natDegree < n)
    (ac : ∀ k < m, (run code input time).fields (A+k) = a.coeff k)
    (bc : ∀ k < n, (run code input time).fields (B+k) = b.coeff k)
    (zc : ∀ k < m+n, (run code input time).fields (C+k) = 0) :
    let s := run code input time
    let z := run code input (time+m*(12+7*n)+1)
    z.pc = entry+18 ∧ z.status = .running ∧
    z.fieldOps = s.fieldOps+2*n*m ∧ z.fieldSpace ≤ max s.fieldSpace (T+1) ∧
    (∀ x, x ≠ T → (x < C ∨ C+m+n ≤ x) → z.fields x = s.fields x) ∧
    ∀ k < m+n, z.fields (C+k) = (a*b).coeff k := by
  have ⟨p,s,ops,space,frame,out,_⟩ := schoolbookMul_correct code input time entry m n A B C T
    hfetch initialPC hstatus hm hn hi hA hB hC hT ha hb ht
  refine ⟨p,s,ops,space,frame,?_⟩
  intro k hk
  rw [out _ hk,zc _ hk,zero_add,coeff_mul_ranges a b m n k wa wb]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases ok : j ≤ k ∧ k-j < n
  · rw [if_pos ok,if_pos ok,ac _ (Finset.mem_range.mp hj),bc _ ok.2]
  · rw [if_neg ok,if_neg ok]

end ANTLocal.Ch20.FrobeniusMachine
end

@[expose] public section
namespace ANTLocal.Ch20.FrobeniusMachine

open ANTLocal.Computation.FieldRAM Polynomial

/-- Reduce one dense coefficient range in place against a disjoint monic
modulus. Registers 8, 9, 10 and 11 carry the modulus degree, modulus base,
remainder base and remainder width. Registers 5 and 12 hold scratch addresses. -/
def monicReductionCode (entry : ℕ) : Program :=
  [.natConst 7 1, .natConst 6 0, .natSub 4 11 8,
   .branchNatEq 4 6 (entry+20) (entry+4),
   .natSub 4 4 7, .natAdd 1 4 8, .natAdd 1 1 10, .fieldMove 5 1,
   .fieldConst 1 0, .natAdd 2 4 10, .natAdd 3 9 6, .natConst 0 0,
   .branchNatLt 0 8 (entry+13) (entry+19), .fieldMul 12 5 3, .fieldSub 2 2 12,
   .natAdd 2 2 7, .natAdd 3 3 7, .natAdd 0 0 7, .jump (entry+12), .jump (entry+3)]

private structure ReduceRegisters {F : Type*} (s : State F) (d B U w T S : ℕ) : Prop where
  d : s.naturals 8 = d
  B : s.naturals 9 = B
  U : s.naturals 10 = U
  w : s.naturals 11 = w
  T : s.naturals 5 = T
  S : s.naturals 12 = S

private structure ReduceReady {F : Type*} (s : State F)
    (entry d B U w T S j : ℕ) : Prop where
  regs : ReduceRegisters s d B U w T S
  pc : s.pc = entry+3
  status : s.status = .running
  zero : s.naturals 6 = 0
  one : s.naturals 7 = 1
  shift : s.naturals 4 = j

private structure InnerReady {F : Type*} (s : State F)
    (entry d B U w T S j k : ℕ) : Prop where
  regs : ReduceRegisters s d B U w T S
  pc : s.pc = entry+12
  status : s.status = .running
  zero : s.naturals 6 = 0
  one : s.naturals 7 = 1
  shift : s.naturals 4 = j
  idx : s.naturals 0 = k
  left : s.naturals 2 = U+j+k
  right : s.naturals 3 = B+k

private theorem reduction_start {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time entry d B U w T S : ℕ)
    (hfetch : ∀ k, k < 20 → code[entry+k]? = (monicReductionCode entry)[k]?)
    (h : ReduceRegisters (run code input time) d B U w T S)
    (p : (run code input time).pc = entry) (r : (run code input time).status = .running) :
    let s := run code input time
    let z := run code input (time+3)
    ReduceReady z entry d B U w T S (w-d) ∧
      z.fields = s.fields ∧ z.fieldOps = s.fieldOps ∧ z.fieldSpace = s.fieldSpace := by
  have e0 := hfetch 0 (by decide)
  have e1 := hfetch 1 (by decide)
  have e2 := hfetch 2 (by decide)
  simp only [monicReductionCode,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Nat.add_zero] at e0 e1 e2
  rcases h with ⟨a,b,c,f,e,v⟩
  simp only [run]
  simp [step,p,r,e0,e1,e2,nextNat,Nat.add_assoc,a,f]
  exact ⟨⟨by simp [a],by simp [b],by simp [c],by simp [f],by simp [e],by simp [v]⟩,
    rfl,rfl,by simp,by simp,by simp [a,f]⟩

private theorem reduction_header {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time entry d B U w T S j cap : ℕ)
    (hfetch : ∀ k, k < 20 → code[entry+k]? = (monicReductionCode entry)[k]?)
    (h : ReduceReady (run code input time) entry d B U w T S (j+1))
    (sp : (run code input time).fieldSpace ≤ cap)
    (hcap : U+j+d+1 ≤ cap) (tcap : T+1 ≤ cap) :
    let s := run code input time
    let z := run code input (time+9)
    InnerReady z entry d B U w T S j 0 ∧ z.fieldOps = s.fieldOps ∧
      z.fieldSpace ≤ cap ∧
      z.fields = Function.update (Function.update s.fields T (s.fields (U+j+d))) (U+j+d) 0 := by
  rcases h with ⟨⟨a,b,c,f,e,v⟩,p,r,h0,h1,hj⟩
  have e3 : code[entry+3]? = some (.branchNatEq 4 6 (entry+20) (entry+4)) := by rw [hfetch 3 (by decide)]; rfl
  have e4 : code[entry+4]? = some (.natSub 4 4 7) := by rw [hfetch 4 (by decide)]; rfl
  have e5 : code[entry+5]? = some (.natAdd 1 4 8) := by rw [hfetch 5 (by decide)]; rfl
  have e6 : code[entry+6]? = some (.natAdd 1 1 10) := by rw [hfetch 6 (by decide)]; rfl
  have e7 : code[entry+7]? = some (.fieldMove 5 1) := by rw [hfetch 7 (by decide)]; rfl
  have e8 : code[entry+8]? = some (.fieldConst 1 0) := by rw [hfetch 8 (by decide)]; rfl
  have e9 : code[entry+9]? = some (.natAdd 2 4 10) := by rw [hfetch 9 (by decide)]; rfl
  have e10 : code[entry+10]? = some (.natAdd 3 9 6) := by rw [hfetch 10 (by decide)]; rfl
  have e11 : code[entry+11]? = some (.natConst 0 0) := by rw [hfetch 11 (by decide)]; rfl
  simp only [run]
  simp [step,p,r,e3,e4,e5,e6,e7,e8,e9,e10,e11,nextNat,nextField,touch,sp,hcap,tcap,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,a,b,c,e,h0,h1,hj,max_le_iff]
  refine ⟨?_,by omega⟩
  exact ⟨⟨by simp [a],by simp [b],by simp [c],by simp [f],by simp [e],by simp [v]⟩,
    rfl,rfl,h0,h1,by simp,by simp,by simp [Nat.add_comm],by simp⟩

private theorem reduction_cell {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time entry d B U w T S j k cap : ℕ)
    (hfetch : ∀ u, u < 20 → code[entry+u]? = (monicReductionCode entry)[u]?)
    (h : InnerReady (run code input time) entry d B U w T S j k) (hk : k<d)
    (sp : (run code input time).fieldSpace ≤ cap)
    (lcap : U+j+k+1 ≤ cap) (rcap : B+k+1 ≤ cap) (scap : S+1 ≤ cap) (tcap : T+1 ≤ cap)
    (away : U+j+k ≠ S) :
    let s := run code input time
    let z := run code input (time+7)
    InnerReady z entry d B U w T S j (k+1) ∧ z.fieldOps = s.fieldOps+2 ∧
      z.fieldSpace ≤ cap ∧
      z.fields = Function.update (Function.update s.fields S (s.fields T * s.fields (B+k)))
        (U+j+k) (s.fields (U+j+k) - s.fields T * s.fields (B+k)) := by
  rcases h with ⟨⟨a,b,c,f,e,v⟩,p,r,h0,h1,hj,hi,hl,hr⟩
  have e12 : code[entry+12]? = some (.branchNatLt 0 8 (entry+13) (entry+19)) := by rw [hfetch 12 (by decide)]; rfl
  have e13 : code[entry+13]? = some (.fieldMul 12 5 3) := by rw [hfetch 13 (by decide)]; rfl
  have e14 : code[entry+14]? = some (.fieldSub 2 2 12) := by rw [hfetch 14 (by decide)]; rfl
  have e15 : code[entry+15]? = some (.natAdd 2 2 7) := by rw [hfetch 15 (by decide)]; rfl
  have e16 : code[entry+16]? = some (.natAdd 3 3 7) := by rw [hfetch 16 (by decide)]; rfl
  have e17 : code[entry+17]? = some (.natAdd 0 0 7) := by rw [hfetch 17 (by decide)]; rfl
  have e18 : code[entry+18]? = some (.jump (entry+12)) := by rw [hfetch 18 (by decide)]; rfl
  simp only [run]
  simp [step,p,r,e12,e13,e14,e15,e16,e17,e18,nextNat,nextField,touch,
    a,e,v,hl,hr,hi,h1,hk,sp,lcap,rcap,scap,tcap,Nat.add_assoc,max_le_iff,away]
  refine ⟨?_,?_⟩
  · exact ⟨⟨by simp [a],by simp [b],by simp [c],by simp [f],by simp [e],by simp [v]⟩,
      rfl,rfl,h0,h1,by simp [hj],by simp,by simp [hl,Nat.add_assoc],by simp [hr,Nat.add_assoc]⟩
  · constructor
    · repeat constructor <;> omega
    · rw [Function.update_of_ne (by omega : U+(j+k) ≠ S)]

private theorem reduction_leave_inner {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time entry d B U w T S j : ℕ)
    (hfetch : ∀ u, u < 20 → code[entry+u]? = (monicReductionCode entry)[u]?)
    (h : InnerReady (run code input time) entry d B U w T S j d) :
    let s := run code input time
    let z := run code input (time+2)
    ReduceReady z entry d B U w T S j ∧
      z.fieldOps = s.fieldOps ∧ z.fieldSpace = s.fieldSpace ∧ z.fields = s.fields := by
  rcases h with ⟨regs,p,r,h0,h1,hj,hi,_,_⟩
  have e12 : code[entry+12]? = some (.branchNatLt 0 8 (entry+13) (entry+19)) := by rw [hfetch 12 (by decide)]; rfl
  have e19 : code[entry+19]? = some (.jump (entry+3)) := by rw [hfetch 19 (by decide)]; rfl
  have hd := regs.d
  simp only [run]
  simp [step,p,r,e12,e19,hd,hi]
  exact ⟨⟨regs.d,regs.B,regs.U,regs.w,regs.T,regs.S⟩,rfl,rfl,h0,h1,hj⟩

private structure SubtractInvariant {F : Type*} [Ring F] (base s : State F)
    (entry d B U w T S j cap k : ℕ) : Prop where
  ready : InnerReady s entry d B U w T S j k
  budget : s.fieldOps = base.fieldOps+2*k
  space : s.fieldSpace ≤ cap
  coeff : ∀ u < d,
    s.fields (U+j+u) =
      if u<k then base.fields (U+j+u) - base.fields T * base.fields (B+u)
      else base.fields (U+j+u)
  frame : ∀ x, x ≠ S → (x < U+j ∨ U+j+d ≤ x) → s.fields x = base.fields x

private theorem reduction_inner {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time entry d B U w T S j cap : ℕ)
    (hfetch : ∀ u, u < 20 → code[entry+u]? = (monicReductionCode entry)[u]?)
    (h : InnerReady (run code input time) entry d B U w T S j 0)
    (sp : (run code input time).fieldSpace ≤ cap)
    (hB : B+d+1≤U) (hw : j+d<w) (hT : U+w≤T) (hS : U+w≤S) (sep : T≠S)
    (tcap : T+1≤cap) (scap : S+1≤cap)
    (k : ℕ) (hk : k ≤ d) :
    SubtractInvariant (run code input time) (run code input (time+7*k))
      entry d B U w T S j cap k := by
  induction k with
  | zero => simpa using
      (show SubtractInvariant (run code input time) (run code input time)
        entry d B U w T S j cap 0 from
          ⟨h,by simp,sp,fun _ _ => by simp,fun _ _ _ => rfl⟩)
  | succ k ih =>
    let t := time+7*k
    let start := run code input time
    let s := run code input t
    have inv := ih (by omega)
    have eq : time+7*(k+1) = t+7 := by simp [t,Nat.mul_add,Nat.add_assoc]
    obtain ⟨hr,op,spc,ff⟩ :=
      reduction_cell code input t entry d B U w T S j k cap hfetch inv.ready (by omega)
        inv.space (by omega) (by omega) scap tcap (by omega)
    rw [eq]
    refine ⟨hr,?_,spc,?_,?_⟩
    · rw [op,inv.budget]
      simp [Nat.mul_add,Nat.add_assoc]
    · intro u hu
      have du : U+j+u ≠ S := by omega
      by_cases he : u=k
      · subst u
        have frT : s.fields T = start.fields T := inv.frame T sep (Or.inr (by omega))
        have frB : s.fields (B+k) = start.fields (B+k) :=
          inv.frame (B+k) (by omega) (Or.inl (by omega))
        have old : s.fields (U+j+k) = start.fields (U+j+k) := by simpa using inv.coeff k hu
        rw [ff,Function.update_self,frT,frB,old,if_pos (by omega)]
      · have dst : U+j+u ≠ U+j+k := by omega
        rw [ff,Function.update_of_ne dst,Function.update_of_ne du,inv.coeff u hu]
        by_cases hk' : u<k
        · rw [if_pos hk',if_pos (by omega)]
        · rw [if_neg hk',if_neg (by omega)]
    · intro x hx hrange
      rw [ff,Function.update_of_ne (by omega : x ≠ U+j+k),Function.update_of_ne hx]
      exact inv.frame x hx hrange

private theorem reduction_round {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time entry d B U w T S j cap : ℕ)
    (hfetch : ∀ u, u < 20 → code[entry+u]? = (monicReductionCode entry)[u]?)
    (h : ReduceReady (run code input time) entry d B U w T S (j+1))
    (space : (run code input time).fieldSpace ≤ cap)
    (hB : B+d+1≤U) (hw : j+d<w) (hT : U+w≤T) (hS : U+w≤S) (sep : T≠S)
    (tcap : T+1≤cap) (scap : S+1≤cap) :
    let t := run code input time
    let z := run code input (time+(11+7*d))
    ReduceReady z entry d B U w T S j ∧
      z.fieldOps=t.fieldOps+2*d ∧ z.fieldSpace≤cap ∧
      (z.fields (U+j+d)=0) ∧
      (∀ k<d, z.fields (U+j+k) =
        t.fields (U+j+k) - t.fields (U+j+d) * t.fields (B+k)) ∧
      (∀ x, x≠T → x≠S → (x<U+j ∨ U+j+d<x) → z.fields x=t.fields x) := by
  let head := time+9
  let s := run code input time
  obtain ⟨hr,op,sp,mem⟩ :=
    reduction_header code input time entry d B U w T S j cap hfetch h space (by omega) tcap
  have inv :=
    reduction_inner code input head entry d B U w T S j cap hfetch hr sp hB hw hT hS sep tcap scap d le_rfl
  obtain ⟨zReady,zOps,zSpace,zFields⟩ :=
    reduction_leave_inner code input (head+7*d) entry d B U w T S j hfetch inv.ready
  have teq : time+(11+7*d)=head+7*d+2 := by dsimp [head]; omega
  change (run code input head).fields = _ at mem
  change (run code input head).fieldOps = _ at op
  simp only [teq,zFields,zOps,zSpace]
  refine ⟨zReady,?_,inv.space,?_,?_,?_⟩
  · rw [inv.budget,op]
  · rw [inv.frame _ (by omega) (Or.inr le_rfl),mem,Function.update_self]
  · intro k hk
    rw [inv.coeff k hk,if_pos hk,mem]
    simp [Function.update_of_ne (by omega : U+j+k ≠ T),
      Function.update_of_ne (by omega : U+j+k ≠ U+j+d),
      Function.update_of_ne (by omega : B+k ≠ U+j+d),
      Function.update_of_ne (by omega : B+k ≠ T),
      Function.update_of_ne (by omega : T ≠ U+j+d)]
  · intro x xT xS outside
    rw [inv.frame x xS (by omega),mem,Function.update_of_ne (by omega : x ≠ U+j+d),
      Function.update_of_ne xT]

private theorem cancel_coefficient {F : Type*} [Field F]
    (a b : F[X]) (j d k : ℕ) :
    (a - monomial j (a.coeff (j+d))*b).coeff k =
      if j≤k then a.coeff k - a.coeff (j+d) * b.coeff (k-j) else a.coeff k := by
  rw [coeff_sub]
  split_ifs with h
  · have hc := coeff_monomial_mul b j (k-j) (a.coeff (j+d))
    rw [Nat.sub_add_cancel h] at hc
    rw [hc]
  · rw [← C_mul_X_pow_eq_monomial,mul_assoc,coeff_C_mul,
      coeff_X_pow_mul',if_neg (by omega : ¬j≤k),mul_zero,sub_zero]

private theorem cancel_degree {F : Type*} [Field F]
    (a b : F[X]) (j d : ℕ) (hb : b.Monic) (db : b.natDegree=d)
    (ha : a.degree < (j+d+1 : ℕ)) :
    (a - monomial j (a.coeff (j+d))*b).degree < (j+d : ℕ) := by
  rw [degree_lt_iff_coeff_zero] at ha ⊢
  intro k hk
  rw [cancel_coefficient,if_pos (by omega : j≤k)]
  by_cases h : k=j+d
  · subst k
    rw [show j+d-j=d by omega,← db,hb.coeff_natDegree,mul_one,sub_self]
  · rw [ha k (by omega),coeff_eq_zero_of_natDegree_lt (by omega : b.natDegree < k-j),mul_zero,sub_self]

private theorem reduction_exit {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time entry d B U w T S : ℕ)
    (hfetch : ∀ u, u < 20 → code[entry+u]? = (monicReductionCode entry)[u]?)
    (h : ReduceReady (run code input time) entry d B U w T S 0) :
    let s := run code input time
    let z := run code input (time+1)
    ReduceRegisters z d B U w T S ∧ z.pc=entry+20 ∧ z.status = .running ∧
      z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  rcases h with ⟨regs,p,r,h0,_,hj⟩
  have e3 : code[entry+3]? = some (.branchNatEq 4 6 (entry+20) (entry+4)) := by rw [hfetch 3 (by decide)]; rfl
  simp only [run]
  simp [step,p,r,e3,h0,hj]
  exact ⟨regs.d,regs.B,regs.U,regs.w,regs.T,regs.S⟩

private theorem reduction_cycles {F : Type*} [Field F]
    (code : Program) (input : Input F) (time entry d B U w T S cap : ℕ)
    (hfetch : ∀ u, u < 20 → code[entry+u]? = (monicReductionCode entry)[u]?)
    (space : (run code input time).fieldSpace ≤ cap)
    (hB : B+d+1≤U) (hT : U+w≤T) (hS : U+w≤S) (sep : T≠S)
    (tcap : T+1≤cap) (scap : S+1≤cap)
    (j : ℕ) (a b : F[X]) (hb : b.Monic) (db : b.natDegree=d)
    (h : ReduceReady (run code input time) entry d B U w T S j)
    (jw : j+d≤w) (ha : a.degree < (j+d : ℕ))
    (coeffA : ∀ k<w, (run code input time).fields (U+k) = a.coeff k)
    (coeffB : ∀ k<d, (run code input time).fields (B+k) = b.coeff k) :
    let s := run code input time
    let z := run code input (time+j*(11+7*d))
    ReduceReady z entry d B U w T S 0 ∧ z.fieldOps=s.fieldOps+2*d*j ∧ z.fieldSpace≤cap ∧
    (∀ k<w, z.fields (U+k) = (a %ₘ b).coeff k) ∧
    (∀ x, x≠T → x≠S → (x<U ∨ U+w≤x) → z.fields x=s.fields x) := by
  induction j generalizing time a with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero]
    have deg : a.degree < b.degree := by simpa [degree_eq_natDegree hb.ne_zero,db] using ha
    rw [(modByMonic_eq_self_iff hb).mpr deg]
    exact ⟨h,by simp,space,coeffA,by simp⟩
  | succ j ih =>
    let t := time+(11+7*d)
    let s := run code input time
    let p := a - monomial j (a.coeff (j+d))*b
    obtain ⟨next,op,mem,clear,inside,fr⟩ :=
      reduction_round code input time entry d B U w T S j cap hfetch h space hB (by omega)
        hT hS sep tcap scap
    have hp : p.degree < (j+d : ℕ) := cancel_degree a b j d hb db (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ha)
    have pmod : p %ₘ b = a %ₘ b := by
      apply modByMonic_eq_of_dvd_sub hb
      exact ⟨-monomial j (a.coeff (j+d)),by simp [p]; ring⟩
    have encoded : ∀ k<w, (run code input t).fields (U+k) = p.coeff k := by
      intro k kw
      by_cases hkj : k < j
      · rw [fr _ (by omega) (by omega) (Or.inl (by omega)),coeffA _ kw]
        simp only [p,cancel_coefficient,if_neg (by omega : ¬j≤k)]
      by_cases hright : j+d < k
      · rw [fr _ (by omega) (by omega) (Or.inr (by omega)),coeffA _ kw]
        change a.coeff k = (a-monomial j (a.coeff (j+d))*b).coeff k
        rw [cancel_coefficient,if_pos (by omega : j≤k),
          coeff_eq_zero_of_natDegree_lt (by omega : b.natDegree < k-j),mul_zero,sub_zero]
      by_cases top : k=j+d
      · subst k
        rw [show (run code input t).fields (U+(j+d)) = 0 by simpa [Nat.add_assoc] using clear]
        exact ((degree_lt_iff_coeff_zero p (j+d)).mp hp _ le_rfl).symm
      have u : k-j<d := by omega
      have eq : U+j+(k-j)=U+k := by omega
      have row := inside (k-j) u
      have lead : (run code input time).fields (U+j+d) = a.coeff (j+d) := by
        simpa only [Nat.add_assoc] using coeffA (j+d) (by omega)
      rw [eq,coeffA _ kw,lead,coeffB _ u] at row
      rw [row]
      simp only [p,cancel_coefficient,if_pos (by omega : j≤k)]
    have sameB : ∀ k<d, (run code input t).fields (B+k)=b.coeff k :=
      fun k hk => (fr _ (by omega) (by omega) (Or.inl (by omega))).trans (coeffB k hk)
    obtain ⟨fin,ops,capOK,res,frame⟩ :=
      ih t mem p next (by omega) hp encoded sameB
    have teq : time+(j+1)*(11+7*d)=t+j*(11+7*d) := by simp [t,Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    simp only [teq]
    refine ⟨fin,?_,capOK,?_,?_⟩
    · rw [ops,op]
      ring
    · simpa only [pmod] using res
    · intro x xT xS hx
      exact (frame x xT xS hx).trans (fr x xT xS (by omega))

/-- Dense remainder around a monic modulus, in a single relocatable execution.
The loop runs for exactly w−d high coefficients, whether zero or nonzero.
It uses two scratch cells and exactly 2d(w−d) field operations. -/
theorem monicReduction_correct {F : Type*} [Field F]
    (code : Program) (input : Input F) (time entry d B U w T S : ℕ)
    (a b : F[X]) (hfetch : ∀ j, j < 20 → code[entry+j]? = (monicReductionCode entry)[j]?)
    (pc : (run code input time).pc=entry) (running : (run code input time).status=.running)
    (hd : (run code input time).naturals 8=d) (h9 : (run code input time).naturals 9=B)
    (h10 : (run code input time).naturals 10=U) (h11 : (run code input time).naturals 11=w)
    (h5 : (run code input time).naturals 5=T) (h12 : (run code input time).naturals 12=S)
    (hb : b.Monic) (db : b.natDegree=d) (wa : a.degree < (w : ℕ)) (dw : d≤w)
    (hB : B+d+1≤U) (hT : U+w≤T) (hS : U+w≤S) (sep : T≠S)
    (coeffA : ∀ k<w, (run code input time).fields (U+k)=a.coeff k)
    (coeffB : ∀ k<d, (run code input time).fields (B+k)=b.coeff k) :
    let s := run code input time
    let z := run code input (time+3+(w-d)*(11+7*d)+1)
    z.pc=entry+20 ∧ z.status=.running ∧ z.fieldOps=s.fieldOps+2*d*(w-d) ∧
      z.fieldSpace ≤ max s.fieldSpace (max (T+1) (S+1)) ∧
      (∀ k<w, z.fields (U+k)=(a %ₘ b).coeff k) ∧
      (∀ x, x≠T → x≠S → (x<U ∨ U+w≤x) → z.fields x=s.fields x) ∧
      (z.naturals 8=d ∧ z.naturals 9=B ∧ z.naturals 10=U ∧
        z.naturals 11=w ∧ z.naturals 5=T ∧ z.naturals 12=S) := by
  let start := run code input time
  let cap := max start.fieldSpace (max (T+1) (S+1))
  obtain ⟨ready,fields,ops,sp⟩ :=
    reduction_start code input time entry d B U w T S hfetch ⟨hd,h9,h10,h11,h5,h12⟩ pc running
  have capOK : (run code input (time+3)).fieldSpace ≤ cap := by
    rw [sp]
    exact le_max_left _ _
  have ca : ∀ k<w, (run code input (time+3)).fields (U+k)=a.coeff k := by
    simpa only [fields] using coeffA
  have cb : ∀ k<d, (run code input (time+3)).fields (B+k)=b.coeff k := by
    simpa only [fields] using coeffB
  obtain ⟨fin,opb,spb,res,fr⟩ :=
    reduction_cycles code input (time+3) entry d B U w T S cap hfetch capOK hB hT hS sep
      ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
      (w-d) a b hb db ready (by omega) (by rwa [Nat.sub_add_cancel dw]) ca cb
  obtain ⟨regs,p,z,ff,op,space⟩ :=
    reduction_exit code input (time+3+(w-d)*(11+7*d)) entry d B U w T S hfetch fin
  refine ⟨p,z,?_,space ▸ spb,?_,?_,⟨regs.d,regs.B,regs.U,regs.w,regs.T,regs.S⟩⟩
  · rw [op,opb,ops]
  · simpa only [ff] using res
  · simpa only [ff,fields] using fr

end ANTLocal.Ch20.FrobeniusMachine
end

@[expose] public section
namespace ANTLocal.Ch20.FrobeniusMachine

open ANTLocal.Computation.FieldRAM

/-- Move a residue into its operand register range and clear the product
buffer for the next multiplication. Both coefficient blocks are relocatable. -/
def recycleProductCode (entry : ℕ) : Program :=
  [.natConst 6 0, .natConst 7 1, .branchNatLt 6 8 (entry+3) (entry+9),
   .natAdd 1 9 6, .natAdd 2 10 6, .fieldMove 1 2, .fieldConst 2 0,
   .natAdd 6 6 7, .jump (entry+2)]

private structure RecycleReady {F : Type*} (s : State F) (entry d A C k : ℕ) : Prop where
  pc : s.pc=entry+2
  running : s.status=.running
  width : s.naturals 8=d
  dst : s.naturals 9=A
  src : s.naturals 10=C
  index : s.naturals 6=k
  one : s.naturals 7=1

private theorem recycle_start {F : Type*} [Ring F] (code : Program) (input : Input F)
    (time entry d A C : ℕ)
    (fetch : ∀ j<9, code[entry+j]?=(recycleProductCode entry)[j]?)
    (pc : (run code input time).pc=entry) (rs : (run code input time).status=.running)
    (h8 : (run code input time).naturals 8=d) (h9 : (run code input time).naturals 9=A)
    (h10 : (run code input time).naturals 10=C) :
    let s := run code input time
    let t := run code input (time+2)
    RecycleReady t entry d A C 0 ∧ t.fields=s.fields ∧ t.fieldOps=s.fieldOps ∧
      t.fieldSpace=s.fieldSpace := by
  have e0 : code[entry]?=some (.natConst 6 0) := by simpa [recycleProductCode] using fetch 0 (by decide)
  have e1 : code[entry+1]?=some (.natConst 7 1) := by rw [fetch 1 (by decide)]; rfl
  simp only [run]
  simp [step,pc,rs,e0,e1,nextNat]
  exact ⟨rfl,rfl,h8,h9,h10,rfl,rfl⟩

private theorem recycle_step {F : Type*} [Ring F] (code : Program) (input : Input F)
    (time entry d A C cap k : ℕ)
    (fetch : ∀ j<9, code[entry+j]?=(recycleProductCode entry)[j]?)
    (ready : RecycleReady (run code input time) entry d A C k) (hk : k<d)
    (sep : A+d≤C) (mem : C+d≤cap) (sp : (run code input time).fieldSpace≤cap) :
    let s := run code input time
    let t := run code input (time+7)
    RecycleReady t entry d A C (k+1) ∧ t.fieldOps=s.fieldOps ∧ t.fieldSpace≤cap ∧
      t.fields=Function.update (Function.update s.fields (A+k) (s.fields (C+k))) (C+k) 0 := by
  rcases ready with ⟨pc,rs,hd,hA,hC,hi,h1⟩
  have e2 : code[entry+2]?=some (.branchNatLt 6 8 (entry+3) (entry+9)) := by rw [fetch 2 (by decide)]; rfl
  have e3 : code[entry+3]?=some (.natAdd 1 9 6) := by rw [fetch 3 (by decide)]; rfl
  have e4 : code[entry+4]?=some (.natAdd 2 10 6) := by rw [fetch 4 (by decide)]; rfl
  have e5 : code[entry+5]?=some (.fieldMove 1 2) := by rw [fetch 5 (by decide)]; rfl
  have e6 : code[entry+6]?=some (.fieldConst 2 0) := by rw [fetch 6 (by decide)]; rfl
  have e7 : code[entry+7]?=some (.natAdd 6 6 7) := by rw [fetch 7 (by decide)]; rfl
  have e8 : code[entry+8]?=some (.jump (entry+2)) := by rw [fetch 8 (by decide)]; rfl
  have aCap : A+k+1≤cap := by omega
  have cCap : C+k+1≤cap := by omega
  simp only [run]
  simp [step,pc,rs,e2,e3,e4,e5,e6,e7,e8,nextNat,nextField,touch,hd,hA,hC,hi,h1,hk,
    Nat.add_assoc,max_le_iff,aCap,cCap,sp]
  exact ⟨⟨rfl,rfl,hd,hA,hC,by simp [hi,h1],by simp [h1]⟩,by omega⟩

private theorem recycle_end {F : Type*} [Ring F] (code : Program) (input : Input F)
    (time entry d A C : ℕ)
    (fetch : ∀ j<9, code[entry+j]?=(recycleProductCode entry)[j]?)
    (ready : RecycleReady (run code input time) entry d A C d) :
    let s := run code input time
    let t := run code input (time+1)
    t.pc=entry+9 ∧ t.status=.running ∧ t.fields=s.fields ∧
      t.fieldOps=s.fieldOps ∧ t.fieldSpace=s.fieldSpace := by
  have e2 : code[entry+2]?=some (.branchNatLt 6 8 (entry+3) (entry+9)) := by rw [fetch 2 (by decide)]; rfl
  simp [run,step,ready.pc,ready.running,ready.index,ready.width,e2]

private theorem recycle_cycles {F : Type*} [Ring F] (code : Program) (input : Input F)
    (time entry d A C cap : ℕ)
    (fetch : ∀ j<9, code[entry+j]?=(recycleProductCode entry)[j]?)
    (ready : RecycleReady (run code input time) entry d A C 0)
    (sep : A+d≤C) (mem : C+d≤cap) (sp : (run code input time).fieldSpace≤cap)
    (k : ℕ) (hk : k≤d) :
    let s := run code input time
    let t := run code input (time+7*k)
    RecycleReady t entry d A C k ∧ t.fieldOps=s.fieldOps ∧ t.fieldSpace≤cap ∧
    (∀ i<k,t.fields (A+i)=s.fields (C+i)) ∧ (∀ i<k,t.fields (C+i)=0) ∧
    (∀ x,(x<A ∨ A+k≤x) → (x<C ∨ C+k≤x) → t.fields x=s.fields x) := by
  induction k with
  | zero => simp [ready,sp]
  | succ k ih =>
    obtain ⟨r,op,sp',dst,src,frame⟩ := ih (by omega)
    obtain ⟨q,op',sp'',fields⟩ := recycle_step code input (time+7*k) entry d A C cap k
      fetch r (by omega) sep mem sp'
    have time_eq : time+7*(k+1)=time+7*k+7 := by omega
    dsimp only
    rw [time_eq]
    refine ⟨q,op'.trans op,sp'',?_,?_,?_⟩
    · intro i hi
      rw [fields,Function.update_of_ne (by omega : A+i≠C+k)]
      by_cases e : i=k
      · subst i
        rw [Function.update_self,frame (C+k) (Or.inr (by omega)) (Or.inr (by omega))]
      · rw [Function.update_of_ne (by omega : A+i≠A+k)]
        exact dst i (by omega)
    · intro i hi
      rw [fields]
      by_cases e : i=k
      · subst i
        exact Function.update_self _ _ _
      · rw [Function.update_of_ne (by omega : C+i≠C+k),
          Function.update_of_ne (by omega : C+i≠A+k)]
        exact src i (by omega)
    · intro x hx hy
      rw [fields,Function.update_of_ne (by omega : x≠C+k),
        Function.update_of_ne (by omega : x≠A+k)]
      exact frame x (by omega) (by omega)

/-- Recycling uses no charged field operation, clears the old coefficient
block and has an exact instruction count independent of field values. -/
theorem recycleProduct_correct {F : Type*} [Ring F] (code : Program) (input : Input F)
    (time entry d A C : ℕ)
    (fetch : ∀ j<9, code[entry+j]?=(recycleProductCode entry)[j]?)
    (pc : (run code input time).pc=entry) (rs : (run code input time).status=.running)
    (h8 : (run code input time).naturals 8=d) (h9 : (run code input time).naturals 9=A)
    (h10 : (run code input time).naturals 10=C) (sep : A+d≤C) :
    let s := run code input time
    let t := run code input (time+2+7*d+1)
    t.pc=entry+9 ∧ t.status=.running ∧ t.fieldOps=s.fieldOps ∧
      t.fieldSpace≤max s.fieldSpace (C+d) ∧
    (∀ i<d,t.fields (A+i)=s.fields (C+i)) ∧ (∀ i<d,t.fields (C+i)=0) ∧
    (∀ x,(x<A ∨ A+d≤x) → (x<C ∨ C+d≤x) → t.fields x=s.fields x) := by
  obtain ⟨start,fs,ops,sp⟩ := recycle_start code input time entry d A C fetch pc rs h8 h9 h10
  let cap := max (run code input time).fieldSpace (C+d)
  obtain ⟨ready,ops',sp',dst,src,frame⟩ := recycle_cycles code input (time+2) entry d A C cap
    fetch start sep (le_max_right _ _) (sp.symm ▸ le_max_left _ _) d le_rfl
  obtain ⟨ep,er,ef,eo,es⟩ := recycle_end code input (time+2+7*d) entry d A C fetch ready
  refine ⟨ep,er,(eo.trans ops').trans ops,es ▸ sp',?_,?_,?_⟩
  · simpa only [ef,fs] using dst
  · simpa only [ef] using src
  · simpa only [ef,fs] using frame

end ANTLocal.Ch20.FrobeniusMachine
end

@[expose] public section
namespace ANTLocal.Ch20.FrobeniusMachine

open ANTLocal.Computation.FieldRAM Polynomial

def mulReductionRegisters : Program :=
  [.natConst 9 0, .natAdd 10 11 9, .natAdd 11 8 0, .natConst 13 1, .natAdd 12 5 13]

/-- Schoolbook multiplication followed immediately by monic remainder. The
modulus is stored at base zero. The subroutine uses the output range as
remainder storage and keeps both operands and the modulus. -/
def modularProductCode (entry : ℕ) : Program :=
  schoolbookMulCode entry ++ mulReductionRegisters ++ monicReductionCode (entry+23)

private theorem schoolbookMulCode_length (entry : ℕ) : (schoolbookMulCode entry).length = 18 := by
  simp [schoolbookMulCode, schoolbookRowCode]

private theorem modularProductCode_get_middle (entry j : ℕ) (hj : j < 5) :
    (modularProductCode entry)[18+j]? = mulReductionRegisters[j]? := by
  unfold modularProductCode
  have h : (schoolbookMulCode entry ++ mulReductionRegisters).length = 23 := by
    simp [schoolbookMulCode_length, mulReductionRegisters]
  rw [List.getElem?_append_left (by omega : 18+j < (schoolbookMulCode entry ++ mulReductionRegisters).length)]
  rw [List.getElem?_append_right (by rw [schoolbookMulCode_length]; omega),
    schoolbookMulCode_length, Nat.add_sub_cancel_left]

set_option maxHeartbeats 800000 in
-- The five-step machine trace expands nested state updates.
private theorem prepare_reduction {F : Type*} [Field F]
    (code : Program) (input : Input F) (time entry d C T : ℕ)
    (hfetch : ∀ j,j<43 → code[entry+j]?=(modularProductCode entry)[j]?)
    (pc : (run code input time).pc=entry+18)
    (status : (run code input time).status=.running)
    (d8 : (run code input time).naturals 8=d)
    (d0 : (run code input time).naturals 0=d)
    (C11 : (run code input time).naturals 11=C)
    (T5 : (run code input time).naturals 5=T) :
    let s := run code input time
    let z := run code input (time+5)
    z.pc=entry+23 ∧ z.status=.running ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace=s.fieldSpace ∧ z.fields=s.fields ∧
      z.naturals 8=d ∧ z.naturals 9=0 ∧ z.naturals 10=C ∧ z.naturals 11=2*d ∧
      z.naturals 5=T ∧ z.naturals 12=T+1 := by
  have e18 : code[entry+18]?=some (.natConst 9 0) := by rw [hfetch 18 (by decide)]; exact modularProductCode_get_middle entry 0 (by decide)
  have e19 : code[entry+19]?=some (.natAdd 10 11 9) := by rw [hfetch 19 (by decide)]; exact modularProductCode_get_middle entry 1 (by decide)
  have e20 : code[entry+20]?=some (.natAdd 11 8 0) := by rw [hfetch 20 (by decide)]; exact modularProductCode_get_middle entry 2 (by decide)
  have e21 : code[entry+21]?=some (.natConst 13 1) := by rw [hfetch 21 (by decide)]; exact modularProductCode_get_middle entry 3 (by decide)
  have e22 : code[entry+22]?=some (.natAdd 12 5 13) := by rw [hfetch 22 (by decide)]; exact modularProductCode_get_middle entry 4 (by decide)
  simp only [run]
  simp [step,pc,status,e18,e19,e20,e21,e22,nextNat,d0,d8,C11,T5,Nat.add_assoc,two_mul]

set_option maxHeartbeats 1000000 in
-- Composition checks several instantiated machine traces.
/-- A complete modular multiplication from one machine state. The operands
have width d and the preserved monic modulus has degree d. The quadratic
charge includes all products, additions and shifted subtractions. -/
theorem modularProduct_correct {F : Type*} [Field F]
    (code : Program) (input : Input F) (time entry d A B C T : ℕ) (a b f : F[X])
    (hfetch : ∀ j,j<43 → code[entry+j]?=(modularProductCode entry)[j]?)
    (pc : (run code input time).pc=entry)
    (running : (run code input time).status=.running)
    (d8 : (run code input time).naturals 8=d) (d0 : (run code input time).naturals 0=d)
    (r4 : (run code input time).naturals 4=0)
    (A9 : (run code input time).naturals 9=A) (B10 : (run code input time).naturals 10=B)
    (C11 : (run code input time).naturals 11=C) (T5 : (run code input time).naturals 5=T)
    (ha : A+d≤C) (hb : B+d≤C) (hc : d+1≤C) (ht : C+2*d≤T)
    (wa : a.natDegree<d) (wb : b.natDegree<d) (mf : f.Monic) (wf : f.natDegree=d)
    (ac : ∀ k<d, (run code input time).fields (A+k)=a.coeff k)
    (bc : ∀ k<d, (run code input time).fields (B+k)=b.coeff k)
    (fc : ∀ k<d, (run code input time).fields k=f.coeff k)
    (zc : ∀ k<2*d, (run code input time).fields (C+k)=0) :
    let s := run code input time
    let z := run code input (time+d*(12+7*d)+1+5+3+d*(11+7*d)+1)
    z.pc=entry+43 ∧ z.status=.running ∧
      z.fieldOps=s.fieldOps+4*d*d ∧
      z.fieldSpace≤max s.fieldSpace (T+2) ∧
      (∀ k<2*d,z.fields (C+k)=((a*b) %ₘ f).coeff k) ∧
      (∀ x,x≠T → x≠T+1 → (x<C ∨ C+2*d≤x) → z.fields x=s.fields x) ∧
      (z.naturals 8=d ∧ z.naturals 9=0 ∧ z.naturals 10=C ∧ z.naturals 11=2*d ∧
        z.naturals 5=T ∧ z.naturals 12=T+1) := by
  have mfet (j : ℕ) (hj : j<18) : code[entry+j]?=(schoolbookMulCode entry)[j]? := by
    rw [hfetch j (by omega)]
    unfold modularProductCode
    have h : (schoolbookMulCode entry ++ mulReductionRegisters).length = 23 := by
      simp [schoolbookMulCode_length, mulReductionRegisters]
    rw [List.getElem?_append_left (by omega : j < (schoolbookMulCode entry ++ mulReductionRegisters).length)]
    exact List.getElem?_append_left (by simpa [schoolbookMulCode_length] using hj : j < (schoolbookMulCode entry).length)
  have rfet (j : ℕ) (hj : j<20) :
      code[(entry+23)+j]?=(monicReductionCode (entry+23))[j]? := by
    rw [Nat.add_assoc,hfetch (23+j) (by omega)]
    unfold modularProductCode
    have h : (schoolbookMulCode entry ++ mulReductionRegisters).length = 23 := by
      simp [schoolbookMulCode_length, mulReductionRegisters]
    rw [List.getElem?_append_right (by omega : (schoolbookMulCode entry ++ mulReductionRegisters).length ≤ 23+j),
      h, Nat.add_sub_cancel_left]
  let mTime := time+d*(12+7*d)+1
  obtain ⟨mp,ms,mOp,mSp,mFr,mCo⟩ := schoolbookMul_polynomial_correct code input time entry d d A B C T a b
    mfet pc running d8 d0 r4 A9 B10 C11 T5 ha hb (by omega) wa wb ac bc
    (fun k hk => zc k (by omega))
  have mRegs := (schoolbookMul_correct code input time entry d d A B C T
    mfet pc running d8 d0 r4 A9 B10 C11 T5 ha hb (by omega)).2.2.2.2.2.2
  obtain ⟨rp,rs,rop,rsp,rf,rd,r9,r10,r11,r5,r12⟩ :=
    prepare_reduction code input mTime entry d C T hfetch mp ms mRegs.1 mRegs.2.1 mRegs.2.2.2.2.2.1 mRegs.2.2.2.2.2.2
  try dsimp only at rp rs rop rsp rf rd r9 r10 r11 r5 r12
  generalize hTime : mTime+5 = rTime at rp rs rop rsp rf rd r9 r10 r11 r5 r12
  have mulDeg : (a*b).degree < (2*d : ℕ) := by
    refine lt_of_le_of_lt degree_le_natDegree ?_
    exact_mod_cast (show (a*b).natDegree<2*d from by
      have h := natDegree_mul_le (p:=a) (q:=b)
      omega)
  have divData (k : ℕ) (hk : k<d) : (run code input rTime).fields (0+k)=f.coeff k := by
    simpa only [rf,Nat.zero_add] using
      (mFr k (by omega) (Or.inl (by omega))).trans (fc k hk)
  have prodData (k : ℕ) (hk : k<2*d) : (run code input rTime).fields (C+k)=(a*b).coeff k := by
    simpa only [rf] using mCo k (by omega)
  obtain ⟨zp,zs,zop,zsp,zcoeff,zframe,zRegs⟩ :=
    monicReduction_correct code input rTime (entry+23) d 0 C (2*d) T (T+1) (a*b) f rfet rp rs
      rd r9 r10 r11 r5 r12 mf wf mulDeg (by omega) (by simpa only [Nat.zero_add] using hc)
      ht (ht.trans (Nat.le_succ T)) (by omega) prodData divData
  have nsub : 2*d-d=d := by omega
  dsimp only at zp zs zop zsp zcoeff zframe zRegs ⊢
  simp only [nsub] at zp zs zop zsp zcoeff zframe zRegs
  refine ⟨by simpa only [Nat.add_assoc,Nat.reduceAdd] using zp,zs,?_,?_,zcoeff,?_,zRegs⟩
  · rw [zop,rop,mOp]
    ring
  · have oldSpace : (run code input rTime).fieldSpace ≤
        max (run code input time).fieldSpace (T+1) := by
      simpa only [rsp] using mSp
    have cap : max (run code input rTime).fieldSpace (max (T+1) (T+1+1)) ≤
        max (run code input time).fieldSpace (T+2) := by
      refine max_le (oldSpace.trans (max_le_max_left _ (by omega))) (max_le ?_ ?_)
      · exact le_max_of_le_right (by omega)
      · exact le_max_right _ _
    exact zsp.trans cap
  · intro x e1 e2 side
    rw [zframe x e1 e2 side,rf]
    exact mFr x e1 (by omega)

end ANTLocal.Ch20.FrobeniusMachine
end

@[expose] public section
namespace ANTLocal.Ch20.FrobeniusMachine

open ANTLocal.Computation.FieldRAM Polynomial

/-- Switch from squaring to multiplying by the retained base polynomial.
The base lies immediately below the square buffer, and the second product
uses the following fresh coefficient block. -/
def prepareBitOneCode : Program :=
  [.natConst 13 0, .natAdd 9 10 13, .natSub 10 10 8, .natAdd 11 9 11,
   .natAdd 0 8 13, .natConst 4 0]

/-- The bit-one update performs both modular products in one machine run. -/
def bitOneCode (entry : ℕ) : Program :=
  modularProductCode entry ++ prepareBitOneCode ++ modularProductCode (entry+49)

private theorem powerProduct_length (entry : ℕ) : (modularProductCode entry).length=43 := by
  simp [modularProductCode,schoolbookMulCode,schoolbookRowCode,mulReductionRegisters,monicReductionCode]

private theorem fetch_bit_middle (entry j : ℕ) (hj : j<6) :
    (bitOneCode entry)[43+j]? = prepareBitOneCode[j]? := by
  unfold bitOneCode
  have h : (modularProductCode entry ++ prepareBitOneCode).length=49 := by
    simp [powerProduct_length,prepareBitOneCode]
  rw [List.getElem?_append_left
    (by omega : 43+j < (modularProductCode entry ++ prepareBitOneCode).length)]
  rw [List.getElem?_append_right (by rw [powerProduct_length]; omega),
    powerProduct_length,Nat.add_sub_cancel_left]

set_option maxHeartbeats 800000 in
-- The proof opens six consecutive interpreter steps and their state updates.
private theorem prepare_bit_one {F : Type*} [Field F]
    (code : Program) (input : Input F) (time entry d C T : ℕ)
    (fetch : ∀ j<92, code[entry+j]?=(bitOneCode entry)[j]?)
    (pc : (run code input time).pc=entry+43)
    (running : (run code input time).status=.running)
    (d8 : (run code input time).naturals 8=d)
    (C10 : (run code input time).naturals 10=C)
    (w11 : (run code input time).naturals 11=2*d)
    (T5 : (run code input time).naturals 5=T) :
    let s := run code input time
    let z := run code input (time+6)
    z.pc=entry+49 ∧ z.status=.running ∧ z.fields=s.fields ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace ∧
      z.naturals 8=d ∧ z.naturals 0=d ∧ z.naturals 4=0 ∧
      z.naturals 9=C ∧ z.naturals 10=C-d ∧ z.naturals 11=C+2*d ∧ z.naturals 5=T := by
  have e43 : code[entry+43]?=some (.natConst 13 0) := by
    rw [fetch 43 (by decide)]; exact fetch_bit_middle entry 0 (by decide)
  have e44 : code[entry+44]?=some (.natAdd 9 10 13) := by
    rw [fetch 44 (by decide)]; exact fetch_bit_middle entry 1 (by decide)
  have e45 : code[entry+45]?=some (.natSub 10 10 8) := by
    rw [fetch 45 (by decide)]; exact fetch_bit_middle entry 2 (by decide)
  have e46 : code[entry+46]?=some (.natAdd 11 9 11) := by
    rw [fetch 46 (by decide)]; exact fetch_bit_middle entry 3 (by decide)
  have e47 : code[entry+47]?=some (.natAdd 0 8 13) := by
    rw [fetch 47 (by decide)]; exact fetch_bit_middle entry 4 (by decide)
  have e48 : code[entry+48]?=some (.natConst 4 0) := by
    rw [fetch 48 (by decide)]; exact fetch_bit_middle entry 5 (by decide)
  simp only [run]
  simp [step,pc,running,e43,e44,e45,e46,e47,e48,nextNat,d8,C10,w11,T5,Nat.add_assoc]

set_option maxHeartbeats 1500000 in
-- The two ready states are abstracted before reusing the modular-product specification.
/-- One step at a set binary digit, as two physically composed modular
products. The final coefficients encode the square times the original base,
reduced modulo the same monic polynomial. -/
theorem bitOne_correct {F : Type*} [Field F]
    (code : Program) (input : Input F) (time entry d A C T : ℕ) (a b f : F[X])
    (fetch : ∀ j<92, code[entry+j]?=(bitOneCode entry)[j]?)
    (pc : (run code input time).pc=entry) (running : (run code input time).status=.running)
    (r8 : (run code input time).naturals 8=d) (r0 : (run code input time).naturals 0=d)
    (r4 : (run code input time).naturals 4=0)
    (r9 : (run code input time).naturals 9=A) (r10 : (run code input time).naturals 10=A)
    (r11 : (run code input time).naturals 11=C) (r5 : (run code input time).naturals 5=T)
    (ha : A+d≤C) (hc : d+1≤C) (ht : C+4*d≤T)
    (wa : a.natDegree<d) (wb : b.natDegree<d) (mf : f.Monic) (wf : f.natDegree=d)
    (ac : ∀ k<d, (run code input time).fields (A+k)=a.coeff k)
    (bc : ∀ k<d, (run code input time).fields (C-d+k)=b.coeff k)
    (fc : ∀ k<d, (run code input time).fields k=f.coeff k)
    (zc : ∀ k<4*d, (run code input time).fields (C+k)=0) :
    let s := run code input time
    let m := time+d*(12+7*d)+1+5+3+d*(11+7*d)+1
    let z := run code input (m+6+d*(12+7*d)+1+5+3+d*(11+7*d)+1)
    z.pc=entry+92 ∧ z.status=.running ∧ z.fieldOps=s.fieldOps+8*d*d ∧
      z.fieldSpace≤max s.fieldSpace (T+2) ∧
      ∀ k<2*d, z.fields (C+2*d+k)=((a*a*b) %ₘ f).coeff k := by
  have len (p : ℕ) : (modularProductCode p ++ prepareBitOneCode).length=49 := by
    simp [powerProduct_length,prepareBitOneCode]
  have f1 (j : ℕ) (hj : j<43) : code[entry+j]?=(modularProductCode entry)[j]? := by
    rw [fetch j (by omega)]
    unfold bitOneCode
    rw [List.getElem?_append_left (by simpa only [len] using (show j<49 by omega) :
      j < (modularProductCode entry ++ prepareBitOneCode).length)]
    rw [List.getElem?_append_left (by simpa only [powerProduct_length] using hj :
      j < (modularProductCode entry).length)]
  have f2 (j : ℕ) (hj : j<43) :
      code[entry+49+j]?=(modularProductCode (entry+49))[j]? := by
    rw [Nat.add_assoc,fetch (49+j) (by omega)]
    unfold bitOneCode
    rw [List.getElem?_append_right (by simp only [len]; omega :
      (modularProductCode entry ++ prepareBitOneCode).length ≤ 49+j),
      len,Nat.add_sub_cancel_left]
  obtain ⟨p1,s1,o1,cap1,out1,frame1,reg1⟩ := modularProduct_correct code input time entry d A A C T a a f
    f1 pc running r8 r0 r4 r9 r10 r11 r5 ha ha hc (by omega) wa wa mf wf ac ac fc
    (fun k hk => zc k (by omega))
  dsimp only at reg1 ⊢
  generalize hs : time+d*(12+7*d)+1+5+3+d*(11+7*d)+1 = sq at p1 s1 o1 cap1 out1 frame1 reg1
  obtain ⟨h8,_,h10,h11,h5,_⟩ := reg1
  obtain ⟨p2,s2,fields,o2,cap2,j8,j0,j4,j9,j10,j11,j5⟩ :=
    prepare_bit_one code input sq entry d C T fetch p1 s1 h8 h10 h11 h5
  generalize hm : sq+6=mid at p2 s2 fields o2 cap2 j8 j0 j4 j9 j10 j11 j5
  have q : f≠1 := by
    intro eq
    have h : f.natDegree=0 := by simp [eq]
    omega
  have wSq : ((a*a) %ₘ f).natDegree<d := wf ▸ natDegree_modByMonic_lt (a*a) mf q
  have cSq (k : ℕ) (hk : k<d) : (run code input mid).fields (C+k)=((a*a) %ₘ f).coeff k := by
    rw [fields]
    exact out1 k (by omega)
  have cBase (k : ℕ) (hk : k<d) : (run code input mid).fields (C-d+k)=b.coeff k := by
    rw [fields,frame1 _ (by omega) (by omega) (Or.inl (by omega))]
    exact bc k hk
  have cMod (k : ℕ) (hk : k<d) : (run code input mid).fields k=f.coeff k := by
    rw [fields,frame1 _ (by omega) (by omega) (Or.inl (by omega))]
    exact fc k hk
  have cZero (k : ℕ) (hk : k<2*d) : (run code input mid).fields (C+2*d+k)=0 := by
    rw [fields,frame1 _ (by omega) (by omega) (Or.inr (by omega))]
    simpa only [Nat.add_assoc] using zc (2*d+k) (by omega)
  obtain ⟨p3,s3,o3,cap3,out3,_,_⟩ := modularProduct_correct code input mid (entry+49) d
    C (C-d) (C+2*d) T ((a*a) %ₘ f) b f f2 p2 s2 j8 j0 j4 j9 j10 j11 j5
    (by omega) (by omega) (by omega) (by omega) wSq wb mf wf cSq cBase cMod cZero
  have outEq : (((a*a) %ₘ f)*b) %ₘ f = (a*a*b) %ₘ f := by
    apply modByMonic_eq_of_dvd_sub mf
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left (dvd_modByMonic_sub _ _) _
  refine ⟨by simpa only [Nat.add_assoc,Nat.reduceAdd] using p3,s3,?_,?_,?_⟩
  · rw [o3,o2,o1]
    ring
  · apply cap3.trans
    rw [cap2]
    exact max_le cap1 (le_max_right _ _)
  · intro k hk
    rw [out3 k hk,outEq]

end ANTLocal.Ch20.FrobeniusMachine
end

@[expose] public section

namespace ANTLocal.Ch20.FrobeniusMachine.PowerControl
open Polynomial

/-- A positive zero-based offset selects the corresponding binary place from
the right. The execution scans these places in decreasing order. -/
def bitAt (q k : ℕ) : ℕ := (q / 2^k) % 2

/-- The processed higher binary prefix, in the canonical polynomial residue
representation. The lower k digits have yet to be scanned. -/
noncomputable def prefixResidue {F : Type*} [Field F] (f a : F[X]) (q k : ℕ) : F[X] :=
  (a ^ (q / 2^k)) %ₘ f

/-- Choose the actual multiplier stored for the second product of a bit. -/
noncomputable def bitFactor {F : Type*} [Semiring F] (a : F[X]) (q k : ℕ) : F[X] :=
  if bitAt q k = 0 then 1 else a

theorem prefix_exponent_step (q k : ℕ) :
    q / 2^k = 2*(q / 2^(k+1)) + bitAt q k := by
  rw [bitAt, pow_succ, ← Nat.div_div_eq_div_mul]
  exact (Nat.mod_add_div (q / 2^k) 2).symm.trans (Nat.add_comm _ _)

private theorem select_digit {F : Type*} [Semiring F] (a : F[X]) (q k : ℕ) :
    bitFactor a q k = a ^ bitAt q k := by
  have h : bitAt q k < 2 := Nat.mod_lt _ (by decide)
  rcases show bitAt q k = 0 ∨ bitAt q k = 1 from by omega with e | e
  · rw [bitFactor,e,if_pos rfl,pow_zero]
  · rw [bitFactor,e,if_neg (by decide),pow_one]

theorem mask_half (k : ℕ) : (2 : ℕ) ^ (k+1) / 2 = 2^k := by
  rw [pow_succ, Nat.mul_div_cancel _ (by decide : 0 < (2:ℕ))]

private theorem mk_reduced {F : Type*} [Field F] (f p : F[X]) :
    AdjoinRoot.mk f (p %ₘ f) = AdjoinRoot.mk f p :=
  AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub _ _)

/-- The same pair of physical products handles either binary digit by
selecting the base or the unit polynomial. -/
theorem prefix_residue_step {F : Type*} [Field F] (f a : F[X]) (hf : f.Monic)
    (q k : ℕ) :
    (prefixResidue f a q (k+1) * prefixResidue f a q (k+1) *
      bitFactor a q k) %ₘ f = prefixResidue f a q k := by
  unfold prefixResidue
  apply modByMonic_eq_of_dvd_sub hf
  apply AdjoinRoot.mk_eq_mk.mp
  simp only [map_mul, mk_reduced, select_digit]
  rw [← map_mul, ← map_mul, ← pow_add, ← pow_add]
  congr 2
  have h := prefix_exponent_step q k
  omega

theorem prefix_residue_natDegree {F : Type*} [Field F] (f a : F[X])
    (hf : f.Monic) (hd : 0 < f.natDegree) (q k : ℕ) :
    (prefixResidue f a q k).natDegree < f.natDegree := by
  apply natDegree_modByMonic_lt _ hf
  exact fun e => by simp [e] at hd

/-- A trace advancing from the highest remaining place to bit zero. -/
noncomputable def runPrefixes {F : Type*} [Field F] (f a : F[X]) (q : ℕ) :
    ℕ → F[X] → F[X]
  | 0, x => x
  | k+1, x => runPrefixes f a q k ((x*x*bitFactor a q k) %ₘ f)

theorem run_prefixes_from_prefix {F : Type*} [Field F] (f a : F[X])
    (hf : f.Monic) (q k : ℕ) :
    runPrefixes f a q k (prefixResidue f a q k) = (a^q) %ₘ f := by
  induction k with
  | zero => simp [runPrefixes, prefixResidue]
  | succ k ih =>
    rw [runPrefixes,prefix_residue_step f a hf q k,ih]

theorem prefix_at_size {F : Type*} [Field F] (f a : F[X]) (q : ℕ) :
    prefixResidue f a q (Nat.size q) = 1 %ₘ f := by
  have h : q < 2^(Nat.size q) := Nat.lt_size_self q
  simp [prefixResidue, Nat.div_eq_of_lt h]

theorem run_prefixes_correct {F : Type*} [Field F] (f a : F[X])
    (hf : f.Monic) (hd : 0 < f.natDegree) (q : ℕ) :
    runPrefixes f a q (Nat.size q) 1 = (a^q) %ₘ f := by
  have hdeg : (1 : F[X]).degree < f.degree := by
    rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hf.ne_zero]
    exact_mod_cast hd
  have hOne : 1 %ₘ f = 1 := (modByMonic_eq_self_iff hf).mpr hdeg
  rw [← hOne, ← prefix_at_size f a q]
  exact run_prefixes_from_prefix f a hf q (Nat.size q)

end ANTLocal.Ch20.FrobeniusMachine.PowerControl
end
@[expose] public section
namespace ANTLocal.Ch20.FrobeniusMachine

open ANTLocal.Computation.FieldRAM Polynomial

/-- The exponent, mask and bank addresses occupy natural registers from
index 14 upward. Arithmetic kernels can use the lower registers freely. -/
def PreservesHigh {F : Type*} (s t : State F) : Prop :=
  ∀ r, 14 ≤ r → t.naturals r = s.naturals r

private theorem PreservesHigh.trans {F : Type*} {s t u : State F}
    (h : PreservesHigh s t) (h' : PreservesHigh t u) : PreservesHigh s u :=
  fun r hr => (h' r hr).trans (h r hr)

private theorem outer_header_high {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time entry m n A B C T i : ℕ)
    (hfetch : ∀ k, k < 18 → code[entry + k]? = (schoolbookMulCode entry)[k]?)
    (h : MulReady (run code input time) entry m n A B C T i) (hi : i < m) :
    PreservesHigh (run code input time) (run code input (time+5)) := by
  rcases h with ⟨hp, hs, hm, hn, hir, ha, hb, hc, ht⟩
  have e0 := hfetch 0 (by decide)
  have e1 := hfetch 1 (by decide)
  have e2 := hfetch 2 (by decide)
  have e3 := hfetch 3 (by decide)
  have e4 := hfetch 4 (by decide)
  simp only [schoolbookMulCode, List.cons_append, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Nat.add_zero] at e0 e1 e2 e3 e4
  intro reg hreg
  simp only [show time+5 = (((((time+1)+1)+1)+1)+1) by omega, run]
  simp [step,nextNat,e0,e1,e2,e3,e4,hp,hs,hm,hir,hi,Nat.add_assoc, Function.update_of_ne (show reg ≠ 1 by omega), Function.update_of_ne (show reg ≠ 2 by omega), Function.update_of_ne (show reg ≠ 3 by omega), Function.update_of_ne (show reg ≠ 6 by omega)]

private theorem outer_next_high {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time entry m n A B C T i : ℕ)
    (hfetch : ∀ k, k < 18 → code[entry + k]? = (schoolbookMulCode entry)[k]?)
    (h : MulReady (run code input time) (entry+16) m n A B C T i)
    (inc : (run code input time).naturals 7 = 1) :
    PreservesHigh (run code input time) (run code input (time+2)) := by
  rcases h with ⟨hp, hs, hm, hn, hir, ha, hb, hc, ht⟩
  have e16 : code[entry+16]? = some (.natAdd 4 4 7) := by
    rw [hfetch 16 (by decide)]
    rfl
  have e17 : code[entry+17]? = some (.jump entry) := by
    rw [hfetch 17 (by decide)]
    rfl
  intro reg hreg
  simp only [show time+2 = (time+1)+1 by omega, run]
  simp [step,hs,hp,e16,e17,nextNat,hir,inc,Nat.add_assoc, Function.update_of_ne (show reg ≠ 4 by omega)]

private theorem reduction_start_high {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time entry d B U w T S : ℕ)
    (hfetch : ∀ k, k < 20 → code[entry+k]? = (monicReductionCode entry)[k]?)
    (h : ReduceRegisters (run code input time) d B U w T S)
    (p : (run code input time).pc = entry) (r : (run code input time).status = .running) :
    PreservesHigh (run code input time) (run code input (time+3)) := by
  have e0 := hfetch 0 (by decide)
  have e1 := hfetch 1 (by decide)
  have e2 := hfetch 2 (by decide)
  simp only [monicReductionCode,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Nat.add_zero] at e0 e1 e2
  rcases h with ⟨a,b,c,f,e,v⟩
  intro reg hreg
  simp only [run]
  simp [step,p,r,e0,e1,e2,nextNat,Nat.add_assoc, Function.update_of_ne (show reg ≠ 4 by omega), Function.update_of_ne (show reg ≠ 6 by omega), Function.update_of_ne (show reg ≠ 7 by omega)]

private theorem reduction_header_high {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time entry d B U w T S j cap : ℕ)
    (hfetch : ∀ k, k < 20 → code[entry+k]? = (monicReductionCode entry)[k]?)
    (h : ReduceReady (run code input time) entry d B U w T S (j+1))
    (sp : (run code input time).fieldSpace ≤ cap)
    (hcap : U+j+d+1 ≤ cap) (tcap : T+1 ≤ cap) :
    PreservesHigh (run code input time) (run code input (time+9)) := by
  rcases h with ⟨⟨a,b,c,f,e,v⟩,p,r,h0,h1,hj⟩
  have e3 : code[entry+3]? = some (.branchNatEq 4 6 (entry+20) (entry+4)) := by rw [hfetch 3 (by decide)]; rfl
  have e4 : code[entry+4]? = some (.natSub 4 4 7) := by rw [hfetch 4 (by decide)]; rfl
  have e5 : code[entry+5]? = some (.natAdd 1 4 8) := by rw [hfetch 5 (by decide)]; rfl
  have e6 : code[entry+6]? = some (.natAdd 1 1 10) := by rw [hfetch 6 (by decide)]; rfl
  have e7 : code[entry+7]? = some (.fieldMove 5 1) := by rw [hfetch 7 (by decide)]; rfl
  have e8 : code[entry+8]? = some (.fieldConst 1 0) := by rw [hfetch 8 (by decide)]; rfl
  have e9 : code[entry+9]? = some (.natAdd 2 4 10) := by rw [hfetch 9 (by decide)]; rfl
  have e10 : code[entry+10]? = some (.natAdd 3 9 6) := by rw [hfetch 10 (by decide)]; rfl
  have e11 : code[entry+11]? = some (.natConst 0 0) := by rw [hfetch 11 (by decide)]; rfl
  intro reg hreg
  simp only [run]
  simp [step,p,r,e3,e4,e5,e6,e7,e8,e9,e10,e11,nextNat,nextField,touch,Nat.add_assoc,h0,h1,hj, Function.update_of_ne (show reg ≠ 0 by omega), Function.update_of_ne (show reg ≠ 1 by omega), Function.update_of_ne (show reg ≠ 2 by omega), Function.update_of_ne (show reg ≠ 3 by omega), Function.update_of_ne (show reg ≠ 4 by omega)]

private theorem reduction_cell_high {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time entry d B U w T S j k cap : ℕ)
    (hfetch : ∀ u, u < 20 → code[entry+u]? = (monicReductionCode entry)[u]?)
    (h : InnerReady (run code input time) entry d B U w T S j k) (hk : k<d)
    (sp : (run code input time).fieldSpace ≤ cap)
    (lcap : U+j+k+1 ≤ cap) (rcap : B+k+1 ≤ cap) (scap : S+1 ≤ cap) (tcap : T+1 ≤ cap)
    (away : U+j+k ≠ S) :
    PreservesHigh (run code input time) (run code input (time+7)) := by
  rcases h with ⟨⟨a,b,c,f,e,v⟩,p,r,h0,h1,hj,hi,hl,hr⟩
  have e12 : code[entry+12]? = some (.branchNatLt 0 8 (entry+13) (entry+19)) := by rw [hfetch 12 (by decide)]; rfl
  have e13 : code[entry+13]? = some (.fieldMul 12 5 3) := by rw [hfetch 13 (by decide)]; rfl
  have e14 : code[entry+14]? = some (.fieldSub 2 2 12) := by rw [hfetch 14 (by decide)]; rfl
  have e15 : code[entry+15]? = some (.natAdd 2 2 7) := by rw [hfetch 15 (by decide)]; rfl
  have e16 : code[entry+16]? = some (.natAdd 3 3 7) := by rw [hfetch 16 (by decide)]; rfl
  have e17 : code[entry+17]? = some (.natAdd 0 0 7) := by rw [hfetch 17 (by decide)]; rfl
  have e18 : code[entry+18]? = some (.jump (entry+12)) := by rw [hfetch 18 (by decide)]; rfl
  intro reg hreg
  simp only [run]
  simp [step,p,r,e12,e13,e14,e15,e16,e17,e18,nextNat,nextField,touch,a,hi,hk,Nat.add_assoc, Function.update_of_ne (show reg ≠ 0 by omega), Function.update_of_ne (show reg ≠ 2 by omega), Function.update_of_ne (show reg ≠ 3 by omega)]

private theorem reduction_leave_inner_high {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time entry d B U w T S j : ℕ)
    (hfetch : ∀ u, u < 20 → code[entry+u]? = (monicReductionCode entry)[u]?)
    (h : InnerReady (run code input time) entry d B U w T S j d) :
    PreservesHigh (run code input time) (run code input (time+2)) := by
  rcases h with ⟨regs,p,r,h0,h1,hj,hi,_,_⟩
  have e12 : code[entry+12]? = some (.branchNatLt 0 8 (entry+13) (entry+19)) := by rw [hfetch 12 (by decide)]; rfl
  have e19 : code[entry+19]? = some (.jump (entry+3)) := by rw [hfetch 19 (by decide)]; rfl
  have hd := regs.d
  intro reg hreg
  simp only [run]
  simp [step,p,r,e12,e19,hd,hi]

private theorem reduction_exit_high {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time entry d B U w T S : ℕ)
    (hfetch : ∀ u, u < 20 → code[entry+u]? = (monicReductionCode entry)[u]?)
    (h : ReduceReady (run code input time) entry d B U w T S 0) :
    PreservesHigh (run code input time) (run code input (time+1)) := by
  rcases h with ⟨regs,p,r,h0,_,hj⟩
  have e3 : code[entry+3]? = some (.branchNatEq 4 6 (entry+20) (entry+4)) := by rw [hfetch 3 (by decide)]; rfl
  intro reg hreg
  simp only [run]
  simp [step,p,r,e3,h0,hj]

private theorem prepare_reduction_high {F : Type*} [Field F]
    (code : Program) (input : Input F) (time entry d C T : ℕ)
    (hfetch : ∀ j,j<43 → code[entry+j]?=(modularProductCode entry)[j]?)
    (pc : (run code input time).pc=entry+18)
    (status : (run code input time).status=.running)
    (d8 : (run code input time).naturals 8=d)
    (d0 : (run code input time).naturals 0=d)
    (C11 : (run code input time).naturals 11=C)
    (T5 : (run code input time).naturals 5=T) :
    PreservesHigh (run code input time) (run code input (time+5)) := by
  have e18 : code[entry+18]?=some (.natConst 9 0) := by rw [hfetch 18 (by decide)]; exact modularProductCode_get_middle entry 0 (by decide)
  have e19 : code[entry+19]?=some (.natAdd 10 11 9) := by rw [hfetch 19 (by decide)]; exact modularProductCode_get_middle entry 1 (by decide)
  have e20 : code[entry+20]?=some (.natAdd 11 8 0) := by rw [hfetch 20 (by decide)]; exact modularProductCode_get_middle entry 2 (by decide)
  have e21 : code[entry+21]?=some (.natConst 13 1) := by rw [hfetch 21 (by decide)]; exact modularProductCode_get_middle entry 3 (by decide)
  have e22 : code[entry+22]?=some (.natAdd 12 5 13) := by rw [hfetch 22 (by decide)]; exact modularProductCode_get_middle entry 4 (by decide)
  intro reg hreg
  simp only [run]
  simp [step,pc,status,e18,e19,e20,e21,e22,nextNat,d0,d8,C11,T5,Nat.add_assoc,two_mul, Function.update_of_ne (show reg ≠ 9 by omega), Function.update_of_ne (show reg ≠ 10 by omega), Function.update_of_ne (show reg ≠ 11 by omega), Function.update_of_ne (show reg ≠ 12 by omega), Function.update_of_ne (show reg ≠ 13 by omega)]

private theorem prepare_bit_one_high {F : Type*} [Field F]
    (code : Program) (input : Input F) (time entry d C T : ℕ)
    (fetch : ∀ j<92, code[entry+j]?=(bitOneCode entry)[j]?)
    (pc : (run code input time).pc=entry+43)
    (running : (run code input time).status=.running)
    (d8 : (run code input time).naturals 8=d)
    (C10 : (run code input time).naturals 10=C)
    (w11 : (run code input time).naturals 11=2*d)
    (T5 : (run code input time).naturals 5=T) :
    PreservesHigh (run code input time) (run code input (time+6)) := by
  have e43 : code[entry+43]?=some (.natConst 13 0) := by
    rw [fetch 43 (by decide)]; exact fetch_bit_middle entry 0 (by decide)
  have e44 : code[entry+44]?=some (.natAdd 9 10 13) := by
    rw [fetch 44 (by decide)]; exact fetch_bit_middle entry 1 (by decide)
  have e45 : code[entry+45]?=some (.natSub 10 10 8) := by
    rw [fetch 45 (by decide)]; exact fetch_bit_middle entry 2 (by decide)
  have e46 : code[entry+46]?=some (.natAdd 11 9 11) := by
    rw [fetch 46 (by decide)]; exact fetch_bit_middle entry 3 (by decide)
  have e47 : code[entry+47]?=some (.natAdd 0 8 13) := by
    rw [fetch 47 (by decide)]; exact fetch_bit_middle entry 4 (by decide)
  have e48 : code[entry+48]?=some (.natConst 4 0) := by
    rw [fetch 48 (by decide)]; exact fetch_bit_middle entry 5 (by decide)
  intro reg hreg
  simp only [run]
  simp [step,pc,running,e43,e44,e45,e46,e47,e48,nextNat,d8,C10,w11,T5,Nat.add_assoc, Function.update_of_ne (show reg ≠ 0 by omega), Function.update_of_ne (show reg ≠ 4 by omega), Function.update_of_ne (show reg ≠ 9 by omega), Function.update_of_ne (show reg ≠ 10 by omega), Function.update_of_ne (show reg ≠ 11 by omega), Function.update_of_ne (show reg ≠ 13 by omega)]
set_option maxHeartbeats 900000 in
-- The register projection reuses the exact traces of the inner row.
private theorem schoolbookMul_high {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time entry m n A B C T : ℕ)
    (hfetch : ∀ k < 18, code[entry+k]? = (schoolbookMulCode entry)[k]?)
    (h : MulReady (run code input time) entry m n A B C T 0)
    (ha : A+m ≤ C) (hb : B+n ≤ C) (ht : C+m+n ≤ T) :
    PreservesHigh (run code input time) (run code input (time+m*(12+7*n)+1)) := by
  have iter (i : ℕ) (hi : i ≤ m) :
      PreservesHigh (run code input time) (run code input (time+i*(12+7*n))) := by
    induction i with
    | zero => simp [PreservesHigh]
    | succ i ih =>
      let t := time+i*(12+7*n)
      have rd := (outer_loop code input time entry m n A B C T hfetch h ha hb ht i (by omega)).ready
      have cap : i < m := by omega
      obtain ⟨p,st,_,_,_,h0,h1,h2,h3,h4,h5,h8,h9,h10,h11⟩ :=
        outer_header code input t entry m n A B C T i hfetch rd cap
      have rowFetch (k : ℕ) (hk : k < 11) :
          code[(entry+5)+k]? = (schoolbookRowCode (entry+5))[k]? := by
        rw [Nat.add_assoc,hfetch (5+k) (by omega)]
        unfold schoolbookMulCode
        simp only [List.cons_append, show 5+k = Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ k)))) by omega,
          List.getElem?_cons_succ]
        apply List.getElem?_append_left
        simpa [schoolbookRowCode] using hk
      have before := outer_header_high code input t entry m n A B C T i hfetch rd cap
      generalize hrTime : t+5 = rowTime at p st h0 h1 h2 h3 h4 h5 h8 h9 h10 h11 before
      let u := rowTime+(5+7*n)
      have row := schoolbookRow_correct code input rowTime (entry+5) n A B C i T
        (run code input rowTime) rfl rowFetch p st ⟨h0,h1,h2,h3,h4,h5⟩
        (by omega) (fun j hj => by omega) (fun j hj => by omega)
        (fun j hj k hk => by omega) (fun j hj => by omega)
      obtain ⟨rp,rs,_,_,_,_,_,_,_,_,r7,regs⟩ := row
      have rReady : MulReady (run code input u) (entry+16) m n A B C T i :=
        ⟨rp,rs,(regs 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h8,
          (regs 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h0,
          (regs 4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h4,
          (regs 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h9,
          (regs 10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h10,
          (regs 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h11,
          (regs 5 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h5⟩
      have rFrame : PreservesHigh (run code input rowTime) (run code input u) := by
        intro reg hr
        exact regs reg (by omega) (by omega) (by omega) (by omega) (by omega)
      have after := outer_next_high code input u entry m n A B C T i hfetch rReady r7
      have tEq : time+(i+1)*(12+7*n) = u+2 := by
        rw [show u = rowTime+(5+7*n) from rfl, ← hrTime]
        simp [t,Nat.add_mul,Nat.add_assoc]
        omega
      rw [tEq]
      exact ((ih (by omega)).trans before).trans (rFrame.trans after)
  have ready := (outer_loop code input time entry m n A B C T hfetch h ha hb ht m le_rfl).ready
  obtain ⟨_,_,_,_,_,regs⟩ := outer_exit code input (time+m*(12+7*n)) entry m n A B C T hfetch ready
  intro reg hr
  rw [regs]
  exact iter m le_rfl reg hr

private theorem reduction_inner_high {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time entry d B U w T S j cap : ℕ)
    (hfetch : ∀ u < 20, code[entry+u]? = (monicReductionCode entry)[u]?)
    (h : InnerReady (run code input time) entry d B U w T S j 0)
    (sp : (run code input time).fieldSpace ≤ cap)
    (hB : B+d+1≤U) (hw : j+d<w) (hT : U+w≤T) (hS : U+w≤S) (sep : T≠S)
    (tcap : T+1≤cap) (scap : S+1≤cap)
    (k : ℕ) (hk : k ≤ d) :
    PreservesHigh (run code input time) (run code input (time+7*k)) := by
  induction k with
  | zero => simp [PreservesHigh]
  | succ k ih =>
    let t := time+7*k
    have ri := reduction_inner code input time entry d B U w T S j cap hfetch h sp
      hB hw hT hS sep tcap scap k (by omega)
    have zz := reduction_cell_high code input t entry d B U w T S j k cap hfetch ri.ready (by omega)
      ri.space (by omega) (by omega) scap tcap (by omega)
    have tEq : time+7*(k+1) = t+7 := by simp [t,Nat.mul_add,Nat.add_assoc]
    rw [tEq]
    exact (ih (by omega)).trans zz

private theorem reduction_round_high {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time entry d B U w T S j cap : ℕ)
    (hfetch : ∀ u < 20, code[entry+u]? = (monicReductionCode entry)[u]?)
    (h : ReduceReady (run code input time) entry d B U w T S (j+1))
    (space : (run code input time).fieldSpace ≤ cap)
    (hB : B+d+1≤U) (hw : j+d<w) (hT : U+w≤T) (hS : U+w≤S) (sep : T≠S)
    (tcap : T+1≤cap) (scap : S+1≤cap) :
    PreservesHigh (run code input time) (run code input (time+(11+7*d))) := by
  have hc : U+j+d+1≤cap := by omega
  obtain ⟨ready,_,space',_⟩ :=
    reduction_header code input time entry d B U w T S j cap hfetch h space hc tcap
  have header := reduction_header_high code input time entry d B U w T S j cap hfetch h space hc tcap
  generalize ht : time+9=t at ready space' header
  let u := t+7*d
  have mid := reduction_inner_high code input t entry d B U w T S j cap
    hfetch ready space' hB hw hT hS sep tcap scap d le_rfl
  have inner := reduction_inner code input t entry d B U w T S j cap
    hfetch ready space' hB hw hT hS sep tcap scap d le_rfl
  have finish := reduction_leave_inner_high code input u entry d B U w T S j hfetch inner.ready
  have tEq : time+(11+7*d)=u+2 := by dsimp [u]; omega
  rw [tEq]
  exact header.trans (mid.trans finish)

private theorem reduction_cycles_high {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time entry d B U w T S cap : ℕ)
    (hfetch : ∀ u < 20, code[entry+u]? = (monicReductionCode entry)[u]?)
    (hB : B+d+1≤U) (hT : U+w≤T) (hS : U+w≤S) (sep : T≠S)
    (tcap : T+1≤cap) (scap : S+1≤cap)
    (j : ℕ) (h : ReduceReady (run code input time) entry d B U w T S j)
    (space : (run code input time).fieldSpace ≤ cap) (hj : j+d≤w) :
    let z := run code input (time+j*(11+7*d))
    ReduceReady z entry d B U w T S 0 ∧
      PreservesHigh (run code input time) z := by
  induction j generalizing time with
  | zero => simpa [PreservesHigh] using h
  | succ j ih =>
    let t := time+(11+7*d)
    have small : j+d<w := by omega
    obtain ⟨ready,_,space',_,_,_⟩ := reduction_round code input time entry d B U w T S j cap
      hfetch h space hB small hT hS sep tcap scap
    have phase := reduction_round_high code input time entry d B U w T S j cap
      hfetch h space hB small hT hS sep tcap scap
    obtain ⟨r,hi⟩ := ih t ready space' (by omega)
    have eq : time+(j+1)*(11+7*d)=t+j*(11+7*d) := by
      dsimp [t]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_comm (j*(11+7*d)), ← Nat.add_assoc]
    rw [eq]
    exact ⟨r,phase.trans hi⟩

private theorem monicReduction_high {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time entry d B U w T S : ℕ)
    (hfetch : ∀ u < 20, code[entry+u]? = (monicReductionCode entry)[u]?)
    (p : (run code input time).pc = entry)
    (r : (run code input time).status = .running)
    (regs : ReduceRegisters (run code input time) d B U w T S)
    (dw : d ≤ w) (hB : B+d+1≤U) (hT : U+w≤T) (hS : U+w≤S) (sep : T≠S) :
    PreservesHigh (run code input time) (run code input (time+3+(w-d)*(11+7*d)+1)) := by
  let cap := max (run code input time).fieldSpace (max (T+1) (S+1))
  obtain ⟨ready,_,_,sp⟩ := reduction_start code input time entry d B U w T S hfetch regs p r
  have beginFrame := reduction_start_high code input time entry d B U w T S hfetch regs p r
  have sp' : (run code input (time+3)).fieldSpace ≤ cap := by
    rw [sp]
    exact le_max_left _ _
  generalize ht : time+3=t at ready sp' beginFrame
  obtain ⟨tail,body⟩ := reduction_cycles_high code input t entry d B U w T S cap
    hfetch hB hT hS sep ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) (w-d) ready sp' (by omega)
  have finish := reduction_exit_high code input (t+(w-d)*(11+7*d)) entry d B U w T S hfetch tail
  exact beginFrame.trans (body.trans finish)

set_option maxHeartbeats 1500000 in
-- The two exact subroutine traces are checked at symbolic intermediate times.
/-- The modular product leaves all high natural registers intact. This allows a
caller to keep its exponent and loop mask outside the arithmetic registers. -/
theorem modularProduct_preservesHigh {F : Type*} [Field F]
    (code : Program) (input : Input F) (time entry d A B C T : ℕ)
    (hfetch : ∀ j<43, code[entry+j]?=(modularProductCode entry)[j]?)
    (pc : (run code input time).pc=entry) (running : (run code input time).status=.running)
    (d8 : (run code input time).naturals 8=d) (d0 : (run code input time).naturals 0=d)
    (r4 : (run code input time).naturals 4=0)
    (A9 : (run code input time).naturals 9=A) (B10 : (run code input time).naturals 10=B)
    (C11 : (run code input time).naturals 11=C) (T5 : (run code input time).naturals 5=T)
    (ha : A+d≤C) (hb : B+d≤C) (hc : d+1≤C) (ht : C+2*d≤T) :
    PreservesHigh (run code input time)
      (run code input (time+d*(12+7*d)+1+5+3+d*(11+7*d)+1)) := by
  have mfet (j : ℕ) (hj : j<18) : code[entry+j]?=(schoolbookMulCode entry)[j]? := by
    rw [hfetch j (by omega)]
    unfold modularProductCode
    have h : (schoolbookMulCode entry ++ mulReductionRegisters).length = 23 := by
      simp [schoolbookMulCode_length, mulReductionRegisters]
    rw [List.getElem?_append_left (by omega : j < (schoolbookMulCode entry ++ mulReductionRegisters).length)]
    exact List.getElem?_append_left (by simpa [schoolbookMulCode_length] using hj : j < (schoolbookMulCode entry).length)
  have rfet (j : ℕ) (hj : j<20) :
      code[(entry+23)+j]?=(monicReductionCode (entry+23))[j]? := by
    rw [Nat.add_assoc,hfetch (23+j) (by omega)]
    unfold modularProductCode
    have h : (schoolbookMulCode entry ++ mulReductionRegisters).length = 23 := by
      simp [schoolbookMulCode_length, mulReductionRegisters]
    rw [List.getElem?_append_right (by omega : (schoolbookMulCode entry ++ mulReductionRegisters).length ≤ 23+j),
      h, Nat.add_sub_cancel_left]
  let t := time+d*(12+7*d)+1
  have ht' : C+d+d≤T := by omega
  have first := schoolbookMul_high code input time entry d d A B C T mfet
    ⟨pc,running,d8,d0,r4,A9,B10,C11,T5⟩ ha hb ht'
  obtain ⟨p,s,_,_,_,_,v8,v0,_,_,_,v11,v5⟩ :=
    schoolbookMul_correct code input time entry d d A B C T mfet pc running d8 d0 r4
      A9 B10 C11 T5 ha hb ht'
  have prep := prepare_reduction_high code input t entry d C T hfetch p s v8 v0 v11 v5
  obtain ⟨rp,rs,_,_,_,rd,r9,r10,r11,r5,r12⟩ :=
    prepare_reduction code input t entry d C T hfetch p s v8 v0 v11 v5
  generalize hTime : t+5 = u at prep rp rs rd r9 r10 r11 r5 r12
  have finish := monicReduction_high code input u (entry+23) d 0 C (2*d) T (T+1)
    rfet rp rs ⟨rd,r9,r10,r11,r5,r12⟩ (by omega) (by simpa only [Nat.zero_add] using hc)
    ht (ht.trans (Nat.le_succ T)) (by omega)
  have hsub : 2*d-d=d := by omega
  rw [hsub] at finish
  exact first.trans (prep.trans finish)
set_option maxHeartbeats 2000000 in
-- Abstract the intermediate states before composing the two verified traces.
/-- The set-bit operation also preserves the caller's high natural registers,
the modulus, and all field cells outside the two work banks and scratch. -/
theorem bitOne_framed_correct {F : Type*} [Field F]
    (code : Program) (input : Input F) (time entry d A C T : ℕ) (a b f : F[X])
    (fetch : ∀ j<92, code[entry+j]?=(bitOneCode entry)[j]?)
    (pc : (run code input time).pc=entry) (running : (run code input time).status=.running)
    (r8 : (run code input time).naturals 8=d) (r0 : (run code input time).naturals 0=d)
    (r4 : (run code input time).naturals 4=0)
    (r9 : (run code input time).naturals 9=A) (r10 : (run code input time).naturals 10=A)
    (r11 : (run code input time).naturals 11=C) (r5 : (run code input time).naturals 5=T)
    (ha : A+d≤C) (hc : d+1≤C) (ht : C+4*d≤T)
    (wa : a.natDegree<d) (wb : b.natDegree<d) (mf : f.Monic) (wf : f.natDegree=d)
    (ac : ∀ k<d, (run code input time).fields (A+k)=a.coeff k)
    (bc : ∀ k<d, (run code input time).fields (C-d+k)=b.coeff k)
    (fc : ∀ k<d, (run code input time).fields k=f.coeff k)
    (zc : ∀ k<4*d, (run code input time).fields (C+k)=0) :
    let s := run code input time
    let m := time+d*(12+7*d)+1+5+3+d*(11+7*d)+1
    let z := run code input (m+6+d*(12+7*d)+1+5+3+d*(11+7*d)+1)
    z.pc=entry+92 ∧ z.status=.running ∧ z.fieldOps=s.fieldOps+8*d*d ∧
      z.fieldSpace≤max s.fieldSpace (T+2) ∧
      (∀ k<2*d, z.fields (C+2*d+k)=((a*a*b) %ₘ f).coeff k) ∧
      PreservesHigh s z ∧
      (∀ x, x≠T → x≠T+1 → (x<C ∨ C+4*d≤x) → z.fields x=s.fields x) ∧
      (∀ k<2*d, z.fields (C+k)=((a*a) %ₘ f).coeff k) := by
  have len (p : ℕ) : (modularProductCode p ++ prepareBitOneCode).length=49 := by
    simp [powerProduct_length,prepareBitOneCode]
  have f1 (j : ℕ) (hj : j<43) : code[entry+j]?=(modularProductCode entry)[j]? := by
    rw [fetch j (by omega)]
    unfold bitOneCode
    rw [List.getElem?_append_left (by simpa only [len] using (show j<49 by omega) :
      j < (modularProductCode entry ++ prepareBitOneCode).length)]
    rw [List.getElem?_append_left (by simpa only [powerProduct_length] using hj :
      j < (modularProductCode entry).length)]
  have f2 (j : ℕ) (hj : j<43) :
      code[entry+49+j]?=(modularProductCode (entry+49))[j]? := by
    rw [Nat.add_assoc,fetch (49+j) (by omega)]
    unfold bitOneCode
    rw [List.getElem?_append_right (by simp only [len]; omega :
      (modularProductCode entry ++ prepareBitOneCode).length ≤ 49+j),
      len,Nat.add_sub_cancel_left]
  obtain ⟨p1,s1,o1,cap1,out1,frame1,reg1⟩ := modularProduct_correct code input time entry d A A C T a a f
    f1 pc running r8 r0 r4 r9 r10 r11 r5 ha ha hc (by omega) wa wa mf wf ac ac fc
    (fun k hk => zc k (by omega))
  have nf1 := modularProduct_preservesHigh code input time entry d A A C T
    f1 pc running r8 r0 r4 r9 r10 r11 r5 ha ha hc (by omega)
  dsimp only at reg1 ⊢
  generalize hs : time+d*(12+7*d)+1+5+3+d*(11+7*d)+1 = sq at p1 s1 o1 cap1 out1 frame1 reg1 nf1
  obtain ⟨h8,_,h10,h11,h5,_⟩ := reg1
  obtain ⟨p2,s2,fields,o2,cap2,j8,j0,j4,j9,j10,j11,j5⟩ :=
    prepare_bit_one code input sq entry d C T fetch p1 s1 h8 h10 h11 h5
  have nf2 := prepare_bit_one_high code input sq entry d C T fetch p1 s1 h8 h10 h11 h5
  generalize hm : sq+6=mid at nf2 p2 s2 fields o2 cap2 j8 j0 j4 j9 j10 j11 j5
  have q : f≠1 := by
    intro eq
    have h : f.natDegree=0 := by simp [eq]
    omega
  have wSq : ((a*a) %ₘ f).natDegree<d := wf ▸ natDegree_modByMonic_lt (a*a) mf q
  have cSq (k : ℕ) (hk : k<d) : (run code input mid).fields (C+k)=((a*a) %ₘ f).coeff k := by
    rw [fields]
    exact out1 k (by omega)
  have cBase (k : ℕ) (hk : k<d) : (run code input mid).fields (C-d+k)=b.coeff k := by
    rw [fields,frame1 _ (by omega) (by omega) (Or.inl (by omega))]
    exact bc k hk
  have cMod (k : ℕ) (hk : k<d) : (run code input mid).fields k=f.coeff k := by
    rw [fields,frame1 _ (by omega) (by omega) (Or.inl (by omega))]
    exact fc k hk
  have cZero (k : ℕ) (hk : k<2*d) : (run code input mid).fields (C+2*d+k)=0 := by
    rw [fields,frame1 _ (by omega) (by omega) (Or.inr (by omega))]
    simpa only [Nat.add_assoc] using zc (2*d+k) (by omega)
  obtain ⟨p3,s3,o3,cap3,out3,frame3,_⟩ := modularProduct_correct code input mid (entry+49) d
    C (C-d) (C+2*d) T ((a*a) %ₘ f) b f f2 p2 s2 j8 j0 j4 j9 j10 j11 j5
    (by omega) (by omega) (by omega) (by omega) wSq wb mf wf cSq cBase cMod cZero
  have nf3 := modularProduct_preservesHigh code input mid (entry+49) d C (C-d) (C+2*d) T
    f2 p2 s2 j8 j0 j4 j9 j10 j11 j5 (by omega) (by omega) (by omega) (by omega)
  have outEq : (((a*a) %ₘ f)*b) %ₘ f = (a*a*b) %ₘ f := by
    apply modByMonic_eq_of_dvd_sub mf
    rw [← sub_mul]
    exact dvd_mul_of_dvd_left (dvd_modByMonic_sub _ _) _
  refine ⟨by simpa only [Nat.add_assoc,Nat.reduceAdd] using p3,s3,?_,?_,?_,nf1.trans (nf2.trans nf3),?_,?_⟩
  · rw [o3,o2,o1]
    ring
  · apply cap3.trans
    rw [cap2]
    exact max_le cap1 (le_max_right _ _)
  · intro k hk
    rw [out3 k hk,outEq]
  · intro x hT hS hx
    rw [frame3 x hT hS (by omega),fields,frame1 x hT hS (by omega)]
  · intro k hk
    rw [frame3 _ (by omega) (by omega) (Or.inl (by omega)),fields,out1 k hk]
end ANTLocal.Ch20.FrobeniusMachine
end
@[expose] public section
namespace ANTLocal.Ch20.FrobeniusMachine

open ANTLocal.Computation.FieldRAM

/-- Parallel coefficient-bank update: copy one bank and clear two disjoint
work banks. The source may be the second cleared bank. Copy precedes clear
at every offset. Input registers 8–12 hold width and the four bases. -/
def moveBanksCode (entry : ℕ) : Program :=
  [.natConst 0 0, .natConst 7 1, .branchNatLt 0 8 (entry + 3) (entry + 12),
   .natAdd 1 9 0, .natAdd 2 10 0, .natAdd 3 11 0, .natAdd 4 12 0,
   .fieldMove 1 2, .fieldConst 3 0, .fieldConst 4 0,
   .natAdd 0 0 7, .jump (entry + 2)]

private structure BankReady {F : Type*} (s : State F)
    (entry d D S X Y k : ℕ) : Prop where
  pc : s.pc = entry + 2
  running : s.status = .running
  width : s.naturals 8 = d
  dst : s.naturals 9 = D
  src : s.naturals 10 = S
  clear1 : s.naturals 11 = X
  clear2 : s.naturals 12 = Y
  index : s.naturals 0 = k
  one : s.naturals 7 = 1

private def KeepNat {F : Type*} (s t : State F) : Prop :=
  ∀ r, 14 ≤ r → t.naturals r = s.naturals r

private def Outside (x B n : ℕ) : Prop := x < B ∨ B + n ≤ x

private theorem outside_last {x B n : ℕ} (h : Outside x B (n+1)) : x ≠ B+n := by
  unfold Outside at h
  omega

private theorem outside_shrink {x B n : ℕ} (h : Outside x B (n+1)) : Outside x B n := by
  unfold Outside at *
  omega

private theorem moveBanks_start {F : Type*} [Ring F] (code : Program) (input : Input F)
    (time entry d D S X Y : ℕ)
    (fetch : ∀ j < 12, code[entry+j]?=(moveBanksCode entry)[j]?)
    (p : (run code input time).pc = entry) (r : (run code input time).status = .running)
    (h8 : (run code input time).naturals 8=d) (h9 : (run code input time).naturals 9=D)
    (h10 : (run code input time).naturals 10=S)
    (h11 : (run code input time).naturals 11=X) (h12 : (run code input time).naturals 12=Y) :
    let s := run code input time
    let z := run code input (time+2)
    BankReady z entry d D S X Y 0 ∧ z.fields=s.fields ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace ∧ KeepNat s z := by
  have e0 : code[entry]?=some (.natConst 0 0) := by simpa [moveBanksCode] using fetch 0 (by decide)
  have e1 : code[entry+1]?=some (.natConst 7 1) := by rw [fetch 1 (by decide)]; rfl
  simp only [run]
  simp [step,p,r,e0,e1,nextNat]
  refine ⟨⟨rfl,rfl,h8,h9,h10,h11,h12,rfl,rfl⟩,?_⟩
  intro reg hreg
  simp [KeepNat,Function.update_of_ne (show reg≠0 by omega),Function.update_of_ne (show reg≠7 by omega)]

set_option maxHeartbeats 1200000 in
-- The trace opens ten instructions but projects only the touched state fields.
private theorem moveBanks_body {F : Type*} [Ring F] (code : Program) (input : Input F)
    (time entry d D S X Y k cap : ℕ)
    (fetch : ∀ j < 12, code[entry+j]?=(moveBanksCode entry)[j]?)
    (ready : BankReady (run code input time) entry d D S X Y k) (hk : k<d)
    (dx : D+d≤X) (xy : X+d≤Y) (sd : S+d≤D ∨ S=Y)
    (bound : Y+d≤cap) (sp : (run code input time).fieldSpace≤cap) :
    let s := run code input time
    let z := run code input (time+10)
    BankReady z entry d D S X Y (k+1) ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace≤cap ∧
      z.fields=Function.update
        (Function.update (Function.update s.fields (D+k) (s.fields (S+k))) (X+k) 0) (Y+k) 0 ∧
      KeepNat s z := by
  rcases ready with ⟨p,r,h8,h9,h10,h11,h12,idx,h7⟩
  have e2 : code[entry+2]?=some (.branchNatLt 0 8 (entry+3) (entry+12)) := by rw [fetch 2 (by decide)]; rfl
  have e3 : code[entry+3]?=some (.natAdd 1 9 0) := by rw [fetch 3 (by decide)]; rfl
  have e4 : code[entry+4]?=some (.natAdd 2 10 0) := by rw [fetch 4 (by decide)]; rfl
  have e5 : code[entry+5]?=some (.natAdd 3 11 0) := by rw [fetch 5 (by decide)]; rfl
  have e6 : code[entry+6]?=some (.natAdd 4 12 0) := by rw [fetch 6 (by decide)]; rfl
  have e7 : code[entry+7]?=some (.fieldMove 1 2) := by rw [fetch 7 (by decide)]; rfl
  have e8 : code[entry+8]?=some (.fieldConst 3 0) := by rw [fetch 8 (by decide)]; rfl
  have e9 : code[entry+9]?=some (.fieldConst 4 0) := by rw [fetch 9 (by decide)]; rfl
  have e10 : code[entry+10]?=some (.natAdd 0 0 7) := by rw [fetch 10 (by decide)]; rfl
  have e11 : code[entry+11]?=some (.jump (entry+2)) := by rw [fetch 11 (by decide)]; rfl
  have dCap : D+(k+1)≤cap := by omega
  have sCap : S+(k+1)≤cap := by omega
  have xCap : X+(k+1)≤cap := by omega
  have yCap : Y+(k+1)≤cap := by omega
  simp only [run]
  simp [step,p,r,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,nextNat,nextField,touch,h8,h9,h10,
    h11,h12,idx,h7,hk,Nat.add_assoc,max_le_iff,dCap,sCap,xCap,yCap,sp]
  refine ⟨⟨rfl,rfl,h8,h9,h10,h11,h12,by simp [idx,h7],h7⟩,?_⟩
  constructor
  · omega
  · intro reg hreg
    simp [Function.update_of_ne (show reg≠0 by omega),
      Function.update_of_ne (show reg≠1 by omega), Function.update_of_ne (show reg≠2 by omega),
      Function.update_of_ne (show reg≠3 by omega), Function.update_of_ne (show reg≠4 by omega)]

private theorem moveBanks_end {F : Type*} [Ring F] (code : Program) (input : Input F)
    (time entry d D S X Y : ℕ)
    (fetch : ∀ j < 12, code[entry+j]?=(moveBanksCode entry)[j]?)
    (ready : BankReady (run code input time) entry d D S X Y d) :
    let s := run code input time
    let z := run code input (time+1)
    z.pc=entry+12 ∧ z.status=.running ∧ z.fields=s.fields ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace ∧ z.naturals=s.naturals := by
  have e2 : code[entry+2]?=some (.branchNatLt 0 8 (entry+3) (entry+12)) := by rw [fetch 2 (by decide)]; rfl
  simp [run,step,e2,ready.pc,ready.running,ready.width,ready.index]

private structure MoveInvariant {F : Type*} [Zero F] (s z : State F)
    (entry d D S X Y cap k : ℕ) : Prop where
  ready : BankReady z entry d D S X Y k
  ops : z.fieldOps = s.fieldOps
  space : z.fieldSpace≤cap
  copied : ∀ i<k, z.fields (D+i)=s.fields (S+i)
  zeroX : ∀ i<k, z.fields (X+i)=0
  zeroY : ∀ i<k, z.fields (Y+i)=0
  frame : ∀ a, Outside a D k → Outside a X k → Outside a Y k → z.fields a=s.fields a
  high : KeepNat s z

private theorem moveBanks_cycles {F : Type*} [Ring F] (code : Program) (input : Input F)
    (time entry d D S X Y cap : ℕ)
    (fetch : ∀ j < 12, code[entry+j]?=(moveBanksCode entry)[j]?)
    (ready : BankReady (run code input time) entry d D S X Y 0)
    (dx : D+d≤X) (xy : X+d≤Y) (sd : S+d≤D ∨ S=Y)
    (bound : Y+d≤cap) (sp : (run code input time).fieldSpace≤cap) (k : ℕ) (hk : k≤d) :
    MoveInvariant (run code input time) (run code input (time+10*k)) entry d D S X Y cap k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact ⟨ready,rfl,sp,by omega,by omega,by omega,fun _ _ _ _ => rfl,fun _ _ => rfl⟩
  | succ k ih =>
    let t := time+10*k
    have h := ih (by omega)
    obtain ⟨ready',op,space,ff,nf⟩ := moveBanks_body code input t entry d D S X Y k cap
      fetch h.ready (by omega) dx xy sd bound h.space
    have timeEq : time+10*(k+1)=t+10 := by dsimp [t]; omega
    rw [timeEq]
    refine ⟨ready',op.trans h.ops,space,?_,?_,?_,?_,fun a ha => (nf a ha).trans (h.high a ha)⟩
    · intro i hi
      rw [ff,Function.update_of_ne (by omega : D+i≠Y+k),
        Function.update_of_ne (by omega : D+i≠X+k)]
      by_cases e : i=k
      · subst i
        rw [Function.update_self]
        apply h.frame <;> unfold Outside <;> omega
      · rw [Function.update_of_ne (by omega : D+i≠D+k)]
        exact h.copied i (by omega)
    · intro i hi
      rw [ff,Function.update_of_ne (by omega : X+i≠Y+k)]
      by_cases e : i=k
      · subst i
        exact Function.update_self _ _ _
      · rw [Function.update_of_ne (by omega : X+i≠X+k),
          Function.update_of_ne (by omega : X+i≠D+k)]
        exact h.zeroX i (by omega)
    · intro i hi
      rw [ff]
      by_cases e : i=k
      · subst i
        exact Function.update_self _ _ _
      · rw [Function.update_of_ne (by omega : Y+i≠Y+k),
          Function.update_of_ne (by omega : Y+i≠X+k),
          Function.update_of_ne (by omega : Y+i≠D+k)]
        exact h.zeroY i (by omega)
    · intro a hd hx hy
      rw [ff,Function.update_of_ne (outside_last hy),Function.update_of_ne (outside_last hx),
        Function.update_of_ne (outside_last hd)]
      exact h.frame a (outside_shrink hd) (outside_shrink hx) (outside_shrink hy)

/-- Copy and clear fixed-width disjoint banks with no charged field operation.
The exact physical trace preserves the high natural registers. -/
theorem moveBanks_correct {F : Type*} [Ring F] (code : Program) (input : Input F)
    (time entry d D S X Y : ℕ)
    (fetch : ∀ j < 12, code[entry+j]?=(moveBanksCode entry)[j]?)
    (p : (run code input time).pc = entry) (r : (run code input time).status = .running)
    (h8 : (run code input time).naturals 8=d) (h9 : (run code input time).naturals 9=D)
    (h10 : (run code input time).naturals 10=S)
    (h11 : (run code input time).naturals 11=X) (h12 : (run code input time).naturals 12=Y)
    (dx : D+d≤X) (xy : X+d≤Y) (sd : S+d≤D ∨ S=Y) :
    let s := run code input time
    let z := run code input (time+2+10*d+1)
    z.pc=entry+12 ∧ z.status=.running ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace≤max s.fieldSpace (Y+d) ∧
      (∀ i<d, z.fields (D+i)=s.fields (S+i)) ∧ (∀ i<d,z.fields (X+i)=0) ∧
      (∀ i<d,z.fields (Y+i)=0) ∧
      (∀ a, (a<D ∨ D+d≤a) → (a<X ∨ X+d≤a) → (a<Y ∨ Y+d≤a) → z.fields a=s.fields a) ∧
      (∀ reg, 14≤reg → z.naturals reg=s.naturals reg) := by
  obtain ⟨ready,ff,op,sp,nf⟩ := moveBanks_start code input time entry d D S X Y fetch p r h8 h9 h10 h11 h12
  let cap := max (run code input time).fieldSpace (Y+d)
  have space : (run code input (time+2)).fieldSpace ≤ cap := by rw [sp]; exact le_max_left _ _
  generalize te : time+2=t at ready ff op nf space
  have cyc := moveBanks_cycles code input t entry d D S X Y cap fetch ready dx xy sd
    (le_max_right _ _) space d le_rfl
  obtain ⟨ep,er,ef,eo,es,en⟩ := moveBanks_end code input (t+10*d) entry d D S X Y fetch cyc.ready
  refine ⟨ep,er,(eo.trans cyc.ops).trans op,es ▸ cyc.space,?_,?_,?_,?_,?_⟩
  · simpa only [ef,ff] using cyc.copied
  · simpa only [ef] using cyc.zeroX
  · simpa only [ef] using cyc.zeroY
  · simpa only [ef,ff,Outside] using cyc.frame
  · intro reg hreg
    rw [en,cyc.high reg hreg,nf reg hreg]

end ANTLocal.Ch20.FrobeniusMachine
end
@[expose] public section
namespace ANTLocal.Ch20.FrobeniusMachine

open ANTLocal.Computation.FieldRAM

/-- Guard and digit selection. The only modified high register is scratch 16. -/
def powerHead (entry : ℕ) : Program :=
  [.natConst 7 0, .branchNatEq 15 7 (entry+147) (entry+2),
   .natConst 13 2, .natDiv 16 14 15, .natMod 16 16 13,
   .branchNatEq 16 7 (entry+6) (entry+8),
   .natAdd 10 22 7, .jump (entry+10), .natAdd 10 21 7, .jump (entry+10),
   .natAdd 8 17 7, .natAdd 9 23 7, .natAdd 11 19 7, .natAdd 12 24 7]

/-- Prepare the accumulator as both inputs of the modular square. -/
def powerSquareSetup : Program :=
  [.natConst 7 0, .natAdd 8 17 7, .natAdd 0 17 7, .natConst 4 0,
   .natAdd 9 18 7, .natAdd 10 18 7, .natAdd 11 19 7, .natAdd 5 20 7]

/-- Transfer the final bank to the accumulator and clear both low work banks. -/
def powerCleanupSetup : Program :=
  [.natConst 7 0, .natAdd 8 17 7, .natAdd 9 18 7,
   .natAdd 10 24 7, .natAdd 11 19 7, .natAdd 12 24 7]

/-- Move to the next lower binary digit. -/
def powerTail (entry : ℕ) : Program :=
  [.natConst 13 2, .natDiv 15 15 13, .jump entry]

/-- Reusable binary modular-power core, with two work banks and two scratch
field cells. Beginning at the supplied mask, it visits digits high to low. -/
def modularPowerCode (entry : ℕ) : Program :=
  powerHead entry ++ moveBanksCode (entry+14) ++ powerSquareSetup ++
    bitOneCode (entry+34) ++ powerCleanupSetup ++ moveBanksCode (entry+132) ++ powerTail entry

/-- The upper control registers have separate storage from the field banks. -/
structure PowerRegs {F : Type*} (s : State F) (d q mask : ℕ) : Prop where
  exp : s.naturals 14=q
  mask : s.naturals 15=mask
  width : s.naturals 17=d
  acc : s.naturals 18=3*d+1
  work : s.naturals 19=5*d+1
  scratch : s.naturals 20=9*d+1
  base : s.naturals 21=d+1
  one : s.naturals 22=2*d+1
  pick : s.naturals 23=4*d+1
  out : s.naturals 24=7*d+1

private theorem PowerRegs.transfer {F : Type*} {s z : State F} {d q mask : ℕ}
    (h : PowerRegs s d q mask)
    (same : ∀ j,14≤j → j≠16 → z.naturals j=s.naturals j) : PowerRegs z d q mask := by
  exact ⟨(same 14 (by decide) (by decide)).trans h.exp,
    (same 15 (by decide) (by decide)).trans h.mask,
    (same 17 (by decide) (by decide)).trans h.width,
    (same 18 (by decide) (by decide)).trans h.acc,
    (same 19 (by decide) (by decide)).trans h.work,
    (same 20 (by decide) (by decide)).trans h.scratch,
    (same 21 (by decide) (by decide)).trans h.base,
    (same 22 (by decide) (by decide)).trans h.one,
    (same 23 (by decide) (by decide)).trans h.pick,
    (same 24 (by decide) (by decide)).trans h.out⟩

private theorem powerBlockFetch (code : Program) (entry offset : ℕ)
    (left block right : Program)
    (same : modularPowerCode entry = left ++ block ++ right)
    (len : left.length = offset)
    (full : (modularPowerCode entry).length=147)
    (fetch : ∀ j<147,code[entry+j]?=(modularPowerCode entry)[j]?)
    (j : ℕ) (hj : j<block.length) :
    code[entry+offset+j]?=block[j]? := by
  have bound : offset+j<147 := by
    rw [same,List.length_append,List.length_append,len] at full
    omega
  rw [Nat.add_assoc,fetch (offset+j) bound,same,List.append_assoc]
  rw [List.getElem?_append_right (by rw [len]; omega : left.length≤offset+j),
    len,Nat.add_sub_cancel_left,List.getElem?_append_left hj]

private theorem bitCode_length (entry : ℕ) : (bitOneCode entry).length=92 := by
  simp [bitOneCode,modularProductCode,schoolbookMulCode,schoolbookRowCode,mulReductionRegisters,
    monicReductionCode,prepareBitOneCode]

/-- The zero-mask return address is just past the reusable subroutine. -/
theorem modularPowerCode_length (entry : ℕ) : (modularPowerCode entry).length=147 := by
  simp [modularPowerCode,powerHead,moveBanksCode,powerSquareSetup,bitCode_length,
    powerCleanupSetup,powerTail]

private structure PowerFetch (code : Program) (entry : ℕ) : Prop where
  head : ∀ j<14,code[entry+j]?=(powerHead entry)[j]?
  pick : ∀ j<12,code[entry+14+j]?=(moveBanksCode (entry+14))[j]?
  square : ∀ j<8,code[entry+26+j]?=powerSquareSetup[j]?
  bit : ∀ j<92,code[entry+34+j]?=(bitOneCode (entry+34))[j]?
  cleanup : ∀ j<6,code[entry+126+j]?=powerCleanupSetup[j]?
  recycle : ∀ j<12,code[entry+132+j]?=(moveBanksCode (entry+132))[j]?
  tail : ∀ j<3,code[entry+144+j]?=(powerTail entry)[j]?

private theorem powerFetch (code : Program) (e : ℕ)
    (fetch : ∀ j<147,code[e+j]?=(modularPowerCode e)[j]?) : PowerFetch code e := by
  let A := powerHead e
  let B := moveBanksCode (e+14)
  let C := powerSquareSetup
  let D := bitOneCode (e+34)
  let E := powerCleanupSetup
  let G := moveBanksCode (e+132)
  let H := powerTail e
  have la : A.length=14 := by rfl
  have lb : B.length=12 := by rfl
  have lc : C.length=8 := by rfl
  have ld : D.length=92 := bitCode_length _
  have le : E.length=6 := by rfl
  have lg : G.length=12 := by rfl
  have lh : H.length=3 := by rfl
  have full := modularPowerCode_length e
  have same : modularPowerCode e=A++B++C++D++E++G++H := rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    simpa only [Nat.add_zero] using powerBlockFetch code e 0 [] A (B++C++D++E++G++H)
      (by simpa only [List.nil_append,List.append_assoc] using same) rfl full fetch j (la.symm ▸ hj)
  · intro j hj
    exact powerBlockFetch code e 14 A B (C++D++E++G++H)
      (by simpa only [List.append_assoc] using same) la full fetch j (lb.symm ▸ hj)
  · intro j hj
    exact powerBlockFetch code e 26 (A++B) C (D++E++G++H)
      (by simpa only [List.append_assoc] using same) (by simp [la,lb]) full fetch j (lc.symm ▸ hj)
  · intro j hj
    exact powerBlockFetch code e 34 (A++B++C) D (E++G++H)
      (by simpa only [List.append_assoc] using same) (by simp [la,lb,lc]) full fetch j (ld.symm ▸ hj)
  · intro j hj
    exact powerBlockFetch code e 126 (A++B++C++D) E (G++H)
      (by simpa only [List.append_assoc] using same) (by simp [la,lb,lc,ld]) full fetch j (le.symm ▸ hj)
  · intro j hj
    exact powerBlockFetch code e 132 (A++B++C++D++E) G H
      (by simpa only [List.append_assoc] using same) (by simp [la,lb,lc,ld,le]) full fetch j (lg.symm ▸ hj)
  · intro j hj
    exact powerBlockFetch code e 144 (A++B++C++D++E++G) H []
      (by simpa only [List.append_nil,List.append_assoc] using same)
      (by simp [la,lb,lc,ld,le,lg]) full fetch j (lh.symm ▸ hj)

private structure ControlFrame {F : Type*} (s z : State F) : Prop where
  fields : z.fields=s.fields
  ops : z.fieldOps=s.fieldOps
  space : z.fieldSpace=s.fieldSpace
  ambient : ∀ j, 25≤j → z.naturals j=s.naturals j

private structure MoveSetup {F : Type*} (z : State F) (d D S X Y : ℕ) : Prop where
  width : z.naturals 8=d
  dst : z.naturals 9=D
  src : z.naturals 10=S
  clear1 : z.naturals 11=X
  clear2 : z.naturals 12=Y

private structure SquareSetup {F : Type*} (z : State F) (d A C T : ℕ) : Prop where
  width1 : z.naturals 8=d
  width2 : z.naturals 0=d
  zero : z.naturals 4=0
  src1 : z.naturals 9=A
  src2 : z.naturals 10=A
  work : z.naturals 11=C
  scratch : z.naturals 5=T

private theorem power_done {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time entry d q : ℕ)
    (fetch : PowerFetch code entry)
    (pc : (run code input time).pc=entry) (running : (run code input time).status=.running)
    (regs : PowerRegs (run code input time) d q 0) :
    let z := run code input (time+2)
    z.pc=entry+147 ∧ z.status=.running ∧ ControlFrame (run code input time) z ∧
      PowerRegs z d q 0 := by
  have e0 : code[entry]?=some (.natConst 7 0) := by simpa [powerHead] using fetch.head 0 (by decide)
  have e1 : code[entry+1]?=some (.branchNatEq 15 7 (entry+147) (entry+2)) := by
    rw [fetch.head 1 (by decide)]; rfl
  simp [run,step,pc,running,e0,e1,nextNat,regs.mask]
  exact ⟨⟨rfl,rfl,rfl,fun j hj => Function.update_of_ne (show j≠7 by omega) _ _⟩,
    regs.transfer (fun j hj _ => Function.update_of_ne (show j≠7 by omega) _ _)⟩

set_option maxHeartbeats 1800000 in
-- The two branches have the same trace length and are evaluated separately.
/-- Set up selection of the multiplier bank from the digit of the exponent. -/
private theorem power_select {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time entry d q mask : ℕ)
    (fetch : PowerFetch code entry)
    (pc : (run code input time).pc=entry) (running : (run code input time).status=.running)
    (regs : PowerRegs (run code input time) d q mask) (pos : mask≠0) :
    let z := run code input (time+12)
    let src := if (q/mask)%2=0 then 2*d+1 else d+1
    z.pc=entry+14 ∧ z.status=.running ∧ ControlFrame (run code input time) z ∧
      PowerRegs z d q mask ∧ MoveSetup z d (4*d+1) src (5*d+1) (7*d+1) := by
  have e0 : code[entry]?=some (.natConst 7 0) := by simpa [powerHead] using fetch.head 0 (by decide)
  have e1 : code[entry+1]?=some (.branchNatEq 15 7 (entry+147) (entry+2)) := by rw [fetch.head 1 (by decide)]; rfl
  have e2 : code[entry+2]?=some (.natConst 13 2) := by rw [fetch.head 2 (by decide)]; rfl
  have e3 : code[entry+3]?=some (.natDiv 16 14 15) := by rw [fetch.head 3 (by decide)]; rfl
  have e4 : code[entry+4]?=some (.natMod 16 16 13) := by rw [fetch.head 4 (by decide)]; rfl
  have e5 : code[entry+5]?=some (.branchNatEq 16 7 (entry+6) (entry+8)) := by rw [fetch.head 5 (by decide)]; rfl
  have e6 : code[entry+6]?=some (.natAdd 10 22 7) := by rw [fetch.head 6 (by decide)]; rfl
  have e7 : code[entry+7]?=some (.jump (entry+10)) := by rw [fetch.head 7 (by decide)]; rfl
  have e8 : code[entry+8]?=some (.natAdd 10 21 7) := by rw [fetch.head 8 (by decide)]; rfl
  have e9 : code[entry+9]?=some (.jump (entry+10)) := by rw [fetch.head 9 (by decide)]; rfl
  have e10 : code[entry+10]?=some (.natAdd 8 17 7) := by rw [fetch.head 10 (by decide)]; rfl
  have e11 : code[entry+11]?=some (.natAdd 9 23 7) := by rw [fetch.head 11 (by decide)]; rfl
  have e12 : code[entry+12]?=some (.natAdd 11 19 7) := by rw [fetch.head 12 (by decide)]; rfl
  have e13 : code[entry+13]?=some (.natAdd 12 24 7) := by rw [fetch.head 13 (by decide)]; rfl
  by_cases digit : (q/mask)%2=0
  all_goals
    simp only [run]
    simp [step,pc,running,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,nextNat,
      regs.exp,regs.mask,regs.width,regs.pick,regs.base,regs.one,regs.work,regs.out,
      pos,digit,Nat.add_assoc]
    refine ⟨⟨rfl,rfl,rfl,?_⟩,regs.transfer ?_,⟨rfl,rfl,rfl,rfl,rfl⟩⟩
    all_goals
      intro j hj
      try intro h16
      simp [Function.update_of_ne (show j≠16 by omega),Function.update_of_ne (show j≠7 by omega),
        Function.update_of_ne (show j≠8 by omega),Function.update_of_ne (show j≠9 by omega),
        Function.update_of_ne (show j≠10 by omega),Function.update_of_ne (show j≠11 by omega),
        Function.update_of_ne (show j≠12 by omega),Function.update_of_ne (show j≠13 by omega)]

set_option maxHeartbeats 800000 in
-- This trace opens eight consecutive interpreter steps.
private theorem power_config_square {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time entry d q mask : ℕ)
    (fetch : PowerFetch code entry)
    (pc : (run code input time).pc=entry+26) (running : (run code input time).status=.running)
    (regs : PowerRegs (run code input time) d q mask) :
    let z := run code input (time+8)
    z.pc=entry+34 ∧ z.status=.running ∧ ControlFrame (run code input time) z ∧
      PowerRegs z d q mask ∧ SquareSetup z d (3*d+1) (5*d+1) (9*d+1) := by
  have e0 : code[entry+26]?=some (.natConst 7 0) := by rw [fetch.square 0 (by decide)]; rfl
  have e1 : code[entry+27]?=some (.natAdd 8 17 7) := by rw [fetch.square 1 (by decide)]; rfl
  have e2 : code[entry+28]?=some (.natAdd 0 17 7) := by rw [fetch.square 2 (by decide)]; rfl
  have e3 : code[entry+29]?=some (.natConst 4 0) := by rw [fetch.square 3 (by decide)]; rfl
  have e4 : code[entry+30]?=some (.natAdd 9 18 7) := by rw [fetch.square 4 (by decide)]; rfl
  have e5 : code[entry+31]?=some (.natAdd 10 18 7) := by rw [fetch.square 5 (by decide)]; rfl
  have e6 : code[entry+32]?=some (.natAdd 11 19 7) := by rw [fetch.square 6 (by decide)]; rfl
  have e7 : code[entry+33]?=some (.natAdd 5 20 7) := by rw [fetch.square 7 (by decide)]; rfl
  simp only [run]
  simp [step,pc,running,e0,e1,e2,e3,e4,e5,e6,e7,nextNat,
    regs.width,regs.acc,regs.work,regs.scratch,Nat.add_assoc]
  refine ⟨⟨rfl,rfl,rfl,?_⟩,regs.transfer ?_,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  all_goals
    intro j hj
    try intro h16
    simp [Function.update_of_ne (show j≠0 by omega),
      Function.update_of_ne (show j≠4 by omega),Function.update_of_ne (show j≠5 by omega),
      Function.update_of_ne (show j≠7 by omega),Function.update_of_ne (show j≠8 by omega),
      Function.update_of_ne (show j≠9 by omega),Function.update_of_ne (show j≠10 by omega),
      Function.update_of_ne (show j≠11 by omega)]

set_option maxHeartbeats 800000 in
-- This trace opens six consecutive interpreter steps.
private theorem power_config_cleanup {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time entry d q mask : ℕ)
    (fetch : PowerFetch code entry)
    (pc : (run code input time).pc=entry+126) (running : (run code input time).status=.running)
    (regs : PowerRegs (run code input time) d q mask) :
    let z := run code input (time+6)
    z.pc=entry+132 ∧ z.status=.running ∧ ControlFrame (run code input time) z ∧
      PowerRegs z d q mask ∧ MoveSetup z d (3*d+1) (7*d+1) (5*d+1) (7*d+1) := by
  have e0 : code[entry+126]?=some (.natConst 7 0) := by rw [fetch.cleanup 0 (by decide)]; rfl
  have e1 : code[entry+127]?=some (.natAdd 8 17 7) := by rw [fetch.cleanup 1 (by decide)]; rfl
  have e2 : code[entry+128]?=some (.natAdd 9 18 7) := by rw [fetch.cleanup 2 (by decide)]; rfl
  have e3 : code[entry+129]?=some (.natAdd 10 24 7) := by rw [fetch.cleanup 3 (by decide)]; rfl
  have e4 : code[entry+130]?=some (.natAdd 11 19 7) := by rw [fetch.cleanup 4 (by decide)]; rfl
  have e5 : code[entry+131]?=some (.natAdd 12 24 7) := by rw [fetch.cleanup 5 (by decide)]; rfl
  simp only [run]
  simp [step,pc,running,e0,e1,e2,e3,e4,e5,nextNat,
    regs.width,regs.acc,regs.work,regs.out,Nat.add_assoc]
  refine ⟨⟨rfl,rfl,rfl,?_⟩,regs.transfer ?_,⟨rfl,rfl,rfl,rfl,rfl⟩⟩
  all_goals
    intro j hj
    try intro h16
    simp [Function.update_of_ne (show j≠7 by omega),Function.update_of_ne (show j≠8 by omega),
      Function.update_of_ne (show j≠9 by omega),Function.update_of_ne (show j≠10 by omega),
      Function.update_of_ne (show j≠11 by omega),Function.update_of_ne (show j≠12 by omega)]

private theorem power_halve {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time entry d q mask : ℕ)
    (fetch : PowerFetch code entry)
    (pc : (run code input time).pc=entry+144) (running : (run code input time).status=.running)
    (regs : PowerRegs (run code input time) d q mask) :
    let z := run code input (time+3)
    z.pc=entry ∧ z.status=.running ∧ ControlFrame (run code input time) z ∧
      PowerRegs z d q (mask/2) := by
  have e0 : code[entry+144]?=some (.natConst 13 2) := by rw [fetch.tail 0 (by decide)]; rfl
  have e1 : code[entry+145]?=some (.natDiv 15 15 13) := by rw [fetch.tail 1 (by decide)]; rfl
  have e2 : code[entry+146]?=some (.jump entry) := by rw [fetch.tail 2 (by decide)]; rfl
  simp only [run]
  simp [step,pc,running,e0,e1,e2,nextNat,regs.mask,Nat.add_assoc]
  refine ⟨⟨rfl,rfl,rfl,?_⟩,⟨regs.exp,rfl,regs.width,regs.acc,regs.work,
    regs.scratch,regs.base,regs.one,regs.pick,regs.out⟩⟩
  intro j hj
  simp [Function.update_of_ne (show j≠13 by omega),Function.update_of_ne (show j≠15 by omega)]

open Polynomial

/-- Dense banks before a binary-power round. The modulus includes its leading
coefficient. The two work banks are wholly zero before accumulating products. -/
structure PowerBanks {F : Type*} [Field F] (s : State F) (d : ℕ) (f a x : F[X]) : Prop where
  modulus : ∀ i < d+1, s.fields i=f.coeff i
  base : ∀ i < d, s.fields (d+1+i)=a.coeff i
  unit : ∀ i < d, s.fields (2*d+1+i)=(1 : F[X]).coeff i
  acc : ∀ i < d, s.fields (3*d+1+i)=x.coeff i
  workZero : ∀ i < 2*d, s.fields (5*d+1+i)=0
  outZero : ∀ i < 2*d, s.fields (7*d+1+i)=0

/-- Instruction count of one round including selection, both modular
products and recycling their work banks. The count is independent of the bit. -/
def powerRoundFuel (d : ℕ) : ℕ :=
  41+20*d+2*(d*(12+7*d)+1+5+3+d*(11+7*d)+1)

set_option maxHeartbeats 3000000 in
-- Chain the verified block traces using symbolic times for intermediate states.
/-- Execute one binary digit and return to the loop head. The returned banks
contain the new accumulator and two zero work areas, with no oracle calls. -/
theorem powerIteration_framed_correct {F : Type*} [Field F]
    (code : Program) (input : Input F) (time entry d q mask : ℕ) (f a x : F[X])
    (fetchAll : ∀ j < 147,code[entry+j]?=(modularPowerCode entry)[j]?)
    (pc : (run code input time).pc=entry) (running : (run code input time).status=.running)
    (regs : PowerRegs (run code input time) d q mask) (maskPos : mask≠0)
    (banks : PowerBanks (run code input time) d f a x)
    (hd : 0<d) (mf : f.Monic) (df : f.natDegree=d) (da : a.natDegree<d) (sx : x.natDegree<d) :
    let z := run code input (time+powerRoundFuel d)
    let factor : F[X] := if (q/mask)%2=0 then 1 else a
    z.pc=entry ∧ z.status=.running ∧ PowerRegs z d q (mask/2) ∧
      PowerBanks z d f a ((x*x*factor) %ₘ f) ∧
      z.fieldOps=(run code input time).fieldOps+8*d*d ∧
      z.fieldSpace≤max (run code input time).fieldSpace (9*d+3) ∧
      (∀ j, 25≤j → z.naturals j=(run code input time).naturals j) ∧
      (∀ i, 9*d+3 ≤ i → z.fields i=(run code input time).fields i) := by
  let C := 5*d+1
  let E := 7*d+1
  let T := 9*d+1
  let A := 3*d+1
  let D := 4*d+1
  let src := if (q/mask)%2=0 then 2*d+1 else d+1
  let factor : F[X] := if (q/mask)%2=0 then 1 else a
  let result := (x*x*factor) %ₘ f
  have hf := powerFetch code entry fetchAll
  have da' : factor.natDegree<d := by unfold factor; split <;> simp [*,Polynomial.natDegree_one]
  obtain ⟨p1,s1,c1,r1,m1⟩ := power_select code input time entry d q mask hf pc running regs maskPos
  generalize h1 : time+12=t1 at p1 s1 c1 r1 m1
  have srcLayout : src+d≤D ∨ src=E := by unfold src D; split <;> omega
  obtain ⟨p2,s2,o2,cap2,copy2,zero2C,zero2E,frame2,nr2⟩ :=
    moveBanks_correct code input t1 (entry+14) d D src C E hf.pick p1 s1
      m1.width m1.dst m1.src m1.clear1 m1.clear2 (by dsimp [D,C]; omega)
      (by dsimp [C,E]; omega) srcLayout
  generalize h2 : t1+2+10*d+1=t2 at p2 s2 o2 cap2 copy2 zero2C zero2E frame2 nr2
  have r2 := r1.transfer (fun j hj _ => nr2 j hj)
  obtain ⟨p3,s3,c3,r3,m3⟩ := power_config_square code input t2 entry d q mask hf p2 s2 r2
  generalize h3 : t2+8=t3 at p3 s3 c3 r3 m3
  have unchanged3 (i : ℕ) (hi : i<D) :
      (run code input t3).fields i=(run code input time).fields i := by
    rw [c3.fields,frame2 i (Or.inl hi) (Or.inl (by dsimp [C,D] at *; omega))
      (Or.inl (by dsimp [E,D] at *; omega)),c1.fields]
  have arg3 (i : ℕ) (hi : i<d) : (run code input t3).fields (A+i)=x.coeff i := by
    rw [unchanged3 _ (by dsimp [A,D]; omega)]
    exact banks.acc i hi
  have mod3 (i : ℕ) (hi : i<d) : (run code input t3).fields i=f.coeff i := by
    rw [unchanged3 _ (by dsimp [D]; omega)]
    exact banks.modulus i (by omega)
  have selected (i : ℕ) (hi : i<d) :
      (run code input t3).fields (C-d+i)=factor.coeff i := by
    have h : C-d+i=D+i := by dsimp [C,D]; omega
    rw [c3.fields,h,copy2 i hi,c1.fields]
    unfold src factor
    split <;> simp_all [banks.unit i hi,banks.base i hi]
  have blanks (i : ℕ) (hi : i<4*d) : (run code input t3).fields (C+i)=0 := by
    rw [c3.fields]
    by_cases hc : i<2*d
    · by_cases hl : i<d
      · exact zero2C i hl
      · rw [frame2 _ (Or.inr (by dsimp [C,D]; omega)) (Or.inr (by omega))
          (Or.inl (by dsimp [C,E]; omega)),c1.fields]
        exact banks.workZero i hc
    · have he : C+i=E+(i-2*d) := by dsimp [C,E]; omega
      rw [he]
      by_cases hl : i-2*d<d
      · exact zero2E _ hl
      · rw [frame2 _ (Or.inr (by dsimp [E,D]; omega))
          (Or.inr (by dsimp [C,E]; omega)) (Or.inr (by omega)),c1.fields]
        exact banks.outZero _ (by omega)
  obtain ⟨p4,s4,o4,cap4,out4,nf4,ff4,sq4⟩ := bitOne_framed_correct code input t3 (entry+34) d
    A C T x factor f hf.bit p3 s3 m3.width1 m3.width2 m3.zero m3.src1 m3.src2 m3.work m3.scratch
    (by dsimp [A,C]; omega) (by dsimp [C]; omega) (by dsimp [C,T]; omega)
    sx da' mf df arg3 selected mod3 blanks
  generalize h4 : t3+d*(12+7*d)+1+5+3+d*(11+7*d)+1+
      6+d*(12+7*d)+1+5+3+d*(11+7*d)+1=t4 at p4 s4 o4 cap4 out4 nf4 ff4 sq4
  have r4 := r3.transfer (fun j hj _ => nf4 j hj)
  have pe : (run code input t4).pc=entry+126 := by simpa only [Nat.add_assoc,Nat.reduceAdd] using p4
  obtain ⟨p5,s5,c5,r5,m5⟩ := power_config_cleanup code input t4 entry d q mask hf pe s4 r4
  generalize h5 : t4+6=t5 at p5 s5 c5 r5 m5
  obtain ⟨p6,s6,o6,cap6,copy6,zero6C,zero6E,frame6,nf6⟩ :=
    moveBanks_correct code input t5 (entry+132) d A E C E hf.recycle p5 s5 m5.width
      m5.dst m5.src m5.clear1 m5.clear2
      (by dsimp [A,C]; omega) (by dsimp [C,E]; omega) (Or.inr rfl)
  generalize h6 : t5+2+10*d+1=t6 at p6 s6 o6 cap6 copy6 zero6C zero6E frame6 nf6
  have r6 := r5.transfer (fun j hj _ => nf6 j hj)
  have pe' : (run code input t6).pc=entry+144 := by simpa only [Nat.add_assoc,Nat.reduceAdd] using p6
  obtain ⟨p7,s7,c7,r7⟩ := power_halve code input t6 entry d q mask hf pe' s6 r6
  have lastSmall (i : ℕ) (hi : i<A) :
      (run code input (t6+3)).fields i=(run code input time).fields i := by
    rw [c7.fields,frame6 i (Or.inl hi) (Or.inl (by dsimp [C,A] at *; omega))
      (Or.inl (by dsimp [E,A] at *; omega)),c5.fields,
      ff4 i (by dsimp [A,T] at *; omega) (by dsimp [A,T] at *; omega)
        (Or.inl (by dsimp [A,C] at *; omega)),
      unchanged3 i (by dsimp [A,D] at *; omega)]
  have noOne : f≠1 := by intro h; simp [h] at df; omega
  have sqWidth : ((x*x) %ₘ f).natDegree < d := df ▸ natDegree_modByMonic_lt (x*x) mf noOne
  have outWidth : result.natDegree < d := df ▸ natDegree_modByMonic_lt (x*x*factor) mf noOne
  have out4' (i : ℕ) (hi : i<2*d) : (run code input t4).fields (E+i)=result.coeff i := by
    have he : E+i=C+2*d+i := by dsimp [E,C]; omega
    rw [he]
    exact out4 i hi
  have after : PowerBanks (run code input (t6+3)) d f a result := by
    constructor
    · intro i hi
      rw [lastSmall _ (by dsimp [A]; omega)]
      exact banks.modulus i hi
    · intro i hi
      rw [lastSmall _ (by dsimp [A]; omega)]
      exact banks.base i hi
    · intro i hi
      rw [lastSmall _ (by dsimp [A]; omega)]
      exact banks.unit i hi
    · intro i hi
      rw [c7.fields,copy6 i hi,c5.fields,out4' i (by omega)]
    · intro i hi
      rw [c7.fields]
      by_cases hlo : i<d
      · exact zero6C i hlo
      · rw [frame6 _ (Or.inr (by dsimp [C,A]; omega)) (Or.inr (by omega))
          (Or.inl (by dsimp [C,E]; omega)),c5.fields,sq4 i hi]
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    · intro i hi
      rw [c7.fields]
      by_cases hlo : i<d
      · exact zero6E i hlo
      · rw [frame6 _ (Or.inr (by dsimp [E,A]; omega)) (Or.inr (by dsimp [E,C]; omega))
          (Or.inr (by omega)),c5.fields,out4' i hi]
        exact coeff_eq_zero_of_natDegree_lt (by omega)
  have ht : time+powerRoundFuel d=t6+3 := by
    unfold powerRoundFuel
    omega
  dsimp only
  rw [ht]
  refine ⟨p7,s7,r7,after,?_,?_,?_,?_⟩
  · rw [c7.ops,o6,c5.ops,o4,c3.ops,o2,c1.ops]
  · let cap := max (run code input time).fieldSpace (9*d+3)
    have capS : T+2≤cap := by dsimp [cap,T]; exact le_max_right _ _
    have yd : E+d≤cap := by dsimp [E,T] at *; omega
    have u2 : (run code input t2).fieldSpace≤cap :=
      cap2.trans (max_le (c1.space.symm ▸ le_max_left _ _) yd)
    have u4 : (run code input t4).fieldSpace≤cap :=
      cap4.trans (max_le (c3.space.symm ▸ u2) capS)
    exact c7.space ▸ cap6.trans (max_le (c5.space.symm ▸ u4) yd)
  · intro j hj
    rw [c7.ambient j hj,nf6 j (by omega),c5.ambient j hj,nf4 j (by omega),
      c3.ambient j hj,nr2 j (by omega),c1.ambient j hj]
  · intro i hi
    rw [c7.fields,
      frame6 i (Or.inr (by dsimp [A]; omega)) (Or.inr (by dsimp [C]; omega))
        (Or.inr (by dsimp [E]; omega)),
      c5.fields,ff4 i (by dsimp [T]; omega) (by dsimp [T]; omega)
        (Or.inr (by dsimp [C]; omega)),
      c3.fields,frame2 i (Or.inr (by dsimp [D]; omega)) (Or.inr (by dsimp [C]; omega))
        (Or.inr (by dsimp [E]; omega)),c1.fields]

/-- Execute one binary digit with the original result interface. -/
theorem powerIteration_correct {F : Type*} [Field F]
    (code : Program) (input : Input F) (time entry d q mask : ℕ) (f a x : F[X])
    (fetchAll : ∀ j < 147,code[entry+j]?=(modularPowerCode entry)[j]?)
    (pc : (run code input time).pc=entry) (running : (run code input time).status=.running)
    (regs : PowerRegs (run code input time) d q mask) (maskPos : mask≠0)
    (banks : PowerBanks (run code input time) d f a x)
    (hd : 0<d) (mf : f.Monic) (df : f.natDegree=d) (da : a.natDegree<d) (sx : x.natDegree<d) :
    let z := run code input (time+powerRoundFuel d)
    let factor : F[X] := if (q/mask)%2=0 then 1 else a
    z.pc=entry ∧ z.status=.running ∧ PowerRegs z d q (mask/2) ∧
      PowerBanks z d f a ((x*x*factor) %ₘ f) ∧
      z.fieldOps=(run code input time).fieldOps+8*d*d ∧
      z.fieldSpace≤max (run code input time).fieldSpace (9*d+3) ∧
      (∀ j, 25≤j → z.naturals j=(run code input time).naturals j) := by
  obtain ⟨pc',live',regs',banks',ops,space,naturals,_⟩ :=
    powerIteration_framed_correct code input time entry d q mask f a x
      fetchAll pc running regs maskPos banks hd mf df da sx
  exact ⟨pc',live',regs',banks',ops,space,naturals⟩

/-- The initial mask for a requested number of binary digits. Zero digits
immediately return without any arithmetic. -/
def powerMask : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^n

private theorem powerMask_succ_pos (n : ℕ) : powerMask (n+1) ≠ 0 :=
  pow_ne_zero _ (by decide)

private theorem powerMask_succ_half (n : ℕ) : powerMask (n+1) / 2 = powerMask n := by
  cases n with
  | zero => decide
  | succ n => exact PowerControl.mask_half n

set_option maxHeartbeats 1800000 in
-- The induction composes exact FieldRAM traces and the binary residue.
private theorem modularPower_from_next_digits {F : Type*} [Field F]
    (code : Program) (input : Input F) (entry d q : ℕ) (f a : F[X])
    (fetch : ∀ j < 147, code[entry+j]?=(modularPowerCode entry)[j]?)
    (hd : 0<d) (mf : f.Monic) (df : f.natDegree=d) (da : a.natDegree<d)
    (n time : ℕ) (x : F[X]) (sx : x.natDegree<d)
    (pc : (run code input time).pc=entry) (running : (run code input time).status=.running)
    (regs : PowerRegs (run code input time) d q (powerMask n))
    (banks : PowerBanks (run code input time) d f a x) :
    let z := run code input (time+n*powerRoundFuel d+2)
    z.pc=entry+147 ∧ z.status=.running ∧ PowerRegs z d q 0 ∧
      PowerBanks z d f a (PowerControl.runPrefixes f a q n x) ∧
      z.fieldOps=(run code input time).fieldOps+n*(8*d*d) ∧
      z.fieldSpace≤max (run code input time).fieldSpace (9*d+3) ∧
      (∀ j, 25≤j → z.naturals j=(run code input time).naturals j) ∧
      (∀ i, 9*d+3 ≤ i → z.fields i=(run code input time).fields i) := by
  induction n generalizing time x with
  | zero =>
    obtain ⟨p,s,frame,r⟩ := power_done code input time entry d q (powerFetch code entry fetch)
      pc running regs
    simp only [Nat.zero_mul,Nat.add_zero,PowerControl.runPrefixes]
    refine ⟨p,s,r,?_,frame.ops,frame.space.symm ▸ le_max_left _ _,frame.ambient,?_⟩
    · exact ⟨fun k hk => by rw [frame.fields]; exact banks.modulus k hk,
        fun k hk => by rw [frame.fields]; exact banks.base k hk,
        fun k hk => by rw [frame.fields]; exact banks.unit k hk,
        fun k hk => by rw [frame.fields]; exact banks.acc k hk,
        fun k hk => by rw [frame.fields]; exact banks.workZero k hk,
        fun k hk => by rw [frame.fields]; exact banks.outZero k hk⟩
    · intro i _
      exact congrFun frame.fields i
  | succ n ih =>
    let next := (x*x*PowerControl.bitFactor a q n) %ₘ f
    obtain ⟨p,s,r,b,o,c,natFrame,fieldFrame⟩ := powerIteration_framed_correct code input time entry d q (powerMask (n+1))
      f a x fetch pc running regs (powerMask_succ_pos n) banks hd mf df da sx
    rw [powerMask_succ_half] at r
    have factorEq : PowerControl.bitFactor a q n =
        (if (q / powerMask (n+1)) % 2 = 0 then 1 else a) := by
      rw [PowerControl.bitFactor, PowerControl.bitAt, powerMask]
    have b' : PowerBanks (run code input (time+powerRoundFuel d)) d f a next := by
      unfold next
      rw [factorEq]
      exact b
    generalize et : time+powerRoundFuel d=t at p s r b' o c natFrame fieldFrame
    have nz : f≠1 := fun e => by simp [e] at df; omega
    have sn : next.natDegree<d := df ▸ natDegree_modByMonic_lt _ mf nz
    obtain ⟨ep,es,er,eb,eo,ec,en,ef⟩ := ih t next sn p s r b'
    have te : time+(n+1)*powerRoundFuel d+2=t+n*powerRoundFuel d+2 := by
      rw [← et, Nat.add_mul,Nat.one_mul]
      omega
    dsimp only
    rw [te]
    refine ⟨ep,es,er,eb,?_,ec.trans (max_le c (le_max_right _ _)),
      fun j hj => (en j hj).trans (natFrame j hj),fun i hi => (ef i hi).trans (fieldFrame i hi)⟩
    rw [eo,o,Nat.add_mul,Nat.one_mul]
    omega

/-- A full modular binary power on physical RAM. The initial accumulator is
one, with the original base supplied in its own bank and the initial mask
selecting the highest binary digit. The output bank represents the canonical
residue of the input base raised to the given exponent. -/
theorem modularPower_framed_correct {F : Type*} [Field F]
    (code : Program) (input : Input F) (time entry d q : ℕ) (f a : F[X])
    (fetch : ∀ j < 147, code[entry+j]?=(modularPowerCode entry)[j]?)
    (hd : 0<d) (mf : f.Monic) (df : f.natDegree=d) (da : a.natDegree<d)
    (pc : (run code input time).pc=entry) (running : (run code input time).status=.running)
    (regs : PowerRegs (run code input time) d q (powerMask (Nat.size q)))
    (banks : PowerBanks (run code input time) d f a 1) :
    let z := run code input (time+Nat.size q*powerRoundFuel d+2)
    z.pc=entry+147 ∧ z.status=.running ∧ PowerRegs z d q 0 ∧
      PowerBanks z d f a ((a^q) %ₘ f) ∧
      z.fieldOps=(run code input time).fieldOps+Nat.size q*(8*d*d) ∧
      z.fieldSpace≤max (run code input time).fieldSpace (9*d+3) ∧
      (∀ j, 25≤j → z.naturals j=(run code input time).naturals j) ∧
      (∀ i, 9*d+3 ≤ i → z.fields i=(run code input time).fields i) := by
  have hdf : 0<f.natDegree := df.symm ▸ hd
  have cert := modularPower_from_next_digits code input entry d q f a fetch hd mf df da
    (Nat.size q) time (1 : F[X]) (by simpa only [Polynomial.natDegree_one] using hd)
    pc running regs banks
  simpa only [PowerControl.run_prefixes_correct f a mf hdf q] using cert

/-- Execute modular binary powering with the original result interface. -/
theorem modularPower_correct {F : Type*} [Field F]
    (code : Program) (input : Input F) (time entry d q : ℕ) (f a : F[X])
    (fetch : ∀ j < 147, code[entry+j]?=(modularPowerCode entry)[j]?)
    (hd : 0<d) (mf : f.Monic) (df : f.natDegree=d) (da : a.natDegree<d)
    (pc : (run code input time).pc=entry) (running : (run code input time).status=.running)
    (regs : PowerRegs (run code input time) d q (powerMask (Nat.size q)))
    (banks : PowerBanks (run code input time) d f a 1) :
    let z := run code input (time+Nat.size q*powerRoundFuel d+2)
    z.pc=entry+147 ∧ z.status=.running ∧ PowerRegs z d q 0 ∧
      PowerBanks z d f a ((a^q) %ₘ f) ∧
      z.fieldOps=(run code input time).fieldOps+Nat.size q*(8*d*d) ∧
      z.fieldSpace≤max (run code input time).fieldSpace (9*d+3) ∧
      (∀ j, 25≤j → z.naturals j=(run code input time).naturals j) := by
  obtain ⟨pc',live',regs',banks',ops,space,naturals,_⟩ :=
    modularPower_framed_correct code input time entry d q f a fetch hd mf df da
      pc running regs banks
  exact ⟨pc',live',regs',banks',ops,space,naturals⟩

end ANTLocal.Ch20.FrobeniusMachine
end

@[expose] public section
namespace ANTLocal.Ch20.FrobeniusMachine.PowerControl
open ANTLocal.Computation.FieldRAM

/-- Compute the highest binary place of a positive exponent in register 14.
The loop uses natural instructions, preserving all field cells and work counters. -/
def highestMaskCode (entry : ℕ) : Program :=
  [.natConst 43 0, .natAdd 40 14 43, .natConst 15 1, .natConst 42 2,
   .branchNatLt 40 42 (entry+8) (entry+5), .natDiv 40 40 42,
   .natMul 15 15 42, .jump (entry+4)]

/-- The natural registers outside the mask calculation, the physical field
buffer, and the charged counters are preserved. -/
def maskFrame {F : Type*} (s z : State F) : Prop :=
  z.status = s.status ∧ z.fields = s.fields ∧ z.fieldOps = s.fieldOps ∧
    z.fieldSpace = s.fieldSpace ∧ ∀ i, i ≠ 15 → i ≠ 40 → i ≠ 42 → i ≠ 43 →
      z.naturals i = s.naturals i

private theorem maskFrame_refl {F : Type*} (s : State F) : maskFrame s s :=
  ⟨rfl,rfl,rfl,rfl,fun _ _ _ _ _ => rfl⟩

private theorem maskFrame_trans {F : Type*} {a b c : State F}
    (ab : maskFrame a b) (bc : maskFrame b c) : maskFrame a c :=
  ⟨bc.1.trans ab.1,bc.2.1.trans ab.2.1,bc.2.2.1.trans ab.2.2.1,
    bc.2.2.2.1.trans ab.2.2.2.1,
    fun i a₀ a₁ a₂ a₃ => (bc.2.2.2.2 i a₀ a₁ a₂ a₃).trans (ab.2.2.2.2 i a₀ a₁ a₂ a₃)⟩

variable {F : Type*} [Ring F] {code : Program} {input : Input F} {entry : ℕ}

private theorem mask_init (fetch : ∀ j < 8, code[entry+j]? = (highestMaskCode entry)[j]?)
    (q t : ℕ) (pc : (run code input t).pc=entry) (status : (run code input t).status=.running)
    (exp : (run code input t).naturals 14=q) :
    let s := run code input t
    let z := run code input (t+4)
    z.pc=entry+4 ∧ z.naturals 15=1 ∧ z.naturals 40=q ∧ z.naturals 42=2 ∧
      maskFrame s z := by
  have h0 : code[entry]?=some (.natConst 43 0) := by simpa [highestMaskCode] using fetch 0 (by decide)
  have h1 : code[entry+1]?=some (.natAdd 40 14 43) := fetch 1 (by decide)
  have h2 : code[entry+2]?=some (.natConst 15 1) := fetch 2 (by decide)
  have h3 : code[entry+3]?=some (.natConst 42 2) := fetch 3 (by decide)
  simp only [run]
  simp [step,pc,status,h0,h1,h2,h3,nextNat,exp,Nat.add_assoc,maskFrame,Function.update_of_ne]
  intro i h15 h40 h42 h43
  simp only [Function.update_of_ne h15,Function.update_of_ne h40,
    Function.update_of_ne h42,Function.update_of_ne h43]

private theorem mask_next (fetch : ∀ j < 8, code[entry+j]? = (highestMaskCode entry)[j]?)
    (q m t : ℕ) (hq : 2 ≤ q) (pc : (run code input t).pc=entry+4)
    (status : (run code input t).status=.running)
    (r15 : (run code input t).naturals 15=m) (r40 : (run code input t).naturals 40=q)
    (r42 : (run code input t).naturals 42=2) :
    let s := run code input t
    let z := run code input (t+4)
    z.pc=entry+4 ∧ z.naturals 15=2*m ∧ z.naturals 40=q/2 ∧ z.naturals 42=2 ∧
      maskFrame s z := by
  have h4 : code[entry+4]?=some (.branchNatLt 40 42 (entry+8) (entry+5)) := fetch 4 (by decide)
  have h5 : code[entry+5]?=some (.natDiv 40 40 42) := fetch 5 (by decide)
  have h6 : code[entry+6]?=some (.natMul 15 15 42) := fetch 6 (by decide)
  have h7 : code[entry+7]?=some (.jump (entry+4)) := fetch 7 (by decide)
  simp only [run]
  simp [step,pc,status,h4,h5,h6,h7,nextNat,r15,r40,r42,Nat.add_assoc,maskFrame,
    not_lt_of_ge hq,Function.update_of_ne,Nat.mul_comm]
  intro i h15 h40 _ _
  simp only [Function.update_of_ne h15,Function.update_of_ne h40]

private theorem mask_exit (fetch : ∀ j < 8, code[entry+j]? = (highestMaskCode entry)[j]?)
    (q t : ℕ) (hq : q < 2) (pc : (run code input t).pc=entry+4)
    (status : (run code input t).status=.running)
    (r40 : (run code input t).naturals 40=q) (r42 : (run code input t).naturals 42=2) :
    (run code input (t+1)).pc=entry+8 ∧
      (run code input (t+1)).naturals 15=(run code input t).naturals 15 ∧
      maskFrame (run code input t) (run code input (t+1)) := by
  have h4 : code[entry+4]?=some (.branchNatLt 40 42 (entry+8) (entry+5)) := fetch 4 (by decide)
  simp [run,step,pc,status,h4,r40,r42,hq,maskFrame]

/-- Starting from an arbitrary running state, compute the initial MSB mask
within 4·(len(q)−1)+5 actual instructions and zero field operations. -/
theorem highestMask_correct (fetch : ∀ j < 8, code[entry+j]? = (highestMaskCode entry)[j]?)
    (q t : ℕ) (hq : 0 < q) (pc : (run code input t).pc=entry)
    (status : (run code input t).status=.running) (exp : (run code input t).naturals 14=q) :
    let finish := run code input (t+4+4*(Nat.size q-1)+1)
    finish.pc=entry+8 ∧ finish.naturals 15=2^(Nat.size q-1) ∧
      maskFrame (run code input t) finish := by
  let h := Nat.size q-1
  have hs : h+1 = Nat.size q := by have := Nat.size_pos.mpr hq; omega
  have inv (j : ℕ) (hj : j ≤ h) :
      let z := run code input (t+4+4*j)
      z.pc=entry+4 ∧ z.naturals 15=2^j ∧ z.naturals 40=q/2^j ∧ z.naturals 42=2 ∧
        maskFrame (run code input t) z := by
    induction j with
    | zero =>
        simpa using mask_init fetch q t pc status exp
    | succ j ih =>
        obtain ⟨p,m,n,two,old⟩ := ih (by omega)
        have r : 2 ≤ q / 2^j := by
          have bd : 2 ^ (j+1) ≤ q := Nat.lt_size.mp (by omega)
          apply (Nat.le_div_iff_mul_le (by positivity : 0 < (2:ℕ)^j)).mpr
          simpa only [pow_succ,Nat.mul_comm] using bd
        obtain ⟨pm,mm,nm,tm,fm⟩ := mask_next fetch (q/2^j) (2^j) (t+4+4*j)
          r p (old.1.trans status) m n two
        have time : t+4+4*(j+1)=t+4+4*j+4 := by omega
        dsimp only
        rw [time]
        refine ⟨pm,?_,?_,tm,maskFrame_trans old fm⟩
        · rw [mm,pow_succ,Nat.mul_comm 2]
        · rw [nm,Nat.div_div_eq_div_mul,pow_succ]
  obtain ⟨p,m,n,two,old⟩ := inv h le_rfl
  have last : q / 2^h < 2 := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (2:ℕ)^h)).mpr
    rw [Nat.mul_comm 2, ← pow_succ,hs]
    exact Nat.lt_size_self q
  obtain ⟨done,carry,endFrame⟩ := mask_exit fetch (q/2^h) (t+4+4*h) last p
    (old.1.trans status) n two
  exact ⟨done,carry.trans m,maskFrame_trans old endFrame⟩

end ANTLocal.Ch20.FrobeniusMachine.PowerControl
end

@[expose] public section
namespace ANTLocal.Ch20.FrobeniusMachine.IPTInput
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM

/-- Prepare the fixed-width field banks and retain the field cardinality and
the number of comparison rounds from the standard input headers. -/
def setupCode : Program :=
  [.natConst 40 0, .natConst 41 1, .natAdd 14 0 40, .natAdd 21 1 40,
   .natSub 17 21 41, .natAdd 22 21 17, .natAdd 18 22 17,
   .natAdd 23 18 17, .natAdd 19 23 17, .natAdd 42 17 17,
   .natAdd 24 19 42, .natAdd 20 24 42, .natAdd 43 21 41,
   .fieldConst 43 1, .fieldConst 22 1, .fieldConst 18 1,
   .natConst 45 2, .natDiv 44 17 45]

def setupFields {F : Type*} [Ring F] (fields : ℕ → F) (d : ℕ) : ℕ → F :=
  Function.update (Function.update (Function.update fields (d+2) 1) (2*d+1) 1) (3*d+1) 1

-- Reduce the eighteen fixed instructions from left to right.
set_option maxHeartbeats 2000000 in
theorem setup_executes {F : Type*} [Ring F] (code : Program) (input : Input F)
    (t entry d q : ℕ) (hd : 0 < d)
    (fetch : ∀ j < 18, code[entry+j]? = setupCode[j]?)
    (pc : (run code input t).pc=entry) (runStatus : (run code input t).status=.running)
    (r0 : (run code input t).naturals 0=q) (r1 : (run code input t).naturals 1=d+1) :
    let s := run code input t
    let z := run code input (t+18)
    z.pc=entry+18 ∧ z.status=.running ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace ≤ max s.fieldSpace (3*d+2) ∧ z.fields=setupFields s.fields d ∧
      z.naturals 14=q ∧ z.naturals 17=d ∧ z.naturals 18=3*d+1 ∧
      z.naturals 19=5*d+1 ∧ z.naturals 20=9*d+1 ∧ z.naturals 21=d+1 ∧
      z.naturals 22=2*d+1 ∧ z.naturals 23=4*d+1 ∧ z.naturals 24=7*d+1 ∧
      z.naturals 44=d/2 := by
  have f0 : code[entry]?=some (.natConst 40 0) := by simpa [setupCode] using fetch 0 (by decide)
  have f1 : code[entry+1]?=some (.natConst 41 1) := fetch 1 (by decide)
  have f2 : code[entry+2]?=some (.natAdd 14 0 40) := fetch 2 (by decide)
  have f3 : code[entry+3]?=some (.natAdd 21 1 40) := fetch 3 (by decide)
  have f4 : code[entry+4]?=some (.natSub 17 21 41) := fetch 4 (by decide)
  have f5 : code[entry+5]?=some (.natAdd 22 21 17) := fetch 5 (by decide)
  have f6 : code[entry+6]?=some (.natAdd 18 22 17) := fetch 6 (by decide)
  have f7 : code[entry+7]?=some (.natAdd 23 18 17) := fetch 7 (by decide)
  have f8 : code[entry+8]?=some (.natAdd 19 23 17) := fetch 8 (by decide)
  have f9 : code[entry+9]?=some (.natAdd 42 17 17) := fetch 9 (by decide)
  have f10 : code[entry+10]?=some (.natAdd 24 19 42) := fetch 10 (by decide)
  have f11 : code[entry+11]?=some (.natAdd 20 24 42) := fetch 11 (by decide)
  have f12 : code[entry+12]?=some (.natAdd 43 21 41) := fetch 12 (by decide)
  have f13 : code[entry+13]?=some (.fieldConst 43 1) := fetch 13 (by decide)
  have f14 : code[entry+14]?=some (.fieldConst 22 1) := fetch 14 (by decide)
  have f15 : code[entry+15]?=some (.fieldConst 18 1) := fetch 15 (by decide)
  have f16 : code[entry+16]?=some (.natConst 45 2) := fetch 16 (by decide)
  have f17 : code[entry+17]?=some (.natDiv 44 17 45) := fetch 17 (by decide)
  simp only [run]
  simp [step,pc,runStatus,f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,
    nextNat,nextField,touch,r0,r1,Nat.add_assoc,setupFields,max_le_iff] <;>
    try omega
  refine ⟨?_,?_,by omega,by omega,by omega,by omega,by omega,by omega⟩
  · have hmax : max 3 (1 + (d + (d + 1))) = 2*d+2 := by
      rw [max_eq_right (by omega)]
      omega
    rw [hmax,show d+(2*d+2)=3*d+2 by omega]
    omega
  · rw [show d+(1+d)=2*d+1 by omega, show d+(1+(d+d))=3*d+1 by omega]

/-- The standard input presents the field cardinality and dense polynomial
width, and zero-extends the field coefficients in unused memory. -/
theorem setup_input_headers {F : Type*} [Field F] (q : ℕ) (f : F[X]) :
    let s := initial (polynomialInput [q] [f])
    s.naturals 0 = q ∧ s.naturals 1 = f.natDegree+1 ∧
      s.fieldSpace = f.natDegree+1 ∧ ∀ i, s.fields i = f.coeff i := by
  have size : (polynomialCoefficients f).length = f.natDegree+1 := by
    simp [polynomialCoefficients]
  simp only [initial, polynomialInput, List.map_cons, List.map_nil, List.singleton_append,
    List.flatten_cons, List.flatten_nil, List.append_nil]
  refine ⟨rfl,rfl,size,?_⟩
  unfold polynomialCoefficients at size ⊢
  intro i
  by_cases hh : i < f.natDegree+1
  · rw [List.getElem?_eq_getElem (by simpa using hh), List.getElem_ofFn]
    rfl
  · rw [List.getElem?_eq_none (by omega), Option.getD_none]
    exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- The starting field frame is a dense modulus, a degree-one representative,
two unit seeds, and zeroed product banks. -/
theorem setup_field_banks {F : Type*} [Field F] (f : F[X])
    (hd : 2 ≤ f.natDegree) (q : ℕ) :
    let d := f.natDegree
    let z := setupFields (initial (polynomialInput [q] [f])).fields d
    (∀ i ≤ d, z i = f.coeff i) ∧
    (∀ i < d, z (d+1+i) = (X : F[X]).coeff i) ∧
    (∀ i < d, z (2*d+1+i) = (1 : F[X]).coeff i) ∧
    (∀ i < d, z (3*d+1+i) = (1 : F[X]).coeff i) ∧
    (∀ i < 4*d, z (5*d+1+i) = 0) := by
  dsimp only
  generalize deg : f.natDegree = d at hd ⊢
  have src i : (initial (polynomialInput [q] [f])).fields i = f.coeff i :=
    (setup_input_headers q f).2.2.2 i
  have zeros i (h : d < i) : (initial (polynomialInput [q] [f])).fields i = 0 := by
    rw [src]
    apply coeff_eq_zero_of_natDegree_lt
    rwa [deg]
  simp only [setupFields]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi
    simpa only [Function.update_of_ne (show i≠3*d+1 by omega),
      Function.update_of_ne (show i≠2*d+1 by omega),
      Function.update_of_ne (show i≠d+2 by omega)] using src i
  · intro i hi
    rw [Function.update_of_ne (show d+1+i≠3*d+1 by omega),
      Function.update_of_ne (show d+1+i≠2*d+1 by omega)]
    by_cases h : i=1
    · subst i
      simp [Nat.add_assoc]
    · rw [Function.update_of_ne (by omega), zeros _ (by omega), Polynomial.coeff_X]
      simp [Ne.symm h]
  · intro i hi
    rw [Function.update_of_ne (show 2*d+1+i≠3*d+1 by omega)]
    by_cases h : i=0
    · subst i
      simp
    · rw [Function.update_of_ne (show 2*d+1+i≠2*d+1 by omega),
        Function.update_of_ne (show 2*d+1+i≠d+2 by omega),
        zeros _ (by omega), Polynomial.coeff_one]
      simp [h]
  · intro i hi
    by_cases h : i=0
    · subst i
      simp
    · rw [Function.update_of_ne (show 3*d+1+i≠3*d+1 by omega),
        Function.update_of_ne (show 3*d+1+i≠2*d+1 by omega),
        Function.update_of_ne (show 3*d+1+i≠d+2 by omega),
        zeros _ (by omega), Polynomial.coeff_one]
      simp [h]
  · intro i hi
    rw [Function.update_of_ne (show 5*d+1+i≠3*d+1 by omega),
      Function.update_of_ne (show 5*d+1+i≠2*d+1 by omega),
      Function.update_of_ne (show 5*d+1+i≠d+2 by omega), zeros _ (by omega)]

/-- A degree-one input finishes without a Frobenius comparison. -/
theorem linear_case {F : Type*} [Field F] (f : F[X]) (q : ℕ) (h : f.natDegree=1) :
    Irreducible f ∧ ComputesWithWorkspace
      [.natConst 0 1,.natConst 1 0,.natConst 2 1,.halt]
      (polynomialInput [q] [f]) ⟨[1],[]⟩ 0 0 := by
  have hn : f ≠ 0 := by intro e; simp [e] at h
  refine ⟨Polynomial.irreducible_of_degree_eq_one (by rw [degree_eq_natDegree hn,h]; rfl),?_⟩
  refine ⟨4,0,2,?_,le_rfl,?_⟩
  · simp [Executes,run,step,initial,polynomialInput,polynomialCoefficients,h,
      nextNat,readOutput,List.ofFn_succ]
  · simp [polynomialInput,polynomialCoefficients,h]

end ANTLocal.Ch20.FrobeniusMachine.IPTInput
end

@[expose] public section
namespace ANTLocal.Ch20.FrobeniusMachine.IPTInput
open ANTLocal.Computation.FieldRAM

/-- Move a dense bank from its source address to a disjoint destination.
Registers 49, 50 and 51 contain source, destination and length. -/
def copyBankCode (entry : ℕ) : Program :=
  [.natConst 54 1,.natConst 55 0,
   .branchNatEq 51 55 (entry+8) (entry+3),.fieldMove 50 49,
   .natAdd 49 49 54,.natAdd 50 50 54,.natSub 51 51 54,.jump (entry+2)]

private structure CopyAt {F : Type*} (s : State F) (entry src dst n : ℕ) : Prop where
  pc : s.pc=entry+2
  status : s.status=.running
  source : s.naturals 49=src
  destination : s.naturals 50=dst
  left : s.naturals 51=n
  one : s.naturals 54=1
  zero : s.naturals 55=0

def copyNaturalFrame {F : Type*} (s z : State F) : Prop :=
  ∀ i, i ≠ 49 → i ≠ 50 → i ≠ 51 → i ≠ 54 → i ≠ 55 →
    z.naturals i = s.naturals i

private theorem copyNaturalFrame_trans {F : Type*} {s t z : State F}
    (h : copyNaturalFrame s t) (j : copyNaturalFrame t z) : copyNaturalFrame s z :=
  fun i a b c d e => (j i a b c d e).trans (h i a b c d e)

variable {F : Type*} [Ring F] {code : Program} {input : Input F} {entry : ℕ}

private theorem copy_start (fetch : ∀ j < 8, code[entry+j]?= (copyBankCode entry)[j]?)
    (time src dst n : ℕ)
    (pc : (run code input time).pc=entry) (hs : (run code input time).status=.running)
    (s49 : (run code input time).naturals 49=src)
    (s50 : (run code input time).naturals 50=dst)
    (s51 : (run code input time).naturals 51=n) :
    let s := run code input time
    let z := run code input (time+2)
    CopyAt z entry src dst n ∧ z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace=s.fieldSpace ∧ copyNaturalFrame s z := by
  have h0 : code[entry]? = some (.natConst 54 1) := by simpa [copyBankCode] using fetch 0 (by decide)
  have h1 : code[entry+1]? = some (.natConst 55 0) := fetch 1 (by decide)
  simp only [run]
  simp [step,pc,hs,h0,h1,nextNat,CopyAt,s49,s50,s51,copyNaturalFrame,Nat.add_assoc]
  refine ⟨⟨rfl,rfl,s49,s50,s51,rfl,rfl⟩,?_⟩
  intro i _ _ _ h54 h55
  simp only [Function.update_of_ne h54,Function.update_of_ne h55]

private theorem copy_step (fetch : ∀ j < 8, code[entry+j]?= (copyBankCode entry)[j]?)
    (time src dst n : ℕ) (atHead : CopyAt (run code input time) entry src dst (n+1)) :
    let s := run code input time
    let z := run code input (time+6)
    CopyAt z entry (src+1) (dst+1) n ∧ z.fields=Function.update s.fields dst (s.fields src) ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace=max (max s.fieldSpace (dst+1)) (src+1) ∧
      copyNaturalFrame s z := by
  obtain ⟨hp,hs,h49,h50,h51,h54,h55⟩ := atHead
  have pc2 : code[entry+2]? = some (.branchNatEq 51 55 (entry+8) (entry+3)) := fetch 2 (by decide)
  have pc3 : code[entry+3]? = some (.fieldMove 50 49) := fetch 3 (by decide)
  have pc4 : code[entry+4]? = some (.natAdd 49 49 54) := fetch 4 (by decide)
  have pc5 : code[entry+5]? = some (.natAdd 50 50 54) := fetch 5 (by decide)
  have pc6 : code[entry+6]? = some (.natSub 51 51 54) := fetch 6 (by decide)
  have pc7 : code[entry+7]? = some (.jump (entry+2)) := fetch 7 (by decide)
  simp only [run]
  simp [step,hp,hs,pc2,pc3,pc4,pc5,pc6,pc7,h49,h50,h51,h54,h55,
    nextNat,nextField,touch,CopyAt,Nat.add_assoc,copyNaturalFrame]
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,h54,h55⟩,?_⟩
  intro i a b c _ _
  simp only [Function.update_of_ne a,Function.update_of_ne b,Function.update_of_ne c]

private theorem copy_finish (fetch : ∀ j < 8, code[entry+j]?= (copyBankCode entry)[j]?)
    (time src dst : ℕ) (atHead : CopyAt (run code input time) entry src dst 0) :
    let s := run code input time
    let z := run code input (time+1)
    z.pc=entry+8 ∧ z.status=.running ∧ z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace=s.fieldSpace ∧ copyNaturalFrame s z := by
  obtain ⟨hp,hs,_,_,hz,_,h55⟩ := atHead
  have e : code[entry+2]? = some (.branchNatEq 51 55 (entry+8) (entry+3)) := fetch 2 (by decide)
  simp [run,step,hp,hs,e,hz,h55,copyNaturalFrame]

/-- The real copy has constant field-operation count, protects the source and
unrelated cells, and touches only addresses within both banks. -/
theorem copyBank_correct (fetch : ∀ j < 8, code[entry+j]?= (copyBankCode entry)[j]?)
    (time src dst n : ℕ) (disjoint : src+n ≤ dst ∨ dst+n ≤ src)
    (pc : (run code input time).pc=entry) (hs : (run code input time).status=.running)
    (r49 : (run code input time).naturals 49=src)
    (r50 : (run code input time).naturals 50=dst)
    (r51 : (run code input time).naturals 51=n) :
    let s := run code input time
    let z := run code input (time+2+6*n+1)
    z.pc=entry+8 ∧ z.status=.running ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace≤max s.fieldSpace (max (src+n) (dst+n)) ∧ copyNaturalFrame s z ∧
      (∀ i < n, z.fields (dst+i)=s.fields (src+i)) ∧
      (∀ i, (i < dst ∨ dst + n ≤ i) → z.fields i=s.fields i) := by
  let a := run code input time
  let cap := max a.fieldSpace (max (src+n) (dst+n))
  obtain ⟨start,hF,hOps,hS,hN⟩ := copy_start fetch time src dst n pc hs r49 r50 r51
  have loop (i : ℕ) (hi : i≤n) :
      let w := run code input (time+2+6*i)
      CopyAt w entry (src+i) (dst+i) (n-i) ∧ w.fieldOps=a.fieldOps ∧ w.fieldSpace≤cap ∧
        copyNaturalFrame a w ∧
        (∀ j < i, w.fields (dst+j)=a.fields (src+j)) ∧
        (∀ j, (j < dst ∨ dst + i ≤ j) → w.fields j=a.fields j) := by
    induction i with
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero,Nat.sub_zero]
      refine ⟨start,hOps,hS ▸ le_max_left _ _,hN,fun j hj => (Nat.not_lt_zero _ hj).elim,
        fun j _ => congrFun hF j⟩
    | succ i ih =>
      obtain ⟨ready,ops,room,frame,done,untouched⟩ := ih (by omega)
      have steps : n-i=(n-(i+1))+1 := by omega
      rw [steps] at ready
      obtain ⟨next,fields,ops',space,frame'⟩ :=
        copy_step fetch (time+2+6*i) (src+i) (dst+i) (n-(i+1)) ready
      have clock : time+2+6*(i+1)=time+2+6*i+6 := by omega
      dsimp only
      rw [clock]
      refine ⟨by simpa only [Nat.add_assoc] using next,ops'.trans ops,?_,
        copyNaturalFrame_trans frame frame',?_,?_⟩
      · rw [space]
        have hd : dst+i+1≤cap :=
          (show dst+i+1≤dst+n by omega).trans ((le_max_right _ _).trans (le_max_right _ _))
        have hr : src+i+1≤cap :=
          (show src+i+1≤src+n by omega).trans ((le_max_left _ _).trans (le_max_right _ _))
        exact max_le (max_le room hd) hr
      · intro j hj
        by_cases e : j=i
        · subst j
          rw [fields,Function.update_self,untouched _ (by omega)]
        · rw [fields,Function.update_of_ne (by omega),done j (by omega)]
      · intro j hj
        rw [fields,Function.update_of_ne (by omega), untouched j (by omega)]
  obtain ⟨ready,ops,room,frame,done,untouched⟩ := loop n le_rfl
  simp only [Nat.sub_self] at ready
  obtain ⟨out,st,f,ops',space,frame'⟩ := copy_finish fetch (time+2+6*n) (src+n) (dst+n) ready
  refine ⟨out,st,ops'.trans ops,space ▸ room,copyNaturalFrame_trans frame frame',?_,?_⟩
  · intro i hi
    rw [f,done i hi]
  · intro i hi
    rw [f,untouched i hi]

end ANTLocal.Ch20.FrobeniusMachine.IPTInput
end

@[expose] public section
namespace ANTLocal.Ch20.FrobeniusMachine.IPTInput
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM

/-- Decide whether the outer loop should issue another Frobenius test. -/
def testGuardCode (entry advance finish : ℕ) : Program :=
  [.natConst 46 0, .branchNatEq 47 46 finish (entry+2),
    .branchNatEq 44 46 finish advance]

/-- A failed comparison exits immediately. A successful comparison reaches the
next test exactly when the saved count is positive. -/
theorem testGuard_correct {F : Type*} [Ring F] (code : Program) (input : Input F)
    (t entry advance finish left : ℕ) (b : Bool)
    (fetch : ∀ j<3, code[entry+j]? = (testGuardCode entry advance finish)[j]?)
    (pc : (run code input t).pc=entry) (status : (run code input t).status=.running)
    (r44 : (run code input t).naturals 44=left) (r47 : (run code input t).naturals 47=b.toNat) :
    let s := run code input t
    let z := run code input (t+if b then 3 else 2)
    z.pc=(if b=true ∧ 0<left then advance else finish) ∧ z.status=.running ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace ∧ z.fields=s.fields ∧
      z.naturals=Function.update s.naturals 46 0 := by
  have h0 : code[entry]?=some (.natConst 46 0) := by simpa [testGuardCode] using fetch 0 (by decide)
  have h1 : code[entry+1]?=some (.branchNatEq 47 46 finish (entry+2)) := fetch 1 (by decide)
  have h2 : code[entry+2]?=some (.branchNatEq 44 46 finish advance) := fetch 2 (by decide)
  cases b <;> simp only [Bool.false_eq_true, Bool.toNat_false, Bool.toNat_true, if_false,
    if_true, and_false, true_and, false_and] at r47 ⊢
  · simp [run,step,pc,status,h0,h1,nextNat,r47]
  · by_cases h : left=0
    · simp [run,step,pc,status,h0,h1,h2,nextNat,r44,r47,h,Nat.add_assoc]
    · simp [run,step,pc,status,h0,h1,h2,nextNat,r44,r47,h,Nat.pos_of_ne_zero h,Nat.add_assoc]

/-- Preserve the comparison result before the next power block and decrease the
number of remaining comparisons. -/
def advanceCounterCode (guard : ℕ) : Program :=
  [.natConst 46 0,.natConst 45 1,.natAdd 47 2 46,.natSub 44 44 45,.jump guard]

theorem advanceCounter_correct {F : Type*} [Ring F] (code : Program) (input : Input F)
    (t entry guard left : ℕ) (b : Bool)
    (fetch : ∀ j<5, code[entry+j]? = (advanceCounterCode guard)[j]?)
    (pc : (run code input t).pc=entry) (status : (run code input t).status=.running)
    (r44 : (run code input t).naturals 44=left) (r2 : (run code input t).naturals 2=b.toNat) :
    let s := run code input t
    let z := run code input (t+5)
    z.pc=guard ∧ z.status=.running ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace=s.fieldSpace ∧ z.fields=s.fields ∧
      z.naturals 44=left-1 ∧ z.naturals 47=b.toNat ∧
      (∀ i, i≠44 → i≠45 → i≠46 → i≠47 → z.naturals i=s.naturals i) := by
  have h0 : code[entry]?=some (.natConst 46 0) := by simpa [advanceCounterCode] using fetch 0 (by decide)
  have h1 : code[entry+1]?=some (.natConst 45 1) := fetch 1 (by decide)
  have h2 : code[entry+2]?=some (.natAdd 47 2 46) := fetch 2 (by decide)
  have h3 : code[entry+3]?=some (.natSub 44 44 45) := fetch 3 (by decide)
  have h4 : code[entry+4]?=some (.jump guard) := fetch 4 (by decide)
  simp only [run]
  simp [step,pc,status,h0,h1,h2,h3,h4,nextNat,r44,r2,Nat.add_assoc]
  intro i a b' c d
  simp only [Function.update_of_ne a,Function.update_of_ne b',Function.update_of_ne c,
    Function.update_of_ne d]

/-- Emit the computed Boolean with zero field outputs using the actual
FieldRAM output protocol. -/
def finishCode : Program :=
  [.natConst 0 1,.natConst 1 0,.natAdd 2 47 1,.halt]

theorem finish_correct {F : Type*} [Ring F] (code : Program) (input : Input F)
    (t entry : ℕ) (b : Bool)
    (fetch : ∀ j<4, code[entry+j]? = finishCode[j]?)
    (pc : (run code input t).pc=entry) (status : (run code input t).status=.running)
    (r47 : (run code input t).naturals 47=b.toNat) :
    let s := run code input t
    let z := run code input (t+4)
    z.status=.done ∧ readOutput z=⟨[b.toNat],[]⟩ ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  have h0 : code[entry]?=some (.natConst 0 1) := by simpa [finishCode] using fetch 0 (by decide)
  have h1 : code[entry+1]?=some (.natConst 1 0) := fetch 1 (by decide)
  have h2 : code[entry+2]?=some (.natAdd 2 47 1) := fetch 2 (by decide)
  have h3 : code[entry+3]?=some .halt := fetch 3 (by decide)
  simp only [run]
  simp [step,pc,status,h0,h1,h2,h3,nextNat,r47,Nat.add_assoc,readOutput,List.ofFn_succ]

end ANTLocal.Ch20.FrobeniusMachine.IPTInput
end

@[expose] public section
noncomputable section
namespace ANTLocal.Ch20.IPTAssembly

open Polynomial ANTLocal.Computation
open scoped BigOperators



private theorem bool_ext_true {a b : Bool}
    (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

section Source

variable {F : Type*} [Field F] [DecidableEq F]

def frobeniusStep (q : ℕ) (f r : F[X]) : F[X] :=
  (r ^ q) %ₘ f

def gcdBit (f r : F[X]) : Bool :=
  decide ((EuclideanDomain.gcd (r - X) f).natDegree = 0)

/-- Only the successful branch makes a recursive call.  In particular, a
failed gcd test does not evaluate any subsequent Frobenius update or gcd. -/
def earlyLoop (q : ℕ) (f : F[X]) : ℕ → F[X] → Bool
  | 0, _ => true
  | n + 1, r =>
      let r' := frobeniusStep q f r
      if gcdBit f r' = true then earlyLoop q f n r' else false

theorem earlyLoop_exit (q : ℕ) (f r : F[X]) (n : ℕ)
    (h : gcdBit f (frobeniusStep q f r) ≠ true) :
    earlyLoop q f (n + 1) r = false := by
  simp only [earlyLoop, if_neg h]

theorem earlyLoop_continue (q : ℕ) (f r : F[X]) (n : ℕ)
    (h : gcdBit f (frobeniusStep q f r) = true) :
    earlyLoop q f (n + 1) r =
      earlyLoop q f n (frobeniusStep q f r) := by
  simp only [earlyLoop, if_pos h]

/-- The accumulator is the actual repeated, reduced Frobenius residue.
The right side is the complete specification. -/
theorem earlyLoop_residue_true_iff (q : ℕ) (f : F[X]) (k n : ℕ) :
    earlyLoop q f n (iptFrobeniusResidue q f k) = true ↔
      ∀ j, j < n →
        gcdBit f (iptFrobeniusResidue q f (k + j + 1)) = true := by
  induction n generalizing k with
  | zero =>
      simp [earlyLoop]
  | succ n ih =>
      change
        (if gcdBit f (iptFrobeniusResidue q f (k + 1)) = true then
          earlyLoop q f n (iptFrobeniusResidue q f (k + 1))
        else false) = true ↔ _
      by_cases hb :
          gcdBit f (iptFrobeniusResidue q f (k + 1)) = true
      · rw [if_pos hb, ih]
        constructor
        · intro h j hj
          cases j with
          | zero =>
              simpa using hb
          | succ j =>
              have hh := h j (by omega)
              simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hh
        · intro h j hj
          have hh := h (j + 1) (by omega)
          simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hh
      · rw [if_neg hb]
        constructor
        · intro h
          cases h
        · intro h
          exact (hb (by simpa using h 0 (by omega))).elim

variable [Fintype F]

def earlyVerdict (f : F[X]) : Bool :=
  earlyLoop (Fintype.card F) f (f.natDegree / 2)
    (iptFrobeniusResidue (Fintype.card F) f 0)

/-- This stronger equality does not require monicity. -/
theorem earlyVerdict_eq_algebra (f : F[X]) :
    earlyVerdict f = iptAlgebraVerdict f := by
  apply bool_ext_true
  change
    earlyLoop (Fintype.card F) f (f.natDegree / 2)
      (iptFrobeniusResidue (Fintype.card F) f 0) = true ↔
      iptAlgebraVerdict f = true
  rw [earlyLoop_residue_true_iff]
  simp only [iptAlgebraVerdict, List.all_eq_true, List.mem_range,
    gcdBit, Nat.zero_add]

theorem earlyVerdict_eq_true_iff {f : F[X]}
    (hf : f.Monic) (hd : 0 < f.natDegree) :
    earlyVerdict f = true ↔ Irreducible f := by
  rw [earlyVerdict_eq_algebra]
  exact iptAlgebraVerdict_eq_true_iff hf hd

/-- The list specification is equivalently a fold over the finite index type. -/
theorem earlyVerdict_eq_finAll (f : F[X]) :
    earlyVerdict f =
      decide (∀ i : Fin (f.natDegree / 2),
        gcdBit f
          (iptFrobeniusResidue (Fintype.card F) f (i.val + 1)) = true) := by
  apply bool_ext_true
  rw [earlyVerdict_eq_algebra]
  simp only [iptAlgebraVerdict, List.all_eq_true, List.mem_range,
    gcdBit, decide_eq_true_eq]
  constructor
  · intro h i
    exact h i.val i.isLt
  · intro h k hk
    exact h ⟨k, hk⟩

end Source

/-! ## Actual run-prefix segments and their exact additive charges -/

section Segments

variable {F : Type*} [Ring F]

/-- Both endpoints belong to one actual run of `code` on `input`.
`charge` is an equality of measured counters, not an annotation attached
to an abstract answer.  `ticks` counts actual run fuel. -/
structure Segment (code : FieldRAM.Program) (input : FieldRAM.Input F)
    (clock ticks charge : ℕ) (before after : FieldRAM.State F) : Prop where
  start : FieldRAM.run code input clock = before
  finish : FieldRAM.run code input (clock + ticks) = after
  charged : after.fieldOps = before.fieldOps + charge

/-- The complete finite sequence of actual run-prefix states in a segment.
No arbitrary state-transition relation is substituted for FieldRAM execution. -/
def Segment.trace
    {code : FieldRAM.Program} {input : FieldRAM.Input F}
    {clock ticks charge : ℕ} {s t : FieldRAM.State F}
    (_h : Segment code input clock ticks charge s t) :
    Fin (ticks + 1) → FieldRAM.State F :=
  fun i => FieldRAM.run code input (clock + i.val)

theorem Segment.trace_first
    {code : FieldRAM.Program} {input : FieldRAM.Input F}
    {clock ticks charge : ℕ} {s t : FieldRAM.State F}
    (h : Segment code input clock ticks charge s t) :
    h.trace ⟨0, by omega⟩ = s := by
  simpa [Segment.trace] using h.start

theorem Segment.trace_last
    {code : FieldRAM.Program} {input : FieldRAM.Input F}
    {clock ticks charge : ℕ} {s t : FieldRAM.State F}
    (h : Segment code input clock ticks charge s t) :
    h.trace ⟨ticks, by omega⟩ = t := by
  simpa [Segment.trace] using h.finish

theorem Segment.trans
    {code : FieldRAM.Program} {input : FieldRAM.Input F}
    {clock a b ca cb : ℕ} {s t u : FieldRAM.State F}
    (h₁ : Segment code input clock a ca s t)
    (h₂ : Segment code input (clock + a) b cb t u) :
    Segment code input clock (a + b) (ca + cb) s u := by
  refine ⟨h₁.start, ?_, ?_⟩
  · simpa [Nat.add_assoc] using h₂.finish
  · rw [h₂.charged, h₁.charged]
    omega

end Segments

section Assembly

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def iptInput (f : F[X]) : FieldRAM.Input F :=
  polynomialInput [Fintype.card F] [f]

def opUnit (K : ℕ) (f : F[X]) : ℕ :=
  K * f.natDegree ^ 2 * Nat.size (Fintype.card F)

/-- A concrete two-bank data layout.  `Ready` in the kernel contract may
add program-counter, scratch-register, and other control invariants. -/
structure DataFrame (f : F[X]) (k : ℕ) (r : F[X]) (b : Bool)
    (s : FieldRAM.State F) : Prop where
  cardinal : s.naturals 14 = Fintype.card F
  degree : s.naturals 17 = f.natDegree
  iteration : s.naturals 44 = f.natDegree / 2 - k
  verdict : s.naturals 47 = b.toNat
  modulus :
    ∀ i : Fin (f.natDegree + 1), s.fields i.val = f.coeff i.val
  residue :
    ∀ i : Fin f.natDegree,
      s.fields (f.natDegree + 1 + i.val) = r.coeff i.val
  residue_degree : r.natDegree ≤ f.natDegree

/--
Required *actual instruction* kernels for one fixed ambient program.

* `entry` includes input decoding and the initial reduction of `X`.
* `advance` includes repeated-squaring modular powering, gcd, unit testing,
  all packing/unpacking, and the control transfer to the next ready state.
* `finish` includes the output protocol and halting.
* Every segment has actual fuel, exact measured field-operation increments,
  and a finite run-prefix trace (`Segment.trace`).
* The workspace premise concerns the machine's measured high-water mark.
* `advance` is required only at a successful, nonterminal loop header.
  `finish` is required only after failure or after the last successful test.

-/
structure InstructionKernels
    (code : FieldRAM.Program) (f : F[X]) (K T : ℕ) where
  Ready : ℕ → F[X] → Bool → FieldRAM.State F → Prop

  frame :
    ∀ k r b s, Ready k r b s →
      DataFrame f k r b s ∧
        s.fieldSpace ≤ (iptInput f).fields.length + K * (f.natDegree + 1)^2

  entry :
    ∃ ticks charge s,
      ticks ≤ T ∧
      charge ≤ opUnit K f ∧
      FieldRAM.run code (iptInput f) ticks = s ∧
      s.fieldOps = charge ∧
      Ready 0 (iptFrobeniusResidue (Fintype.card F) f 0) true s

  advance :
    ∀ (clock k : ℕ) (r : F[X]) (s : FieldRAM.State F),
      k < f.natDegree / 2 →
      Ready k r true s →
      FieldRAM.run code (iptInput f) clock = s →
      ∃ ticks charge t,
        Segment code (iptInput f) clock ticks charge s t ∧
        ticks ≤ T ∧
        charge ≤ opUnit K f ∧
        Ready (k + 1) (frobeniusStep (Fintype.card F) f r)
          (gcdBit f (frobeniusStep (Fintype.card F) f r)) t

  finish :
    ∀ (clock k : ℕ) (r : F[X]) (b : Bool) (s : FieldRAM.State F),
      (b = false ∨ k = f.natDegree / 2) →
      Ready k r b s →
      FieldRAM.run code (iptInput f) clock = s →
      ∃ ticks charge t,
        Segment code (iptInput f) clock ticks charge s t ∧
        ticks ≤ T ∧
        charge ≤ opUnit K f ∧
        t.status = .done ∧
        FieldRAM.readOutput t = ⟨[b.toNat], []⟩ ∧
        t.fieldSpace ≤ (iptInput f).fields.length + K * (f.natDegree + 1)^2

/-- Inductive assembly invariant.  The returned charge is exact, and bounded
by the number of remaining updates plus one finalization.  A failed test goes directly to `finish`. -/
theorem loop_segment
    {code : FieldRAM.Program} {f : F[X]} {K T : ℕ}
    (H : InstructionKernels code f K T) (n : ℕ) :
    ∀ (k : ℕ) (r : F[X]) (s : FieldRAM.State F) (clock : ℕ),
      k + n = f.natDegree / 2 →
      H.Ready k r true s →
      FieldRAM.run code (iptInput f) clock = s →
      ∃ ticks charge t,
        Segment code (iptInput f) clock ticks charge s t ∧
        ticks ≤ (n + 1) * T ∧
        charge ≤ (n + 1) * opUnit K f ∧
        t.status = .done ∧
        FieldRAM.readOutput t =
          ⟨[(earlyLoop (Fintype.card F) f n r).toNat], []⟩ ∧
        t.fieldSpace ≤ (iptInput f).fields.length + K * (f.natDegree + 1)^2 := by
  induction n with
  | zero =>
      intro k r s clock hcount hready hrun
      obtain ⟨a, c, t, hseg, ha, hc, hdone, hout, hspace⟩ :=
        H.finish clock k r true s (Or.inr (by omega)) hready hrun
      refine ⟨a, c, t, hseg, ?_, ?_, hdone, ?_, hspace⟩
      · simpa using ha
      · simpa using hc
      · simpa only [earlyLoop] using hout
  | succ n ih =>
      intro k r s clock hcount hready hrun
      obtain ⟨a₁, c₁, t, h₁, ha₁, hc₁, hready₁⟩ :=
        H.advance clock k r s (by omega) hready hrun
      let r' := frobeniusStep (Fintype.card F) f r
      change H.Ready (k + 1) r' (gcdBit f r') t at hready₁
      by_cases hb : gcdBit f r' = true
      · rw [hb] at hready₁
        obtain ⟨a₂, c₂, u, h₂, ha₂, hc₂, hdone, hout, hspace⟩ :=
          ih (k + 1) r' t (clock + a₁) (by omega) hready₁ h₁.finish
        have hval :
            earlyLoop (Fintype.card F) f (n + 1) r =
              earlyLoop (Fintype.card F) f n r' := by
          change
            (if gcdBit f r' = true then
              earlyLoop (Fintype.card F) f n r' else false) = _
          exact if_pos hb
        refine ⟨a₁ + a₂, c₁ + c₂, u, h₁.trans h₂, ?_, ?_,
          hdone, ?_, hspace⟩
        · nlinarith
        · nlinarith
        · simpa only [hval] using hout
      · have hb₀ : gcdBit f r' = false := by
          cases e : gcdBit f r' <;> simp_all
        rw [hb₀] at hready₁
        obtain ⟨a₂, c₂, u, h₂, ha₂, hc₂, hdone, hout, hspace⟩ :=
          H.finish (clock + a₁) (k + 1) r' false t
            (Or.inl rfl) hready₁ h₁.finish
        have hval :
            earlyLoop (Fintype.card F) f (n + 1) r = false := by
          change
            (if gcdBit f r' = true then
              earlyLoop (Fintype.card F) f n r' else false) = false
          exact if_neg hb
        refine ⟨a₁ + a₂, c₁ + c₂, u, h₁.trans h₂, ?_, ?_,
          hdone, ?_, hspace⟩
        · nlinarith [Nat.zero_le (n * T)]
        · nlinarith [Nat.zero_le (n * opUnit K f)]
        · simpa only [hval] using hout

/--
Actual execution with measured counters.

The cubic expression is an exact *upper-bound expression*, not an assertion
that every input incurs exactly that many operations.  Exact counter
additivity is supplied by `Segment.charged` and `Segment.trans`.

No lower bound on `Nat.size (card F)` is needed for this accounting argument.
-/
theorem executes_of_instructionKernels
    {code : FieldRAM.Program} {f : F[X]} {K T : ℕ}
    (H : InstructionKernels code f K T) (hd : 0 < f.natDegree) :
    ∃ fuel ops space,
      FieldRAM.Executes code (iptInput f)
        ⟨[(earlyVerdict f).toNat], []⟩ fuel ops space ∧
      fuel ≤ (f.natDegree / 2 + 2) * T ∧
      ops ≤ (3 * K) * f.natDegree^3 * Nat.size (Fintype.card F) ∧
      space ≤ (iptInput f).fields.length +
        (3 * K) * (f.natDegree + 1)^2 := by
  obtain ⟨a₀, c₀, s, ha₀, hc₀, hrun₀, hops₀, hready₀⟩ := H.entry
  obtain ⟨a, c, t, hseg, ha, hc, hdone, hout, hspace⟩ :=
    loop_segment H (f.natDegree / 2) 0
      (iptFrobeniusResidue (Fintype.card F) f 0) s a₀
      (by omega) hready₀ hrun₀

  have hcount : f.natDegree / 2 + 2 ≤ 3 * f.natDegree := by
    omega

  have hop :
      c₀ + c ≤ (3 * K) * f.natDegree^3 *
        Nat.size (Fintype.card F) := by
    calc
      c₀ + c ≤ (f.natDegree / 2 + 2) * opUnit K f := by
        nlinarith
      _ ≤ (3 * f.natDegree) * opUnit K f :=
        Nat.mul_le_mul_right (opUnit K f) hcount
      _ = (3 * K) * f.natDegree^3 *
          Nat.size (Fintype.card F) := by
        unfold opUnit
        ring

  have hworkspace :
      t.fieldSpace ≤ (iptInput f).fields.length +
        (3 * K) * (f.natDegree + 1)^2 := by
    calc
      t.fieldSpace ≤ (iptInput f).fields.length +
          K * (f.natDegree + 1)^2 := hspace
      _ ≤ (iptInput f).fields.length +
          (3 * K) * (f.natDegree + 1)^2 := by
        exact Nat.add_le_add_left
          (Nat.mul_le_mul_right ((f.natDegree + 1)^2)
            (by omega : K ≤ 3 * K)) _

  refine ⟨a₀ + a, c₀ + c, t.fieldSpace, ?_, ?_, hop, hworkspace⟩
  · unfold FieldRAM.Executes
    rw [hseg.finish]
    refine ⟨hdone, ?_, ?_, rfl⟩
    · simpa only [earlyVerdict] using hout
    · rw [hseg.charged, hops₀]
  · nlinarith

theorem computesWithWorkspace_of_instructionKernels
    {code : FieldRAM.Program} {f : F[X]} {K T : ℕ}
    (H : InstructionKernels code f K T) (hd : 0 < f.natDegree) :
    FieldRAM.ComputesWithWorkspace code (iptInput f)
      ⟨[(iptAlgebraVerdict f).toNat], []⟩
      ((3 * K) * f.natDegree^3 * Nat.size (Fintype.card F))
      ((3 * K) * (f.natDegree + 1)^2) := by
  obtain ⟨fuel, ops, space, hexec, _htime, hops, hspace⟩ :=
    executes_of_instructionKernels H hd
  unfold FieldRAM.ComputesWithWorkspace FieldRAM.ComputesWithin
  refine ⟨fuel, ops, space, ?_, hops, hspace⟩
  simpa only [earlyVerdict_eq_algebra] using hexec

/--
A conditional assembly result for the supplied code, with `C = 3*K`.

This is NOT `irreducibility_test_algorithm`: it neither constructs `code`
nor discharges `InstructionKernels`.  In particular, modular powering,
ambient-program control flow, framing, and representation conversions
remain actual-instruction obligations in that contract.
-/
theorem conditional_irreducibility_spec
    {code : FieldRAM.Program} {f : F[X]} {K T : ℕ}
    (hK : 0 < K) (hf : f.Monic) (hd : 0 < f.natDegree)
    (H : InstructionKernels code f K T) :
    0 < 3 * K ∧
      ∃ out : FieldRAM.Output F,
        out.fields = [] ∧
        out.naturals = [(iptAlgebraVerdict f).toNat] ∧
        ((out.naturals = [1] ∧ Irreducible f) ∨
          (out.naturals = [0] ∧ ¬ Irreducible f)) ∧
        FieldRAM.ComputesWithWorkspace code
          (polynomialInput [Fintype.card F] [f]) out
          ((3 * K) * f.natDegree^3 * Nat.size (Fintype.card F))
          ((3 * K) * (f.natDegree + 1)^2) := by
  refine ⟨by omega, ?_⟩
  let out : FieldRAM.Output F :=
    ⟨[(iptAlgebraVerdict f).toNat], []⟩
  have hcompute :
      FieldRAM.ComputesWithWorkspace code
        (polynomialInput [Fintype.card F] [f]) out
        ((3 * K) * f.natDegree^3 * Nat.size (Fintype.card F))
        ((3 * K) * (f.natDegree + 1)^2) := by
    simpa only [iptInput, out] using
      computesWithWorkspace_of_instructionKernels H hd
  have hcorrect :
      iptAlgebraVerdict f = true ↔ Irreducible f :=
    iptAlgebraVerdict_eq_true_iff hf hd
  refine ⟨out, rfl, rfl, ?_, hcompute⟩
  by_cases hv : iptAlgebraVerdict f = true
  · exact Or.inl ⟨by simp [out, hv], hcorrect.mp hv⟩
  · have hv₀ : iptAlgebraVerdict f = false := by
      cases e : iptAlgebraVerdict f <;> simp_all
    exact Or.inr
      ⟨by simp [out, hv₀], fun hi => hv (hcorrect.mpr hi)⟩

end Assembly

end ANTLocal.Ch20.IPTAssembly

end
end

@[expose] public section
namespace ANTLocal.Ch20.IPTCost

open Polynomial ANTLocal.Computation.FieldRAM
open scoped BigOperators



/-- The actual increase in the field-operation counter between two endpoints. -/
noncomputable def ramCharge {F : Type*} [Field F] (code : Program) (input : Input F)
    (start finish : ℕ) : ℕ :=
  (run code input finish).fieldOps - (run code input start).fieldOps

theorem ramCharge_of_trace {F : Type*} [Field F]
    (code : Program) (input : Input F) (start finish cost : ℕ)
    (trace : (run code input finish).fieldOps =
      (run code input start).fieldOps + cost) :
    ramCharge code input start finish = cost := by
  unfold ramCharge
  rw [trace]
  omega

/-- This also works when the supplied endpoints are not ordered. -/
theorem ramCharge_triangle {F : Type*} [Field F]
    (code : Program) (input : Input F) (a b c : ℕ) :
    ramCharge code input a c ≤
      ramCharge code input a b + ramCharge code input b c := by
  unfold ramCharge
  omega

/-- An executable scan of the charges at exactly `0, ..., count - 1`. -/
noncomputable def fieldChargeScan {F : Type*} [Field F]
    (code : Program) (input : Input F) (cut : ℕ → ℕ) (count : ℕ) : ℕ :=
  ((List.range count).map fun i =>
    ramCharge code input (cut i) (cut (i + 1))).sum

private theorem range_map_sum (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp [List.range_succ, Finset.sum_range_succ, ih]

theorem fieldChargeScan_eq_sum {F : Type*} [Field F]
    (code : Program) (input : Input F) (cut : ℕ → ℕ) (count : ℕ) :
    fieldChargeScan code input cut count =
      ∑ i ∈ Finset.range count,
        ramCharge code input (cut i) (cut (i + 1)) := by
  exact range_map_sum _ _

private theorem endpoint_sub_le_sum (a : ℕ → ℕ) (n : ℕ) :
    a n - a 0 ≤ ∑ i ∈ Finset.range n, (a (i + 1) - a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [Finset.sum_range_succ]
      have triangle :
          a (n + 1) - a 0 ≤
            (a n - a 0) + (a (n + 1) - a n) := by
        omega
      omega

theorem ramCharge_le_scan {F : Type*} [Field F]
    (code : Program) (input : Input F) (cut : ℕ → ℕ) (count : ℕ) :
    ramCharge code input (cut 0) (cut count) ≤
      fieldChargeScan code input cut count := by
  rw [fieldChargeScan_eq_sum]
  exact endpoint_sub_le_sum
    (fun i => (run code input (cut i)).fieldOps) count

theorem fieldChargeScan_le {F : Type*} [Field F]
    (code : Program) (input : Input F) (cut : ℕ → ℕ) (count cap : ℕ)
    (step : ∀ i, i < count →
      ramCharge code input (cut i) (cut (i + 1)) ≤ cap) :
    fieldChargeScan code input cut count ≤ count * cap := by
  rw [fieldChargeScan_eq_sum]
  calc
    (∑ i ∈ Finset.range count,
        ramCharge code input (cut i) (cut (i + 1))) ≤
        ∑ _i ∈ Finset.range count, cap := by
      apply Finset.sum_le_sum
      intro i hi
      exact step i (Finset.mem_range.mp hi)
    _ = count * cap := by simp

def remainderCharge (divisorDegree paddedWidth : ℕ) : ℕ :=
  2 * divisorDegree * (paddedWidth - divisorDegree)

/--
There is one charged interval for each significant bit. The hypotheses are
about the actual counter differences of those intervals.
-/
theorem logarithmic_powering_charge {F : Type*} [Field F]
    (code : Program) (input : Input F) (cut : ℕ → ℕ) (d q : ℕ)
    (bitTrace : ∀ i : Fin (Nat.size q),
      ramCharge code input (cut i.val) (cut (i.val + 1)) ≤ 8 * d ^ 2) :
    ramCharge code input (cut 0) (cut (Nat.size q)) ≤
        fieldChargeScan code input cut (Nat.size q) ∧
      fieldChargeScan code input cut (Nat.size q) ≤
        8 * d ^ 2 * Nat.size q := by
  refine ⟨ramCharge_le_scan code input cut (Nat.size q), ?_⟩
  calc
    fieldChargeScan code input cut (Nat.size q) ≤
        Nat.size q * (8 * d ^ 2) := by
      apply fieldChargeScan_le
      intro i hi
      exact bitTrace ⟨i, hi⟩
    _ = 8 * d ^ 2 * Nat.size q := Nat.mul_comm _ _

theorem remainderCharge_add_padding (d width padding : ℕ) (hd : d ≤ width) :
    remainderCharge d (width + padding) =
      remainderCharge d width + 2 * d * padding := by
  have sub : width + padding - d = (width - d) + padding := by omega
  simp only [remainderCharge, sub]
  ring

/--
Even a zero dividend may be stored in a padded buffer. At the minimal legal
width `d` the kernel costs zero; each further slot costs `2*d`.
-/
theorem remainderCharge_base_padding (d padding : ℕ) :
    remainderCharge d (d + padding) = 2 * d * padding := by
  have sub : d + padding - d = padding := by omega
  simp [remainderCharge, sub]

/-- The potential is sharp for consecutive positive degree drops. -/
def degreePotential (d : ℕ) : ℕ :=
  2 * d * (d - 1)

/--
The `+1` is essential: the dividend's unpadded coefficient width is `a+1`,
whereas `b` is the divisor's degree, not its coefficient width.
-/
theorem strict_degree_remainder_charge (a b : ℕ) (drop : b < a) :
    remainderCharge b (a + 1) + degreePotential b ≤ degreePotential a := by
  by_cases hb : b = 0
  · simp [hb, remainderCharge, degreePotential]
  · have sum : (a + 1 - b) + (b - 1) = a := by omega
    have bound : b ≤ a - 1 := by omega
    calc
      remainderCharge b (a + 1) + degreePotential b =
          2 * b * ((a + 1 - b) + (b - 1)) := by
        simp only [remainderCharge, degreePotential]
        ring
      _ = 2 * b * a := by rw [sum]
      _ = (2 * a) * b := by ring
      _ ≤ (2 * a) * (a - 1) := Nat.mul_le_mul_left _ bound
      _ = degreePotential a := rfl

private theorem sum_potential (cost potential extra : ℕ → ℕ) (n : ℕ) :
    (∀ i, i < n →
      cost i + potential (i + 1) ≤ potential i + extra i) →
    (∑ i ∈ Finset.range n, cost i) + potential n ≤
      potential 0 + ∑ i ∈ Finset.range n, extra i := by
  induction n with
  | zero =>
      intro h
      simp
  | succ n ih =>
      intro h
      have prev := ih (fun i hi => h i (by omega))
      have last := h n (by omega)
      simp only [Finset.sum_range_succ]
      omega

/-- The finite strict-degree trace has at most its initial degree many edges. -/
theorem strict_degree_trace_length (degree : ℕ → ℕ) (n : ℕ)
    (drop : ∀ i : Fin n, degree (i.val + 1) < degree i.val) :
    n + degree n ≤ degree 0 := by
  have h := sum_potential (fun _ => 1) degree (fun _ => 0) n
    (by
      intro i hi
      have hd := drop (⟨i, hi⟩ : Fin n)
      dsimp only at hd
      omega)
  simpa using h

/--
Amortized monic long division over an actual finite run trace.

The exact index set is `Fin n`. Padding is retained as the weighted sum
`∑ i < n, 2 * degree (i+1) * padding i`.
-/
theorem shrinking_padded_gcd_charge {F : Type*} [Field F]
    (code : Program) (input : Input F)
    (cut degree padding : ℕ → ℕ) (n : ℕ)
    (drop : ∀ i : Fin n, degree (i.val + 1) < degree i.val)
    (step : ∀ i : Fin n,
      ramCharge code input (cut i.val) (cut (i.val + 1)) ≤
        remainderCharge (degree (i.val + 1))
          (degree i.val + 1 + padding i.val)) :
    ramCharge code input (cut 0) (cut n) + degreePotential (degree n) ≤
      degreePotential (degree 0) +
        ∑ i ∈ Finset.range n, 2 * degree (i + 1) * padding i := by
  have eachStep :
      ∀ i, i < n →
        ramCharge code input (cut i) (cut (i + 1)) +
            degreePotential (degree (i + 1)) ≤
          degreePotential (degree i) + 2 * degree (i + 1) * padding i := by
    intro i hi
    have hd := drop (⟨i, hi⟩ : Fin n)
    have hc := step (⟨i, hi⟩ : Fin n)
    dsimp only at hd hc
    have hp := strict_degree_remainder_charge
      (degree i) (degree (i + 1)) hd
    have paddingExact := remainderCharge_add_padding
      (degree (i + 1)) (degree i + 1) (padding i) (by omega)
    rw [paddingExact] at hc
    omega
  have summed := sum_potential
    (fun i => ramCharge code input (cut i) (cut (i + 1)))
    (fun i => degreePotential (degree i))
    (fun i => 2 * degree (i + 1) * padding i) n eachStep
  have endpoints := ramCharge_le_scan code input cut n
  rw [fieldChargeScan_eq_sum] at endpoints
  omega

theorem shrinking_gcd_charge {F : Type*} [Field F]
    (code : Program) (input : Input F) (cut degree : ℕ → ℕ) (n : ℕ)
    (drop : ∀ i : Fin n, degree (i.val + 1) < degree i.val)
    (step : ∀ i : Fin n,
      ramCharge code input (cut i.val) (cut (i.val + 1)) ≤
        remainderCharge (degree (i.val + 1)) (degree i.val + 1)) :
    ramCharge code input (cut 0) (cut n) + degreePotential (degree n) ≤
      degreePotential (degree 0) := by
  simpa using shrinking_padded_gcd_charge
    code input cut degree (fun _ => 0) n drop
    (fun i => by simpa using step i)

theorem degreePotential_completion (d : ℕ) :
    2 * d + degreePotential d = 2 * d ^ 2 := by
  by_cases hd : d = 0
  · simp [hd, degreePotential]
  · have sub : d - 1 + 1 = d := by omega
    calc
      2 * d + degreePotential d = 2 * d * ((d - 1) + 1) := by
        simp only [degreePotential]
        ring
      _ = 2 * d * d := by rw [sub]
      _ = 2 * d ^ 2 := by ring

/--
An initial equal-degree division costs at most `2*D`. After it, strict degree
drops telescope to give the quadratic bound `2*D^2`, including the final
potential. No bound on the number of divisions is needed as an extra premise.
-/
theorem equal_head_then_shrinking_gcd_charge {F : Type*} [Field F]
    (code : Program) (input : Input F) (start : ℕ)
    (cut degree : ℕ → ℕ) (n : ℕ)
    (head : ramCharge code input start (cut 0) ≤ 2 * degree 0)
    (drop : ∀ i : Fin n, degree (i.val + 1) < degree i.val)
    (step : ∀ i : Fin n,
      ramCharge code input (cut i.val) (cut (i.val + 1)) ≤
        remainderCharge (degree (i.val + 1)) (degree i.val + 1)) :
    ramCharge code input start (cut n) + degreePotential (degree n) ≤
      2 * (degree 0) ^ 2 := by
  have tail := shrinking_gcd_charge code input cut degree n drop step
  have triangle := ramCharge_triangle code input start (cut 0) (cut n)
  have completion := degreePotential_completion (degree 0)
  omega

/-! ### Exact budgets for the repeated Frobenius/GCD tests -/

/-- The quadratic counter bound of the packed dense GCD program. -/
def denseGcdCount (n : ℕ) : ℕ :=
  (2 * n + 4) * (2 * n) + n + 1

/--
One test: powering, dense GCD, two coefficient buffers, subtraction of `X`,
and a unit scan of at most `d+1` field entries.
-/
def testBudget (d q : ℕ) : ℕ :=
  8 * d ^ 2 * Nat.size q +
    denseGcdCount (d + 1) + 2 * (d + 1) + 1 + (d + 1)

theorem testBudget_le (d q : ℕ) (hd : 0 < d) (hq : 0 < Nat.size q) :
    testBudget d q ≤ 50 * d ^ 2 * Nat.size q := by
  have hd1 : 1 ≤ d := by omega
  have hq1 : 1 ≤ Nat.size q := by omega
  have square : d ≤ d ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul_left d hd1
  have logarithm : d ^ 2 ≤ d ^ 2 * Nat.size q := by
    simpa using Nat.mul_le_mul_left (d ^ 2) hq1
  dsimp [testBudget, denseGcdCount]
  nlinarith

/--
The concrete natural-number sum, with exactly `d / 2` iterations.
The fixed constant is `25`; no real-valued asymptotic arithmetic is used.
-/
theorem concrete_loop_budget (d q : ℕ) (hd : 0 < d) (hq : 0 < Nat.size q) :
    (∑ _i ∈ Finset.range (d / 2), testBudget d q) ≤
      25 * d ^ 3 * Nat.size q := by
  have half : 2 * (d / 2) ≤ d := by omega
  calc
    (∑ _i ∈ Finset.range (d / 2), testBudget d q) =
        (d / 2) * testBudget d q := by simp
    _ ≤ (d / 2) * (50 * d ^ 2 * Nat.size q) :=
      Nat.mul_le_mul_left _ (testBudget_le d q hd hq)
    _ = (2 * (d / 2)) * (25 * d ^ 2 * Nat.size q) := by ring
    _ ≤ d * (25 * d ^ 2 * Nat.size q) :=
      Nat.mul_le_mul_right _ half
    _ = 25 * d ^ 3 * Nat.size q := by ring

/-- Unlike `testBudget`, this retains the actual executable scan of bit charges. -/
noncomputable def chargedTestCap {F : Type*} [Field F]
    (code : Program) (input : Input F) (bits : ℕ → ℕ → ℕ)
    (d q i : ℕ) : ℕ :=
  fieldChargeScan code input (bits i) (Nat.size q) +
    denseGcdCount (d + 1) + 2 * (d + 1) + 1 + (d + 1)

/--
Quantitative composition for repeated finite-field Frobenius/GCD tests.

`stage i` is the start of test `i`; `bits i` gives its bit endpoints.
The four other trace hypotheses charge buffer setup, subtraction of `X`,
the actual dense-GCD interval, and the actual unit-scan interval.

The theorem applies in particular with `q = Fintype.card F`. Its arithmetic
does not require any further property of the field.
-/
theorem frobeniusGcd_loop_charge {F : Type*} [Field F]
    (code : Program) (input : Input F) (d q : ℕ)
    (stage : ℕ → ℕ) (bits : ℕ → ℕ → ℕ)
    (gcdStart gcdFinish : ℕ → ℕ)
    (hd : 0 < d) (hq : 0 < Nat.size q)
    (setup : ∀ i : Fin (d / 2),
      ramCharge code input (stage i.val) (bits i.val 0) ≤ 2 * (d + 1))
    (bitTrace : ∀ i : Fin (d / 2), ∀ j : Fin (Nat.size q),
      ramCharge code input (bits i.val j.val) (bits i.val (j.val + 1)) ≤
        8 * d ^ 2)
    (subtractX : ∀ i : Fin (d / 2),
      ramCharge code input (bits i.val (Nat.size q)) (gcdStart i.val) ≤ 1)
    (gcdTrace : ∀ i : Fin (d / 2),
      ramCharge code input (gcdStart i.val) (gcdFinish i.val) ≤
        denseGcdCount (d + 1))
    (unitScan : ∀ i : Fin (d / 2),
      ramCharge code input (gcdFinish i.val) (stage (i.val + 1)) ≤ d + 1) :
    ramCharge code input (stage 0) (stage (d / 2)) ≤
        (∑ i ∈ Finset.range (d / 2), chargedTestCap code input bits d q i) ∧
      (∑ i ∈ Finset.range (d / 2), chargedTestCap code input bits d q i) ≤
        25 * d ^ 3 * Nat.size q ∧
      ramCharge code input (stage 0) (stage (d / 2)) ≤
        25 * d ^ 3 * Nat.size q := by
  have perTest :
      ∀ i, i < d / 2 →
        ramCharge code input (stage i) (stage (i + 1)) ≤
          chargedTestCap code input bits d q i := by
    intro i hi
    have hs := setup (⟨i, hi⟩ : Fin (d / 2))
    have hx := subtractX (⟨i, hi⟩ : Fin (d / 2))
    have hg := gcdTrace (⟨i, hi⟩ : Fin (d / 2))
    have hu := unitScan (⟨i, hi⟩ : Fin (d / 2))
    have hp := logarithmic_powering_charge code input (bits i) d q
      (fun j => bitTrace (⟨i, hi⟩ : Fin (d / 2)) j)
    dsimp only at hs hx hg hu
    have t₁ := ramCharge_triangle code input
      (stage i) (bits i 0) (bits i (Nat.size q))
    have t₂ := ramCharge_triangle code input
      (stage i) (bits i (Nat.size q)) (gcdStart i)
    have t₃ := ramCharge_triangle code input
      (stage i) (gcdStart i) (gcdFinish i)
    have t₄ := ramCharge_triangle code input
      (stage i) (gcdFinish i) (stage (i + 1))
    have powerEndpoints := hp.1
    unfold chargedTestCap
    omega
  have actual_le_sum :
      ramCharge code input (stage 0) (stage (d / 2)) ≤
        ∑ i ∈ Finset.range (d / 2), chargedTestCap code input bits d q i := by
    have endpoints := ramCharge_le_scan code input stage (d / 2)
    rw [fieldChargeScan_eq_sum] at endpoints
    apply endpoints.trans
    apply Finset.sum_le_sum
    intro i hi
    exact perTest i (Finset.mem_range.mp hi)
  have sum_le_budget :
      (∑ i ∈ Finset.range (d / 2), chargedTestCap code input bits d q i) ≤
        ∑ _i ∈ Finset.range (d / 2), testBudget d q := by
    apply Finset.sum_le_sum
    intro i hi
    have hp := logarithmic_powering_charge code input (bits i) d q
      (fun j => bitTrace
        (⟨i, Finset.mem_range.mp hi⟩ : Fin (d / 2)) j)
    have powerScan := hp.2
    unfold chargedTestCap testBudget
    omega
  have sum_le_final :
      (∑ i ∈ Finset.range (d / 2), chargedTestCap code input bits d q i) ≤
        25 * d ^ 3 * Nat.size q :=
    sum_le_budget.trans (concrete_loop_budget d q hd hq)
  exact ⟨actual_le_sum, sum_le_final, actual_le_sum.trans sum_le_final⟩

end ANTLocal.Ch20.IPTCost
end

@[expose] public section
namespace ANTLocal.Ch20.FrobeniusMachine.IPTInput
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.FrobeniusMachine.PowerControl

/-- The actual canonical input prelude is independent of the field size and
degree. The first power starts at instruction 26. -/
def prelude : Program := setupCode ++ highestMaskCode 18

def preludeFuel (q : ℕ) : ℕ := 18+4+4*(Nat.size q-1)+1

structure InputReady {F : Type*} [Field F] (s : State F) (f : F[X]) (q : ℕ) : Prop where
  pc : s.pc=26
  status : s.status=.running
  free : s.fieldOps=0
  space : s.fieldSpace≤3*f.natDegree+2
  q14 : s.naturals 14=q
  mask15 : s.naturals 15=2^(Nat.size q-1)
  width17 : s.naturals 17=f.natDegree
  acc18 : s.naturals 18=3*f.natDegree+1
  work19 : s.naturals 19=5*f.natDegree+1
  scratch20 : s.naturals 20=9*f.natDegree+1
  base21 : s.naturals 21=f.natDegree+1
  unit22 : s.naturals 22=2*f.natDegree+1
  selector23 : s.naturals 23=4*f.natDegree+1
  out24 : s.naturals 24=7*f.natDegree+1
  remaining44 : s.naturals 44=f.natDegree/2
  modulus : ∀ i≤f.natDegree, s.fields i=f.coeff i
  base : ∀ i<f.natDegree, s.fields (f.natDegree+1+i)=(X : F[X]).coeff i
  unit : ∀ i<f.natDegree, s.fields (2*f.natDegree+1+i)=(1 : F[X]).coeff i
  accumulator : ∀ i<f.natDegree, s.fields (3*f.natDegree+1+i)=(1 : F[X]).coeff i
  cleared : ∀ i<4*f.natDegree, s.fields (5*f.natDegree+1+i)=0

private structure SetupReady {F : Type*} [Field F] (s : State F) (f : F[X]) (q : ℕ) : Prop where
  pc : s.pc=18
  status : s.status=.running
  free : s.fieldOps=0
  space : s.fieldSpace≤3*f.natDegree+2
  fields : s.fields=setupFields (initial (polynomialInput [q] [f])).fields f.natDegree
  q14 : s.naturals 14=q
  width17 : s.naturals 17=f.natDegree
  acc18 : s.naturals 18=3*f.natDegree+1
  work19 : s.naturals 19=5*f.natDegree+1
  scratch20 : s.naturals 20=9*f.natDegree+1
  base21 : s.naturals 21=f.natDegree+1
  unit22 : s.naturals 22=2*f.natDegree+1
  selector23 : s.naturals 23=4*f.natDegree+1
  out24 : s.naturals 24=7*f.natDegree+1
  remaining44 : s.naturals 44=f.natDegree/2

private theorem ready_ofSetupFrame {F : Type*} [Field F] (f : F[X]) (q : ℕ)
    (before after : State F) (hd : 2≤f.natDegree)
    (ready : SetupReady before f q) (pc : after.pc=26)
    (mask : after.naturals 15=2^(Nat.size q-1)) (frame : maskFrame before after) :
    InputReady after f q := by
  have keep (i : ℕ) (h15 : i≠15) (h40 : i≠40) (h42 : i≠42) (h43 : i≠43) :
      after.naturals i = before.naturals i := frame.2.2.2.2 i h15 h40 h42 h43
  have hfields := frame.2.1.trans ready.fields
  obtain ⟨mf,bf,of_,af,cf⟩ := setup_field_banks f hd q
  refine ⟨pc,frame.1.trans ready.status,frame.2.2.1.trans ready.free,?_,
    (keep 14 (by decide) (by decide) (by decide) (by decide)).trans ready.q14,mask,
    (keep 17 (by decide) (by decide) (by decide) (by decide)).trans ready.width17,
    (keep 18 (by decide) (by decide) (by decide) (by decide)).trans ready.acc18,
    (keep 19 (by decide) (by decide) (by decide) (by decide)).trans ready.work19,
    (keep 20 (by decide) (by decide) (by decide) (by decide)).trans ready.scratch20,
    (keep 21 (by decide) (by decide) (by decide) (by decide)).trans ready.base21,
    (keep 22 (by decide) (by decide) (by decide) (by decide)).trans ready.unit22,
    (keep 23 (by decide) (by decide) (by decide) (by decide)).trans ready.selector23,
    (keep 24 (by decide) (by decide) (by decide) (by decide)).trans ready.out24,
    (keep 44 (by decide) (by decide) (by decide) (by decide)).trans ready.remaining44,?_,?_,?_,?_,?_⟩
  · rw [frame.2.2.2.1]
    exact ready.space
  · intro i hi; rw [hfields]; exact mf i hi
  · intro i hi; rw [hfields]; exact bf i hi
  · intro i hi; rw [hfields]; exact of_ i hi
  · intro i hi; rw [hfields]; exact af i hi
  · intro i hi; rw [hfields]; exact cf i hi

private theorem inputAfterMask {F : Type*} [Field F] (f : F[X]) (q : ℕ) (code : Program)
    (time : ℕ) (hd : 2≤f.natDegree) (hq : 0<q)
    (fetch : ∀ j<8, code[18+j]?=(highestMaskCode 18)[j]?)
    (ready : SetupReady (run code (polynomialInput [q] [f]) time) f q) :
    InputReady (run code (polynomialInput [q] [f]) (time+4+4*(Nat.size q-1)+1)) f q := by
  obtain ⟨pc,mask,frame⟩ := highestMask_correct fetch q time hq ready.pc ready.status ready.q14
  exact ready_ofSetupFrame f q _ _ hd ready pc mask frame

/-- The standard coefficient encoding really reaches the first modular
power with the initialized modulus, base, unit, accumulator and mask. -/
theorem prelude_correct {F : Type*} [Field F] (f : F[X]) (q : ℕ) (suffix : Program)
    (hd : 2≤f.natDegree) (hq : 0<q) :
    InputReady (run (prelude++suffix) (polynomialInput [q] [f]) (preludeFuel q)) f q := by
  let code := prelude++suffix
  let input := polynomialInput [q] [f]
  let d := f.natDegree
  have setup : ∀ j < 18, code[0+j]?=setupCode[j]? := by
    intro j hj
    change (setupCode ++ highestMaskCode 18 ++ suffix)[0+j]?=setupCode[j]?
    simp only [List.append_assoc,Nat.zero_add]
    rw [List.getElem?_append_left (show j<setupCode.length from hj)]
  have mask : ∀ j < 8, code[18+j]?=(highestMaskCode 18)[j]? := by
    intro j hj
    change (setupCode ++ highestMaskCode 18 ++ suffix)[18+j]?=(highestMaskCode 18)[j]?
    rw [List.append_assoc,List.getElem?_append_right (show setupCode.length≤18+j from by
      change 18≤18+j; omega)]
    change (highestMaskCode 18 ++ suffix)[18+j-18]?=(highestMaskCode 18)[j]?
    rw [Nat.add_sub_cancel_left,List.getElem?_append_left (show j<(highestMaskCode 18).length from hj)]
  obtain ⟨headerq,headerd,inSpace,_⟩ := setup_input_headers q f
  have s0 : (run code input 0).fieldOps = 0 := rfl
  have cap0 : (run code input 0).fieldSpace ≤ 3*d+2 := by
    change (initial input).fieldSpace ≤ 3*d+2
    rw [show (initial input).fieldSpace=d+1 from inSpace]
    omega
  have setupTrace := setup_executes code input 0 0 d q (by omega) setup rfl rfl headerq headerd
  simp only [Nat.zero_add] at setupTrace
  obtain ⟨pc,live,free,space,fields,n14,n17,n18,n19,n20,n21,n22,n23,n24,n44⟩ := setupTrace
  have prepared : SetupReady (run code input 18) f q :=
    ⟨pc,live,free.trans s0,space.trans (max_le cap0 le_rfl),fields,n14,n17,n18,n19,n20,n21,n22,n23,n24,n44⟩
  exact inputAfterMask f q code 18 hd hq mask prepared

end ANTLocal.Ch20.FrobeniusMachine.IPTInput
end

@[expose] public section
namespace ANTLocal.Ch20.FrobeniusMachine.IPTInput
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM

/-- The first Frobenius update starts on the standard theorem input. Its
continuation follows the prelude and the fixed-size binary power block. -/
def firstFrobeniusCode : Program :=
  prelude ++ modularPowerCode 26

def firstFrobeniusFuel (d q : ℕ) : ℕ :=
  preludeFuel q + Nat.size q * powerRoundFuel d + 2

private theorem power_regs_ofInputReady {F : Type*} [Field F] (f : F[X]) (q : ℕ)
    (s : State F) (hq : 0 < q) (ready : InputReady s f q) :
    PowerRegs s f.natDegree q (powerMask (Nat.size q)) := by
  have mask_eq : powerMask (Nat.size q) = 2 ^ (Nat.size q - 1) := by
    cases e : Nat.size q with
    | zero => have h := Nat.size_pos.mpr hq; omega
    | succ n => simp [powerMask]
  exact ⟨ready.q14, ready.mask15.trans mask_eq.symm, ready.width17,
    ready.acc18, ready.work19, ready.scratch20, ready.base21, ready.unit22,
    ready.selector23, ready.out24⟩

private theorem power_banks_ofInputReady {F : Type*} [Field F] (f : F[X]) (q : ℕ)
    (s : State F) (ready : InputReady s f q) : PowerBanks s f.natDegree f X 1 := by
  let d := f.natDegree
  have work (i : ℕ) (hi : i < 2*d) : s.fields (7*d+1+i) = 0 := by
    have eq : 7*d+1+i = 5*d+1+(2*d+i) := by omega
    rw [eq]
    exact ready.cleared (2*d+i) (by dsimp [d] at *; omega)
  exact ⟨fun i hi => ready.modulus i (by omega), ready.base, ready.unit,
    ready.accumulator, fun i hi => ready.cleared i (by omega), work⟩

private theorem firstPower_fetch (suffix : Program) :
    ∀ j < 147, (firstFrobeniusCode++suffix)[26+j]? = (modularPowerCode 26)[j]? := by
  intro j hj
  rw [firstFrobeniusCode,List.append_assoc,
    List.getElem?_append_right (show prelude.length ≤ 26+j from by change 26 ≤ 26+j; omega)]
  change (modularPowerCode 26++suffix)[26+j-26]? = (modularPowerCode 26)[j]?
  rw [Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rwa [modularPowerCode_length] : j < (modularPowerCode 26).length)]

private theorem firstPower_certificate {F : Type*} [Field F] (f : F[X]) (q : ℕ)
    (hf : f.Monic) (hd : 2 ≤ f.natDegree) (s z : State F)
    (ready : InputReady s f q)
    (p : z.pc = 173) (live : z.status = .running)
    (controls : PowerRegs z f.natDegree q 0)
    (out : PowerBanks z f.natDegree f X ((X^q) %ₘ f))
    (ops : z.fieldOps = s.fieldOps + Nat.size q*(8*f.natDegree*f.natDegree))
    (space : z.fieldSpace ≤ max s.fieldSpace (9*f.natDegree+3))
    (keep : ∀ j, 25 ≤ j → z.naturals j = s.naturals j) :
    z.pc = 173 ∧ z.status = .running ∧ PowerRegs z f.natDegree q 0 ∧
      PowerBanks z f.natDegree f X (iptFrobeniusResidue q f 1) ∧
      z.fieldOps = Nat.size q*(8*f.natDegree*f.natDegree) ∧
      z.fieldSpace ≤ 9*f.natDegree+3 ∧ z.naturals 44 = f.natDegree/2 := by
  have hdeg : 1 < f.natDegree := by omega
  have red : (X : F[X]) %ₘ f = X := by
    apply (modByMonic_eq_self_iff hf).mpr
    rw [degree_X,degree_eq_natDegree hf.ne_zero]
    exact_mod_cast hdeg
  have residue : iptFrobeniusResidue q f 1 = ((X : F[X])^q) %ₘ f := by
    simp only [iptFrobeniusResidue,red]
  refine ⟨p,live,controls,residue.symm ▸ out,?_,?_,?_⟩
  · simpa only [ready.free,Nat.zero_add] using ops
  · exact space.trans (max_le (ready.space.trans (by omega)) le_rfl)
  · exact (keep 44 (by decide)).trans ready.remaining44

private theorem firstPower_fromInput {F : Type*} [Field F] (f : F[X]) (q : ℕ)
    (hf : f.Monic) (hd : 2 ≤ f.natDegree) (hq : 0 < q) (code : Program) (time : ℕ)
    (ready : InputReady (run code (polynomialInput [q] [f]) time) f q)
    (fetch : ∀ j < 147, code[26+j]? = (modularPowerCode 26)[j]?) :
    let d := f.natDegree
    let z := run code (polynomialInput [q] [f]) (time + Nat.size q * powerRoundFuel d + 2)
    z.pc = 173 ∧ z.status = .running ∧ PowerRegs z d q 0 ∧
      PowerBanks z d f X (iptFrobeniusResidue q f 1) ∧
      z.fieldOps = Nat.size q*(8*d*d) ∧ z.fieldSpace ≤ 9*d+3 ∧
      z.naturals 44 = d/2 := by
  let d := f.natDegree
  let input := polynomialInput [q] [f]
  have hd0 : 0 < d := by dsimp [d]; omega
  have xdeg : (X : F[X]).natDegree < d := by
    simp only [Polynomial.natDegree_X, d]
    omega
  have regs := power_regs_ofInputReady f q (run code input time) hq ready
  have banks := power_banks_ofInputReady f q (run code input time) ready
  obtain ⟨p,live,controls,out,ops,space,keep⟩ := modularPower_correct code input time 26 d q
    f X fetch hd0 hf rfl xdeg ready.pc ready.status regs banks
  exact firstPower_certificate f q hf hd _ _ ready p live controls out ops space keep

/-- From the standard theorem input, execute the first Frobenius update and
preserve the counter needed by the subsequent comparisons. -/
theorem firstFrobenius_correct {F : Type*} [Field F] (f : F[X])
    (hf : f.Monic) (hd : 2 ≤ f.natDegree) (q : ℕ) (hq : 0 < q) (suffix : Program) :
    let d := f.natDegree
    let z := run (firstFrobeniusCode++suffix) (polynomialInput [q] [f]) (firstFrobeniusFuel d q)
    z.pc = 173 ∧ z.status = .running ∧ PowerRegs z d q 0 ∧
      PowerBanks z d f X (iptFrobeniusResidue q f 1) ∧
      z.fieldOps = Nat.size q*(8*d*d) ∧ z.fieldSpace ≤ 9*d+3 ∧
      z.naturals 44 = d/2 := by
  have ready : InputReady (run (firstFrobeniusCode++suffix) (polynomialInput [q] [f])
      (preludeFuel q)) f q := by
    rw [firstFrobeniusCode,List.append_assoc]
    exact prelude_correct f q (modularPowerCode 26++suffix) hd hq
  exact firstPower_fromInput f q hf hd hq (firstFrobeniusCode++suffix) (preludeFuel q)
    ready (firstPower_fetch suffix)

/-- Bound the number of actual intermediate instructions as well as the
separately measured charge of 8d² field operations per bit. -/
theorem firstFrobeniusFuel_le (d q : ℕ) (hd : 0 < d) (hq : 0 < q) :
    firstFrobeniusFuel d q ≤ 185 * d^2 * Nat.size q := by
  have dSq : d ≤ d^2 := by
    simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left d (show 1 ≤ d by omega)
  have oneSq : 1 ≤ d^2 := (show 1 ≤ d by omega).trans dSq
  have size : 1 ≤ Nat.size q := Nat.size_pos.mpr hq
  have stepCost : powerRoundFuel d ≤ 155*d^2 := by
    unfold powerRoundFuel
    nlinarith
  have entryCost : preludeFuel q + 2 ≤ 25 * Nat.size q := by
    unfold preludeFuel
    omega
  have entryBound : 25 * Nat.size q ≤ 25*d^2*Nat.size q := by
    apply Nat.mul_le_mul_right
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left 25 oneSq
  have loops := Nat.mul_le_mul_left (Nat.size q) stepCost
  unfold firstFrobeniusFuel
  have eq : 155*d^2*Nat.size q = Nat.size q*(155*d^2) := Nat.mul_comm _ _
  have total : 25*d^2*Nat.size q + 155*d^2*Nat.size q ≤ 185*d^2*Nat.size q := by
    rw [← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  omega

end ANTLocal.Ch20.FrobeniusMachine.IPTInput
end

@[expose] public section
namespace ANTLocal.Ch20.FrobeniusTestMachine

open Polynomial ANTLocal.Computation.FieldRAM ANTLocal.Ch17.DenseBezout ANTLocal.Ch17.LongRemainder

/-- Starting from the packed comparison polynomial, the full Euclidean
recurrence and the coprimality decision take place in a single FieldRAM run. -/
theorem frobeniusGcdUnit_computes {F : Type*} [Field F] (q k : ℕ) (f : F[X])
    (monic : f.Monic) (positive : 0<f.natDegree) :
    let n := f.natDegree+1
    let a := iptFrobeniusResidue q f k-X
    let input : Input F := ⟨[n,n],
      (List.ofFn (fun i : Fin n ↦ a.coeff i))++List.ofFn (fun i : Fin n ↦ f.coeff i)⟩
    ∃ verdict : Bool, (verdict=true ↔ IsCoprime (((X : F[X])^(q^k))-X) f) ∧
      ComputesWithin denseGcdUnitProgram input ⟨[verdict.toNat],[]⟩
        ((2*n+4)*(2*n)+n+1) (2*n+2) := by
  classical
  let n := f.natDegree+1
  let r := iptFrobeniusResidue q f k
  let a := r-X
  have deg : r.natDegree≤f.natDegree := by
    dsimp [r]
    cases k with
    | zero => exact natDegree_le_natDegree (degree_modByMonic_lt (X : F[X]) monic).le
    | succ k =>
      exact natDegree_le_natDegree (degree_modByMonic_lt (iptFrobeniusResidue q f k ^ q) monic).le
  have ap : a.natDegree≤f.natDegree :=
    (natDegree_sub_le _ _).trans (max_le deg (natDegree_X_le.trans positive))
  have wf : width f=n := by simp [width,monic.ne_zero,n]
  have ha : width a≤n := by
    unfold width
    split_ifs
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ ap
  obtain ⟨v,vd,computed⟩ := denseGcdUnitProgram_computes a f monic.ne_zero n ha wf.le
  have congruence : f ∣ r-X^(q^k) :=
    AdjoinRoot.mk_eq_mk.mp (iptFrobeniusResidue_correct q f k)
  obtain ⟨m,hm⟩ := congruence
  have eq : a=(X^(q^k)-X)+f*m := by dsimp [a];linear_combination hm
  have comp : IsCoprime a f ↔ IsCoprime (((X : F[X])^(q^k))-X) f := by
    rw [eq,IsCoprime.add_mul_left_left_iff]
  change ∃ verdict : Bool, (verdict=true ↔ IsCoprime (((X : F[X])^(q^k))-X) f) ∧
    ComputesWithin denseGcdUnitProgram
      ⟨[n,n],(List.ofFn (fun i : Fin n ↦ a.coeff i))++List.ofFn (fun i : Fin n ↦ f.coeff i)⟩
      ⟨[verdict.toNat],[]⟩ ((2*n+4)*(2*n)+n+1) (2*n+2)
  exact ⟨v,vd.trans comp,by simpa only [wf,Fin.val_cast] using computed⟩

end ANTLocal.Ch20.FrobeniusTestMachine
end

@[expose] public section
namespace ANTLocal.Ch20.FrobeniusTestMachine

open ANTLocal.Computation.FieldRAM ANTLocal.Ch17.LongRemainder

private theorem unit_length : denseGcdUnitProgram.length=51 := rfl
private def comparisonBias {F : Type*} (op space : ℕ) (s : State F) : State F :=
  { s with fieldOps := s.fieldOps+op, fieldSpace := max s.fieldSpace space }

private theorem touch_fold_bias (addresses : List ℕ) (mem bias : ℕ) :
    addresses.foldl (fun hi a ↦ max hi (a+1)) (max mem bias) =
      max (addresses.foldl (fun hi a ↦ max hi (a+1)) mem) bias := by
  induction addresses generalizing mem with
  | nil => rfl
  | cons a tail ih =>
    simp only [List.foldl_cons]
    rw [max_right_comm mem bias (a+1),ih]

private theorem touch_bias {F : Type*} (s : State F) (addresses : List ℕ) (op mem : ℕ) :
    touch (comparisonBias op mem s) addresses = comparisonBias op mem (touch s addresses) := by
  simp [touch,comparisonBias,touch_fold_bias]

private theorem field_bias {F : Type*} (s : State F) (dst : ℕ) (value : F)
    (addresses : List ℕ) (cost op mem : ℕ) :
    nextField (comparisonBias op mem s) dst value addresses cost =
      comparisonBias op mem (nextField s dst value addresses cost) := by
  unfold nextField
  rw [← touch_bias]
  simp [comparisonBias,Nat.add_right_comm]

private theorem biased_step {F : Type*} [Field F] (code variant : Program) (s : State F)
    (op mem : ℕ) (fetch : variant[s.pc]?=code[s.pc]?) :
    step variant (comparisonBias op mem s) = comparisonBias op mem (step code s) := by
  classical
  by_cases running : s.status=.running
  · cases hget : code[s.pc]? with
    | none => simp [step,comparisonBias,running,fetch,hget]
    | some instr =>
      have hget' : variant[s.pc]?=some instr := fetch.trans hget
      cases instr <;> simp [step,running,hget,hget',comparisonBias,nextNat,nextField,
        touch,Nat.add_right_comm,max_right_comm]
      all_goals
        split_ifs <;> simp_all [comparisonBias,nextField,touch,Nat.add_right_comm,max_right_comm]
  · simp [step,comparisonBias,running]

end ANTLocal.Ch20.FrobeniusTestMachine
end

@[expose] public section
namespace ANTLocal.Ch20.FrobeniusTestMachine

open ANTLocal.Computation.FieldRAM ANTLocal.Ch17.LongRemainder

/-- Move the comparison program to an arbitrary entry address. Field addresses
are unchanged. Only the branch destinations and the terminal continuation move. -/
def comparisonRelocate (entry resume : ℕ) : Instr → Instr
  | .jump p => .jump (entry+p)
  | .branchNatEq a b y n => .branchNatEq a b (entry+y) (entry+n)
  | .branchNatLt a b y n => .branchNatLt a b (entry+y) (entry+n)
  | .branchFieldZero a y n => .branchFieldZero a (entry+y) (entry+n)
  | .halt => .jump resume
  | i => i

/-- The linked comparison preserves normal machine state and resumes at the
caller's continuation when the standalone comparison reports completion. -/
def comparisonLinkedState {F : Type*} (entry resume : ℕ) (s : State F) : State F :=
  if s.status=.done then {s with pc:=resume,status:=.running}
  else {s with pc:=entry+s.pc}

private theorem touch_shift_pc {F : Type*} (s : State F) (base : ℕ) (cells : List ℕ) :
    touch {s with pc:=base+s.pc} cells = {touch s cells with pc:=base+s.pc} := by
  rfl

private theorem nextField_shift_pc {F : Type*} (s : State F) (base a : ℕ) (v : F)
    (cells : List ℕ) (cost : ℕ) :
    nextField {s with pc:=base+s.pc} a v cells cost =
      {nextField s a v cells cost with pc:=base+(nextField s a v cells cost).pc} := by
  simp [nextField,touch,Nat.add_assoc]

/-- Transport a running instruction to the comparison subroutine's entry.
Only program counters change. -/
theorem comparisonRelocate_step {F : Type*} [Field F]
    (code origCode : Program) (entry resume : ℕ) (s : State F) (i : Instr)
    (running : s.status=.running)
    (orig : origCode[s.pc]?=some i)
    (placed : code[entry+s.pc]?=some (comparisonRelocate entry resume i))
    (progress : (step origCode s).status=.running) :
    step code {s with pc:=entry+s.pc} =
      {step origCode s with pc:=entry+(step origCode s).pc} := by
  classical
  cases i <;>
    simp only [comparisonRelocate] at placed <;>
    simp only [step,running,ne_self_iff_false,if_false,orig,placed] at progress ⊢
  all_goals
    first | contradiction | rfl | simp [nextNat,nextField,touch,Nat.add_assoc,running]
  all_goals
    split_ifs <;> simp_all [nextNat,nextField,touch,Nat.add_assoc]

private def naturalWriteBelow (bound : ℕ) : Instr → Bool
  | .natConst dst _ | .natAdd dst _ _ | .natSub dst _ _ | .natMul dst _ _
    | .natDiv dst _ _ | .natMod dst _ _ | .natLoad dst _ => decide (dst<bound)
  | .natStore _ _ => false
  | _ => true

private theorem comparison_no_high_writes {instr : Instr} (hi : instr∈denseGcdUnitProgram) :
    naturalWriteBelow 14 instr=true :=
  List.all_eq_true.mp
    (by decide : denseGcdUnitProgram.all (naturalWriteBelow 14)=true) _ hi

private theorem step_natural_frame {F : Type*} [Field F] (program : Program)
    (statics : program.all (naturalWriteBelow 14)=true) (s : State F)
    (j : ℕ) (hj : 14≤j) :
    (step program s).naturals j=s.naturals j := by
  classical
  by_cases hs : s.status=.running
  · cases get : program[s.pc]? with
    | none => simp [step,hs,get]
    | some i =>
      have low := List.all_eq_true.mp statics i (List.mem_of_getElem? get)
      cases i <;> simp [naturalWriteBelow,step,hs,get,nextNat,nextField,touch] at low ⊢ <;>
        first | rfl | (apply Function.update_of_ne; omega) | (split_ifs <;> rfl)
  · simp [step,hs]

/-- The comparison reserves only natural control registers below 15. -/
theorem comparison_natural_frame {F : Type*} [Field F] (I : Input F) (fuel j : ℕ)
    (hj : 15≤j) :
    (run denseGcdUnitProgram I fuel).naturals j=(initial I).naturals j := by
  induction fuel with
  | zero => rfl
  | succ k ih => rw [run,step_natural_frame _ (by decide) _ j (by omega),ih]

private theorem touch_span_ge {F : Type*} (s : State F) (cells : List ℕ) :
    s.fieldSpace≤(touch s cells).fieldSpace := by
  unfold touch
  dsimp only
  induction cells generalizing s with
  | nil => rfl
  | cons addr tail ih =>
    simp only [List.foldl_cons]
    let t := {s with fieldSpace:=max s.fieldSpace (addr+1)}
    exact (le_max_left _ _).trans (ih t)

private theorem output_cell_below {F : Type*} (s : State F) (dst : ℕ) (v : F)
    (reads : List ℕ) (cost : ℕ) :
    dst+1≤(nextField s dst v reads cost).fieldSpace := by
  let u : State F := {s with fieldSpace:=max s.fieldSpace (dst+1)}
  change dst+1≤(touch u reads).fieldSpace
  exact (le_max_right _ _).trans (touch_span_ge u reads)

private theorem nextField_space_ge {F : Type*} (s : State F) (dst : ℕ) (v : F)
    (reads : List ℕ) (cost : ℕ) :
    s.fieldSpace≤(nextField s dst v reads cost).fieldSpace :=
  touch_span_ge _ _

private theorem nextField_preserves_above {F : Type*} (s : State F)
    (dst : ℕ) (v : F) (reads : List ℕ) (cost j : ℕ)
    (hj : (nextField s dst v reads cost).fieldSpace≤j) :
    (nextField s dst v reads cost).fields j=s.fields j := by
  have plus := (output_cell_below s dst v reads cost).trans hj
  exact Function.update_of_ne (by omega) ..

private theorem field_step_space_ge {F : Type*} [Field F] (code : Program) (s : State F) :
    s.fieldSpace≤(step code s).fieldSpace := by
  classical
  by_cases h : s.status=.running
  · cases get : code[s.pc]? with
    | none => simp [step,h,get]
    | some i =>
      cases i <;> simp only [step,h,not_true_eq_false,if_false,get,nextNat] <;>
        first | exact le_rfl | exact touch_span_ge _ _ | exact nextField_space_ge .. |
          exact le_max_left _ _ | (split_ifs <;> first | exact le_rfl | exact nextField_space_ge ..)
  · simp [step,h]

private theorem field_step_preserves_above {F : Type*} [Field F] (code : Program)
    (s : State F) (j : ℕ) (hj : (step code s).fieldSpace≤j) :
    (step code s).fields j=s.fields j := by
  classical
  by_cases h : s.status=.running
  · cases get : code[s.pc]? with
    | none => simp [step,h,get]
    | some i =>
      cases i <;> simp only [step,h,not_true_eq_false,if_false,get,nextNat] at hj ⊢ <;>
        first | rfl | exact nextField_preserves_above _ _ _ _ _ _ hj |
          (split_ifs at hj ⊢ <;> first | rfl | exact nextField_preserves_above _ _ _ _ _ _ hj)
  · simp [step,h]

/-- No field cell beyond the final measured extent may have been overwritten
during the run. This applies to all FieldRAM programs, including the comparison
and its relocated variants. -/
theorem field_run_preserves_above {F : Type*} [Field F] (code : Program) (I : Input F)
    (fuel j : ℕ) (hj : (run code I fuel).fieldSpace≤j) :
    (run code I fuel).fields j=(initial I).fields j := by
  induction fuel with
  | zero => rfl
  | succ k ih =>
    rw [run] at hj ⊢
    rw [field_step_preserves_above _ _ j hj]
    apply ih
    exact (field_step_space_ge _ _).trans hj

end ANTLocal.Ch20.FrobeniusTestMachine
end

@[expose] public section
namespace ANTLocal.Ch20.FrobeniusTestMachine

open ANTLocal.Computation.FieldRAM ANTLocal.Ch17.DenseBezout ANTLocal.Ch17.LongRemainder

private theorem gcdUnit_before_output {F : Type*} [Field F] (s : State F)
    (hs : s.status=.running) (bnd : (step denseGcdUnitProgram s).pc≤48) : s.pc<48 := by
  by_contra! lower
  by_cases eq48 : s.pc=48
  · have h : denseGcdUnitProgram[48]?=some (.natConst 0 1) := rfl
    simp [step,hs,eq48,h,nextNat] at bnd
  by_cases eq49 : s.pc=49
  · have h : denseGcdUnitProgram[49]?=some (.natConst 1 0) := rfl
    simp [step,hs,eq49,h,nextNat] at bnd
  by_cases eq50 : s.pc=50
  · have h : denseGcdUnitProgram[50]?=some .halt := rfl
    simp [step,hs,eq50,h] at bnd
  have h : denseGcdUnitProgram[s.pc]?=none := List.getElem?_eq_none (by rw [unit_length];omega)
  have bound : s.pc≤48 := by simpa [step,hs,h] using bnd
  omega

private theorem field_iterate_preserves_above {F : Type*} [Field F] (code : Program)
    (s : State F) (fuel j : ℕ) (hj : ((step code)^[fuel] s).fieldSpace≤j) :
    ((step code)^[fuel] s).fields j=s.fields j := by
  induction fuel with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hj ⊢
    rw [field_step_preserves_above _ _ j hj]
    exact ih ((field_step_space_ge _ _).trans hj)

private theorem gcdUnit_iterate_natural_frame {F : Type*} [Field F] (s : State F)
    (fuel j : ℕ) (hj : 14≤j) :
    ((step denseGcdUnitProgram)^[fuel] s).naturals j=s.naturals j := by
  induction fuel with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',step_natural_frame _ (by decide) _ j hj,ih]

private theorem run_state_add {F : Type*} [Field F] (code : Program) (input : Input F)
    (t k : ℕ) : run code input (t+k)=(step code)^[k] (run code input t) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ,run,ih];exact (Function.iterate_succ_apply' ..).symm

set_option maxHeartbeats 1200000 in
-- Transport each real Euclidean instruction, with separate PC and resource shifts.
private theorem gcdUnit_relocated {F : Type*} [Field F] (code : Program) (entry cost mem fuel : ℕ)
    (s : State F) (fetch : ∀ k < 48,
      code[entry+k]?=(denseGcdUnitProgram[k]?).map (comparisonRelocate entry (entry+48)))
    (done : ((step denseGcdUnitProgram)^[fuel] s).status=.running)
    (bound : ((step denseGcdUnitProgram)^[fuel] s).pc≤48) :
    (step code)^[fuel] (comparisonLinkedState entry (entry+48) (comparisonBias cost mem s)) =
      comparisonLinkedState entry (entry+48)
        (comparisonBias cost mem ((step denseGcdUnitProgram)^[fuel] s)) := by
  induction fuel with
  | zero => rfl
  | succ k ih =>
    let t := (step denseGcdUnitProgram)^[k] s
    have hd : (step denseGcdUnitProgram t).status=.running := by
      simpa only [Function.iterate_succ_apply'] using done
    have hb : (step denseGcdUnitProgram t).pc≤48 := by
      simpa only [Function.iterate_succ_apply'] using bound
    have rs : t.status=.running := by
      by_contra nh
      simpa [step,nh] using hd
    have pc : t.pc<48 := gcdUnit_before_output t rs hb
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih rs pc.le]
    change step code (comparisonLinkedState entry (entry+48) (comparisonBias cost mem t)) =
      comparisonLinkedState entry (entry+48) (comparisonBias cost mem (step denseGcdUnitProgram t))
    cases hd2 : denseGcdUnitProgram[t.pc]? with
    | none =>
      have : Status.fault=Status.running := by simpa [step,rs,hd2] using hd
      contradiction
    | some i =>
      have line : code[entry+t.pc]?=some (comparisonRelocate entry (entry+48) i) := by
        rw [fetch t.pc pc,hd2]
        rfl
      have bStep := biased_step denseGcdUnitProgram denseGcdUnitProgram t cost mem rfl
      have rsBias : (step denseGcdUnitProgram (comparisonBias cost mem t)).status=.running := by
        rw [bStep]
        exact hd
      have h := comparisonRelocate_step code denseGcdUnitProgram entry (entry+48)
        (comparisonBias cost mem t) i rs hd2 line rsBias
      rw [bStep] at h
      change (comparisonBias cost mem t).status=.running at rs
      have hdBias : (comparisonBias cost mem (step denseGcdUnitProgram t)).status=.running := hd
      simpa only [comparisonLinkedState,rs,hdBias,reduceCtorEq,if_false] using h


set_option maxHeartbeats 1500000 in
-- Extract the embedded ready state and transport the frame and accounting bounds.
/-- An embeddable physical GCD-and-unit-test routine. The current low banks
contain the comparison polynomial and its divisor. The routine resumes at
`entry+48` with its verdict in register 2, preserves the caller's registers 15
and above and field cells beyond the two banks and their two scratch cells,
and accounts only for its actual field operations. -/
theorem linkedGcdUnit_correct_from14 {F : Type*} [Field F] (code : Program) (input : Input F)
    (time entry n : ℕ) (a b : F[X]) (hb : b≠0) (ha : width a≤n) (hbn : width b≤n)
    (fetch : ∀ k < 48, code[entry+k]?=
      (denseGcdUnitProgram[k]?).map (comparisonRelocate entry (entry+48)))
    (startPC : (run code input time).pc=entry)
    (startStatus : (run code input time).status=.running)
    (r0 : (run code input time).naturals 0=n)
    (r1 : (run code input time).naturals 1=width b)
    (left : ∀ j < n, (run code input time).fields j=a.coeff j)
    (right : ∀ (j : ℕ), j < width b → (run code input time).fields (n+j)=b.coeff j) :
    ∃ fuel : ℕ, ∃ v : Bool,
      let s := run code input time
      let result := run code input (time+fuel)
      result.pc=entry+48 ∧ result.status=.running ∧ result.naturals 2=v.toNat ∧
      (v=true ↔ IsCoprime a b) ∧
      result.fieldOps≤s.fieldOps+((2*n+4)*(2*n)+n+1) ∧
      result.fieldSpace≤max s.fieldSpace (2*n+2) ∧
      (∀ j, 14≤j → result.naturals j=s.naturals j) ∧
      (∀ j, 2*n+2≤j → result.fields j=s.fields j) := by
  let s := run code input time
  let t : State F := {s with pc:=0,fieldOps:=0,fieldSpace:=2*n}
  obtain ⟨fuel,v,pc,rs,flag,correct,ops,mem⟩ :=
    denseGcdUnitProgram_preexit_from_state t n a b hb ha hbn rfl startStatus r0 r1
      (by change n+width b≤2*n; omega) (by change 2*n≤2*n+2;omega) left right
  let z := (step denseGcdUnitProgram)^[fuel] t
  let bigSpace := max s.fieldSpace (2*n+2)
  have source : comparisonLinkedState entry (entry+48) (comparisonBias s.fieldOps bigSpace t) =
      {s with fieldSpace:=bigSpace} := by
    change s.status=.running at startStatus
    change s.pc=entry at startPC
    simp [comparisonLinkedState,comparisonBias,t,startStatus,startPC,bigSpace,
      max_eq_right (show 2*n≤max s.fieldSpace (2*n+2) from (by omega : 2*n≤2*n+2) |>.trans (le_max_right _ _))]
  refine ⟨fuel,v,?_⟩
  have stepRun := gcdUnit_relocated code entry s.fieldOps bigSpace fuel t fetch rs pc.le
  rw [source] at stepRun
  have hBias : comparisonBias 0 bigSpace s = {s with fieldSpace:=bigSpace} := by
    simp [comparisonBias,bigSpace,max_eq_right (le_max_left _ _)]
  rw [← hBias] at stepRun
  have changeBias (k : ℕ) :
      (step code)^[k] (comparisonBias 0 bigSpace s) =
        comparisonBias 0 bigSpace ((step code)^[k] s) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
      exact biased_step code code _ _ _ rfl
  rw [changeBias] at stepRun
  change (comparisonBias 0 bigSpace ((step code)^[fuel] s)) =
      comparisonLinkedState entry (entry+48) (comparisonBias s.fieldOps bigSpace z) at stepRun
  change z.status=.running at rs
  change z.pc=48 at pc
  have cap : max z.fieldSpace bigSpace=bigSpace := by
    exact max_eq_right (mem.trans (le_max_right _ _))
  rw [run_state_add]
  have pcEq := congrArg State.pc stepRun
  have rsEq := congrArg State.status stepRun
  have nEq := congrArg State.naturals stepRun
  have fieldEq := congrArg State.fields stepRun
  have opEq := congrArg State.fieldOps stepRun
  have big := congrArg State.fieldSpace stepRun
  simp [comparisonBias,comparisonLinkedState,rs,pc,cap] at pcEq rsEq nEq fieldEq opEq big
  refine ⟨pcEq,rsEq,?_,correct,?_,big,?_,?_⟩
  · exact (congrFun nEq 2).trans flag
  · rw [opEq]
    change z.fieldOps≤0+((2*n+4)*(2*n)+n+1) at ops
    change z.fieldOps+s.fieldOps≤s.fieldOps+((2*n+4)*(2*n)+n+1)
    rw [Nat.add_comm z.fieldOps]
    exact Nat.add_le_add_left (by simpa only [Nat.zero_add] using ops) _
  · intro j hj
    exact (congrFun nEq j).trans (gcdUnit_iterate_natural_frame t fuel j hj)
  · intro j hj
    exact (congrFun fieldEq j).trans (field_iterate_preserves_above _ t fuel j (mem.trans hj))

/-- Version of the embedded GCD comparison exposing the original register bound. -/
theorem linkedGcdUnit_correct {F : Type*} [Field F] (code : Program) (input : Input F)
    (time entry n : ℕ) (a b : F[X]) (hb : b≠0) (ha : width a≤n) (hbn : width b≤n)
    (fetch : ∀ k < 48, code[entry+k]?=
      (denseGcdUnitProgram[k]?).map (comparisonRelocate entry (entry+48)))
    (startPC : (run code input time).pc=entry)
    (startStatus : (run code input time).status=.running)
    (r0 : (run code input time).naturals 0=n)
    (r1 : (run code input time).naturals 1=width b)
    (left : ∀ j < n, (run code input time).fields j=a.coeff j)
    (right : ∀ (j : ℕ), j < width b → (run code input time).fields (n+j)=b.coeff j) :
    ∃ fuel : ℕ, ∃ v : Bool,
      let s := run code input time
      let result := run code input (time+fuel)
      result.pc=entry+48 ∧ result.status=.running ∧ result.naturals 2=v.toNat ∧
      (v=true ↔ IsCoprime a b) ∧
      result.fieldOps≤s.fieldOps+((2*n+4)*(2*n)+n+1) ∧
      result.fieldSpace≤max s.fieldSpace (2*n+2) ∧
      (∀ j, 15≤j → result.naturals j=s.naturals j) ∧
      (∀ j, 2*n+2≤j → result.fields j=s.fields j) := by
  obtain ⟨fuel,v,pc,rs,flag,ok,ops,space,nats,fields⟩ :=
    linkedGcdUnit_correct_from14 code input time entry n a b hb ha hbn fetch
      startPC startStatus r0 r1 left right
  exact ⟨fuel,v,pc,rs,flag,ok,ops,space,fun j hj ↦ nats j (by omega),fields⟩


end ANTLocal.Ch20.FrobeniusTestMachine
end

@[expose] public section
namespace ANTLocal.Ch20.FrobeniusMachine.IPTInput

open ANTLocal.Computation.FieldRAM

/-- Pack the Frobenius residue and modulus into the two adjacent comparator
banks. The original modulus is first saved above every live input bank. -/
def comparePackingCode (entry : ℕ) : Program :=
  [.natConst 57 1,.natConst 58 0,.natAdd 56 20 17,.natAdd 56 56 57,
   .natConst 49 0,.natAdd 50 56 58,.natAdd 51 17 57] ++
  copyBankCode (entry+7) ++
  [.natAdd 49 18 58,.natConst 50 0,.natAdd 51 17 58] ++
  copyBankCode (entry+18) ++
  [.fieldConst 17 0,.natAdd 49 56 58,.natAdd 50 17 57,.natAdd 51 17 57] ++
  copyBankCode (entry+30) ++
  [.natAdd 0 17 57,.natAdd 1 17 57]

/-- The three bank copies and the uncharged control instructions. -/
def comparePackingFuel (d : ℕ) : ℕ :=
  18*d+37

/-- Control registers outside this fixed scratch set are preserved. -/
def comparePackingFrame {F : Type*} (s z : State F) : Prop :=
  ∀ i, i≠0 → i≠1 → i≠49 → i≠50 → i≠51 → i≠54 → i≠55 → i≠56 → i≠57 → i≠58 →
    z.naturals i=s.naturals i

private theorem frame_trans {F : Type*} {s z u : State F}
    (h : comparePackingFrame s z) (k : comparePackingFrame z u) :
    comparePackingFrame s u :=
  fun i a b c d e f g j l m ↦ (k i a b c d e f g j l m).trans (h i a b c d e f g j l m)

private theorem copy_frame {F : Type*} {s z : State F} (h : copyNaturalFrame s z) :
    comparePackingFrame s z :=
  fun i _ _ a b c d e _ _ _ ↦ h i a b c d e

variable {F : Type*} [Ring F] {code : Program} {input : Input F} {entry : ℕ}

private def FetchPacking (code : Program) (entry : ℕ) : Prop :=
  ∀ j < 40, code[entry+j]? = (comparePackingCode entry)[j]?

set_option maxHeartbeats 500000 in
private theorem packing_start (get : FetchPacking code entry) (time d : ℕ)
    (pc : (run code input time).pc = entry) (live : (run code input time).status = .running)
    (r17 : (run code input time).naturals 17 = d)
    (r20 : (run code input time).naturals 20 = 9*d+1) :
    let s := run code input time
    let z := run code input (time+7)
    z.pc=entry+7 ∧ z.status=.running ∧ z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace=s.fieldSpace ∧ z.naturals 49=0 ∧ z.naturals 50=10*d+2 ∧
      z.naturals 51=d+1 ∧ z.naturals 56=10*d+2 ∧ z.naturals 57=1 ∧ z.naturals 58=0 ∧
      comparePackingFrame s z := by
  have h0 : code[entry]?=some (.natConst 57 1) := by
    exact get 0 (by decide)
  have h1 : code[entry+1]?=some (.natConst 58 0) := get 1 (by decide)
  have h2 : code[entry+2]?=some (.natAdd 56 20 17) := get 2 (by decide)
  have h3 : code[entry+3]?=some (.natAdd 56 56 57) := get 3 (by decide)
  have h4 : code[entry+4]?=some (.natConst 49 0) := get 4 (by decide)
  have h5 : code[entry+5]?=some (.natAdd 50 56 58) := get 5 (by decide)
  have h6 : code[entry+6]?=some (.natAdd 51 17 57) := get 6 (by decide)
  simp only [run]
  simp [step,pc,live,h0,h1,h2,h3,h4,h5,h6,nextNat,Nat.add_assoc,r17,r20,comparePackingFrame]
  constructor
  · omega
  intro i _ _ a b c _ _ j l m
  simp only [Function.update_of_ne a,Function.update_of_ne b,Function.update_of_ne c,
    Function.update_of_ne j,Function.update_of_ne l,Function.update_of_ne m]

set_option maxHeartbeats 500000 in
private theorem packing_second (get : FetchPacking code entry) (time d : ℕ)
    (pc : (run code input time).pc = entry+15) (live : (run code input time).status = .running)
    (r17 : (run code input time).naturals 17 = d)
    (r18 : (run code input time).naturals 18 = 3*d+1)
    (r58 : (run code input time).naturals 58 = 0) :
    let s := run code input time
    let z := run code input (time+3)
    z.pc=entry+18 ∧ z.status=.running ∧ z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace=s.fieldSpace ∧ z.naturals 49=3*d+1 ∧ z.naturals 50=0 ∧ z.naturals 51=d ∧
      copyNaturalFrame s z := by
  have h0 : code[entry+15]?=some (.natAdd 49 18 58) := get 15 (by decide)
  have h1 : code[entry+16]?=some (.natConst 50 0) := get 16 (by decide)
  have h2 : code[entry+17]?=some (.natAdd 51 17 58) := get 17 (by decide)
  simp only [run]
  simp [step,pc,live,h0,h1,h2,nextNat,r17,r18,r58,copyNaturalFrame]
  intro i a b c _ _
  simp only [Function.update_of_ne a,Function.update_of_ne b,Function.update_of_ne c]

set_option maxHeartbeats 550000 in
private theorem packing_third (get : FetchPacking code entry) (time d : ℕ)
    (pc : (run code input time).pc = entry+26) (live : (run code input time).status = .running)
    (r17 : (run code input time).naturals 17 = d)
    (r56 : (run code input time).naturals 56 = 10*d+2)
    (r57 : (run code input time).naturals 57 = 1)
    (r58 : (run code input time).naturals 58 = 0) :
    let s := run code input time
    let z := run code input (time+4)
    z.pc=entry+30 ∧ z.status=.running ∧ z.fields=Function.update s.fields d 0 ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace=max s.fieldSpace (d+1) ∧
      z.naturals 49=10*d+2 ∧ z.naturals 50=d+1 ∧ z.naturals 51=d+1 ∧
      copyNaturalFrame s z := by
  have h0 : code[entry+26]?=some (.fieldConst 17 0) := get 26 (by decide)
  have h1 : code[entry+27]?=some (.natAdd 49 56 58) := get 27 (by decide)
  have h2 : code[entry+28]?=some (.natAdd 50 17 57) := get 28 (by decide)
  have h3 : code[entry+29]?=some (.natAdd 51 17 57) := get 29 (by decide)
  simp only [run]
  simp [step,pc,live,h0,h1,h2,h3,nextNat,nextField,touch,r17,r56,r57,r58,copyNaturalFrame]
  intro i a b c _ _
  simp only [Function.update_of_ne a,Function.update_of_ne b,Function.update_of_ne c]

private theorem packing_finish (get : FetchPacking code entry) (time d : ℕ)
    (pc : (run code input time).pc = entry+38) (live : (run code input time).status = .running)
    (r17 : (run code input time).naturals 17 = d)
    (r57 : (run code input time).naturals 57 = 1) :
    let s := run code input time
    let z := run code input (time+2)
    z.pc=entry+40 ∧ z.status=.running ∧ z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace=s.fieldSpace ∧ z.naturals 0=d+1 ∧ z.naturals 1=d+1 ∧
      comparePackingFrame s z := by
  have h0 : code[entry+38]?=some (.natAdd 0 17 57) := get 38 (by decide)
  have h1 : code[entry+39]?=some (.natAdd 1 17 57) := get 39 (by decide)
  simp only [run]
  simp [step,pc,live,h0,h1,nextNat,r17,r57,comparePackingFrame]
  intro i a b _ _ _ _ _ _ _ _
  simp only [Function.update_of_ne a,Function.update_of_ne b]

set_option maxHeartbeats 1800000 in
/-- The actual comparator input has the padded residue, then the original
monic divisor. The high saved copy survives; control registers including
14, 44 and 47 are framed; this preparation charges no field operations. -/
theorem comparePacking_framed (get : ∀ j < 40, code[entry+j]?=(comparePackingCode entry)[j]?)
    (time d : ℕ) (hd : 0 < d)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (r17 : (run code input time).naturals 17=d)
    (r18 : (run code input time).naturals 18=3*d+1)
    (r20 : (run code input time).naturals 20=9*d+1) :
    let s := run code input time
    let z := run code input (time+comparePackingFuel d)
    z.pc=entry+40 ∧ z.status=.running ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace≤max s.fieldSpace (11*d+3) ∧ z.naturals 0=d+1 ∧ z.naturals 1=d+1 ∧
      comparePackingFrame s z ∧
      (∀ i < d, z.fields i=s.fields (3*d+1+i)) ∧ z.fields d=0 ∧
      (∀ i < d+1, z.fields (d+1+i)=s.fields i) ∧
      (∀ i < d+1, z.fields (10*d+2+i)=s.fields i) ∧
      (∀ i, 2 * d + 2 ≤ i → (i < 10 * d + 2 ∨ 11 * d + 3 ≤ i) → z.fields i=s.fields i) := by
  let s := run code input time
  obtain ⟨t0, ht0⟩ : ∃ t, time+7 = t := ⟨_, rfl⟩
  obtain ⟨t1, ht1⟩ : ∃ t, t0+2+6*(d+1)+1 = t := ⟨_, rfl⟩
  obtain ⟨t2, ht2⟩ : ∃ t, t1+3 = t := ⟨_, rfl⟩
  obtain ⟨t3, ht3⟩ : ∃ t, t2+2+6*d+1 = t := ⟨_, rfl⟩
  obtain ⟨t4, ht4⟩ : ∃ t, t3+4 = t := ⟨_, rfl⟩
  obtain ⟨t5, ht5⟩ : ∃ t, t4+2+6*(d+1)+1 = t := ⟨_, rfl⟩
  obtain ⟨t6, ht6⟩ : ∃ t, t5+2 = t := ⟨_, rfl⟩
  let a := run code input t0
  let b := run code input t1
  let c := run code input t2
  let e := run code input t3
  let f := run code input t4
  let g := run code input t5
  let z := run code input t6
  have f1 : ∀ j < 8, code[(entry+7)+j]?=(copyBankCode (entry+7))[j]? := by
    intro j hj
    interval_cases j
    · exact get 7 (by decide)
    · exact get 8 (by decide)
    · exact get 9 (by decide)
    · exact get 10 (by decide)
    · exact get 11 (by decide)
    · exact get 12 (by decide)
    · exact get 13 (by decide)
    · exact get 14 (by decide)
  have f2 : ∀ j < 8, code[(entry+18)+j]?=(copyBankCode (entry+18))[j]? := by
    intro j hj
    interval_cases j
    · exact get 18 (by decide)
    · exact get 19 (by decide)
    · exact get 20 (by decide)
    · exact get 21 (by decide)
    · exact get 22 (by decide)
    · exact get 23 (by decide)
    · exact get 24 (by decide)
    · exact get 25 (by decide)
  have f3 : ∀ j < 8, code[(entry+30)+j]?=(copyBankCode (entry+30))[j]? := by
    intro j hj
    interval_cases j
    · exact get 30 (by decide)
    · exact get 31 (by decide)
    · exact get 32 (by decide)
    · exact get 33 (by decide)
    · exact get 34 (by decide)
    · exact get 35 (by decide)
    · exact get 36 (by decide)
    · exact get 37 (by decide)
  have facts0 :=
    packing_start (code := code) (input := input) (entry := entry) get time d pc live r17 r20
  rw [ht0] at facts0
  obtain ⟨ap,ar,af,ao,asp,a49,a50,a51,a56,a57,a58,aFrame⟩  := facts0
  have facts1 :=
    copyBank_correct (code := code) (input := input) (entry := entry+7) f1 t0 0 (10*d+2) (d+1) (Or.inl (by omega)) ap ar a49 a50 a51
  rw [ht1] at facts1
  obtain ⟨bp,br,bo,bsp,bFrame,bBank,bKeep⟩  := facts1
  have bF : comparePackingFrame s b := frame_trans aFrame (copy_frame bFrame)
  have b17 : b.naturals 17 = d := (bF 17 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r17
  have b18 : b.naturals 18 = 3*d+1 := (bF 18 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r18
  have b58 : b.naturals 58 = 0 := (bFrame 58 (by decide) (by decide) (by decide) (by decide) (by decide)).trans a58
  have facts2 := packing_second (code := code) (input := input) (entry := entry) get t1 d bp br b17 b18 b58
  rw [ht2] at facts2
  obtain ⟨cp,cr,cf,co,csp,c49,c50,c51,cFrame⟩  := facts2
  have facts3 :=
    copyBank_correct (code := code) (input := input) (entry := entry+18) f2 t2 (3*d+1) 0 d (Or.inr (by omega)) cp cr c49 c50 c51
  rw [ht3] at facts3
  obtain ⟨ep,er,eo,esp,eFrame,eBank,eKeep⟩  := facts3
  have eF : comparePackingFrame s e := frame_trans bF (frame_trans (copy_frame cFrame) (copy_frame eFrame))
  have e17 : e.naturals 17 = d := (eF 17 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r17
  have h56 : e.naturals 56 = 10*d+2 :=
    (eFrame 56 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((cFrame 56 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((bFrame 56 (by decide) (by decide) (by decide) (by decide) (by decide)).trans a56))
  have h57 : e.naturals 57 = 1 :=
    (eFrame 57 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((cFrame 57 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((bFrame 57 (by decide) (by decide) (by decide) (by decide) (by decide)).trans a57))
  have h58 : e.naturals 58 = 0 :=
    (eFrame 58 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((cFrame 58 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((bFrame 58 (by decide) (by decide) (by decide) (by decide) (by decide)).trans a58))
  have facts4 :=
    packing_third (code := code) (input := input) (entry := entry) get t3 d ep er e17 h56 h57 h58
  rw [ht4] at facts4
  obtain ⟨fp,fr,ff,fo,fsp,f49,f50,f51,fFrame⟩  := facts4
  have facts5 :=
    copyBank_correct (code := code) (input := input) (entry := entry+30) f3 t4 (10*d+2) (d+1) (d+1) (Or.inr (by omega)) fp fr f49 f50 f51
  rw [ht5] at facts5
  obtain ⟨gp,gr,go,gsp,gFrame,gBank,gKeep⟩  := facts5
  have gF : comparePackingFrame s g := frame_trans eF (frame_trans (copy_frame fFrame) (copy_frame gFrame))
  have g17 : g.naturals 17 = d := (gF 17 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r17
  have g57 : g.naturals 57 = 1 :=
    (gFrame 57 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((fFrame 57 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h57)
  have facts6 := packing_finish (code := code) (input := input) (entry := entry) get t5 d gp gr g17 g57
  rw [ht6] at facts6
  obtain ⟨zp,zr,zf,zo,zsp,z0,z1,zFrame⟩  := facts6
  have cap0 : a.fieldSpace ≤ max s.fieldSpace (11*d+3) := by rw [asp]; exact le_max_left _ _
  have cap1 : b.fieldSpace ≤ max s.fieldSpace (11*d+3) :=
    bsp.trans (max_le cap0 (max_le (by omega) (by omega)))
  have cap2 : c.fieldSpace ≤ max s.fieldSpace (11*d+3) := csp ▸ cap1
  have cap3 : e.fieldSpace ≤ max s.fieldSpace (11*d+3) :=
    esp.trans (max_le cap2 (max_le (by omega) (by omega)))
  have cap4 : f.fieldSpace ≤ max s.fieldSpace (11*d+3) := by
    rw [fsp]
    have bound := le_max_right s.fieldSpace (11*d+3)
    exact max_le cap3 (by omega)
  have cap5 : g.fieldSpace ≤ max s.fieldSpace (11*d+3) :=
    gsp.trans (max_le cap4 (max_le (by omega) (by omega)))
  have fieldOps : z.fieldOps=s.fieldOps :=
    zo.trans (go.trans (fo.trans (eo.trans (co.trans (bo.trans ao)))))
  have frame : comparePackingFrame s z := frame_trans gF zFrame
  have high_copy (i : ℕ) (hi : i < d+1) : f.fields (10*d+2+i)=s.fields i := by
    rw [ff,Function.update_of_ne (show 10*d+2+i ≠ d by omega),
      eKeep (10*d+2+i) (Or.inr (by omega)),cf,bBank i hi,af,Nat.zero_add]
  have tEq : time+comparePackingFuel d=t6 := by
    simp only [comparePackingFuel]
    omega
  dsimp only
  rw [tEq]
  refine ⟨zp,zr,fieldOps,zsp ▸ cap5,z0,z1,frame,?_,?_,?_,?_,?_⟩
  · intro i hi
    calc
      z.fields i = e.fields i := by rw [zf,gKeep i (Or.inl (by omega)),ff,Function.update_of_ne hi.ne]
      _ = c.fields (3*d+1+i) := by simpa only [Nat.zero_add] using eBank i hi
      _ = s.fields (3*d+1+i) := by rw [cf,bKeep (3*d+1+i) (Or.inl (by omega)),af]
  · rw [zf,gKeep d (Or.inl (by omega)),ff,Function.update_self]
  · intro i hi
    rw [zf,gBank i hi,high_copy i hi]
  · intro i hi
    rw [zf,gKeep (10*d+2+i) (Or.inr (by omega)),high_copy i hi]
  · intro i lo hi
    have above : d + 1 + (d + 1) ≤ i := by omega
    have save : i < 10 * d + 2 ∨ 10 * d + 2 + (d + 1) ≤ i := by
      rcases hi with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    rw [zf,gKeep i (Or.inr above),ff,Function.update_of_ne (by omega : i≠d),
      eKeep i (Or.inr (by omega)),cf,bKeep i save,af]

/-- The packed Euclidean input and backup are ready at the comparison entry. -/
theorem comparePacking_correct (get : ∀ j < 40, code[entry+j]?=(comparePackingCode entry)[j]?)
    (time d : ℕ) (hd : 0 < d)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (r17 : (run code input time).naturals 17=d)
    (r18 : (run code input time).naturals 18=3*d+1)
    (r20 : (run code input time).naturals 20=9*d+1) :
    let s := run code input time
    let z := run code input (time+comparePackingFuel d)
    z.pc=entry+40 ∧ z.status=.running ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace≤max s.fieldSpace (11*d+3) ∧ z.naturals 0=d+1 ∧ z.naturals 1=d+1 ∧
      comparePackingFrame s z ∧
      (∀ i < d, z.fields i=s.fields (3*d+1+i)) ∧ z.fields d=0 ∧
      (∀ i < d+1, z.fields (d+1+i)=s.fields i) ∧
      (∀ i < d+1, z.fields (10*d+2+i)=s.fields i) := by
  obtain ⟨pc',live',ops,space,z0,z1,frame,lo,pad,hi,save,_⟩ :=
    comparePacking_framed get time d hd pc live r17 r18 r20
  exact ⟨pc',live',ops,space,z0,z1,frame,lo,pad,hi,save⟩


end ANTLocal.Ch20.FrobeniusMachine.IPTInput
end

@[expose] public section
namespace ANTLocal.Ch20.FrobeniusMachine.IPTInput

open ANTLocal.Computation.FieldRAM

/-- Place a field one just beyond the two packed banks and subtract it from
the coefficient of X in the first bank. This charges one field subtraction. -/
def subtractPackedX : Program :=
  [.natAdd 56 0 1,.fieldConst 56 1,.natConst 57 1,.fieldSub 57 57 56]

theorem subtractPackedX_correct {F : Type*} [Ring F] {code : Program}
    {input : Input F} {entry : ℕ} (get : ∀ j < 4, code[entry+j]?=subtractPackedX[j]?)
    (time d : ℕ) (hd : 2 ≤ d)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (r0 : (run code input time).naturals 0=d+1)
    (r1 : (run code input time).naturals 1=d+1) :
    let s := run code input time
    let z := run code input (time+4)
    z.pc=entry+4 ∧ z.status=.running ∧ z.fieldOps=s.fieldOps+1 ∧
      z.fieldSpace=max s.fieldSpace (2*d+3) ∧
      z.fields 1=s.fields 1-1 ∧
      (∀ i, i≠1 → i≠2*d+2 → z.fields i=s.fields i) ∧
      (∀ i, i≠56 → i≠57 → z.naturals i=s.naturals i) := by
  have h0 : code[entry]?=some (.natAdd 56 0 1) := by
    exact get 0 (by decide)
  have h1 : code[entry+1]?=some (.fieldConst 56 1) := get 1 (by decide)
  have h2 : code[entry+2]?=some (.natConst 57 1) := get 2 (by decide)
  have h3 : code[entry+3]?=some (.fieldSub 57 57 56) := get 3 (by decide)
  have block : d + 1 + (d + 1) = 2*d+2 := by omega
  simp only [run]
  simp [step,pc,live,h0,h1,h2,h3,nextNat,nextField,touch,r0,r1,block,Int.cast_one,
    Function.update_of_ne (show 1 ≠ 2*d+2 by omega),show 2 ≤ 2*d+3 by omega,
    show 2*d+2+1=2*d+3 by omega, max_assoc]
  refine ⟨?_,?_⟩
  · intro i a b
    simp [Function.update_of_ne a,Function.update_of_ne b]
  · intro i a b
    simp [Function.update_of_ne a,Function.update_of_ne b]

end ANTLocal.Ch20.FrobeniusMachine.IPTInput
end

@[expose] public section
namespace ANTLocal.Ch20.FrobeniusMachine.IPTInput
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.FrobeniusTestMachine ANTLocal.Ch17.DenseBezout ANTLocal.Ch17.LongRemainder

/-- Banks and registers carried through a complete comparison to the next outer
iteration. The accumulator can only overlap Euclidean scratch at degree two. -/
structure PowerComparisonFrame {F : Type*} [Field F]
    (s z : State F) (d q : ℕ) (f a : F[X]) : Prop where
  regs : PowerRegs z d q 0
  backup : ∀ i < d+1, z.fields (10*d+2+i)=f.coeff i
  residue : 3≤d → ∀ i < d, z.fields (3*d+1+i)=a.coeff i
  workZero : ∀ i < 2*d, z.fields (5*d+1+i)=0
  outZero : ∀ i < 2*d, z.fields (7*d+1+i)=0
  highNaturals : ∀ j, 25 ≤ j → j ≤ 48 → z.naturals j=s.naturals j

-- Link the states at the three continuation addresses.
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 3000 in
/-- A prepared reduced residue passes through physical packing, the single
subtraction of X, and the relocated Euclidean decision on the same state.
The measured cost includes the subtraction and retains the physical workspace. -/
theorem compareResidue_framed {F : Type*} [Field F] (code : Program) (input : Input F)
    (time entry d q : ℕ) (f base a : F[X])
    (hd : 2 ≤ d) (df : f.natDegree=d) (hf : f.Monic) (da : a.natDegree<d)
    (packGet : ∀ j < 40, code[entry+j]?=(comparePackingCode entry)[j]?)
    (subGet : ∀ j < 4, code[(entry+40)+j]?=subtractPackedX[j]?)
    (gcdGet : ∀ j < 48, code[(entry+44)+j]?=
      (denseGcdUnitProgram[j]?).map (comparisonRelocate (entry+44) ((entry+44)+48)))
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (regs : PowerRegs (run code input time) d q 0)
    (banks : PowerBanks (run code input time) d f base a) :
    ∃ (fuel : ℕ) (verdict : Bool),
      let s := run code input time
      let z := run code input (time + fuel)
      z.pc=(entry+44)+48 ∧ z.status=.running ∧ z.naturals 2=verdict.toNat ∧
      (verdict=true ↔ IsCoprime (a-X) f) ∧
      z.fieldOps≤s.fieldOps+1+IPTCost.denseGcdCount (d+1) ∧
      z.fieldSpace≤max s.fieldSpace (11*d+3) ∧
      PowerComparisonFrame s z d q f a := by
  obtain ⟨p1,r1,o1,s1,n0,n1,packNats,u1,ud,f1,saved,packFields⟩ :=
    comparePacking_framed packGet time d (by omega) pc live regs.width regs.acc regs.scratch
  try dsimp only at p1 r1 o1 s1 n0 n1 packNats u1 ud f1 saved packFields
  generalize eq1 : time+comparePackingFuel d = t1 at p1 r1 o1 s1 n0 n1 packNats u1 ud f1 saved packFields
  obtain ⟨p2,r2,o2,s2,changed,kept,nats⟩ :=
    subtractPackedX_correct (code := code) (input := input) (entry := entry+40)
      subGet t1 d hd p1 r1 n0 n1
  try dsimp only at p2 r2 o2 s2 changed kept nats
  generalize eq2 : t1+4 = t2 at p2 r2 o2 s2 changed kept nats
  have wn : width f=d+1 := by simp [width,hf.ne_zero,df]
  have ad : (a-X).natDegree≤d :=
    (natDegree_sub_le _ _).trans (max_le da.le (natDegree_X_le.trans (by omega)))
  have wa : width (a-X)≤d+1 := by unfold width; split_ifs <;> omega
  have left : ∀ i < d+1, (run code input t2).fields i=(a-X).coeff i := by
    intro i hi
    by_cases h : i=1
    · subst i
      rw [changed,u1 _ (by omega),banks.acc _ (by omega),Polynomial.coeff_sub]
      simp
    · rw [kept _ h (by omega),Polynomial.coeff_sub,Polynomial.coeff_X,
        if_neg (Ne.symm h),sub_zero]
      by_cases atEnd : i=d
      · subst i
        rw [ud,coeff_eq_zero_of_natDegree_lt da]
      · rw [u1 _ (by omega),banks.acc _ (by omega)]
  have right : ∀ (i : ℕ), i < ANTLocal.Ch17.DenseBezout.width (F := F) f → (run code input t2).fields (d+1+i)=f.coeff i := by
    intro i hi
    rw [wn] at hi
    rw [kept _ (by omega) (by omega),f1 i hi]
    exact banks.modulus i hi
  have w0 := (nats 0 (by decide) (by decide)).trans n0
  have w1 := (nats 1 (by decide) (by decide)).trans n1
  rw [← wn] at w1
  obtain ⟨fuel,b,p3,r3,b3,pass,cost,space,gcdNats,gcdFields⟩ :=
    linkedGcdUnit_correct_from14 code input t2 (entry+44) (d+1) (a-X) f hf.ne_zero wa
      wn.le gcdGet p2 r2 w0 w1 left right
  refine ⟨comparePackingFuel d+4+fuel,b,?_⟩
  have clock : time+(comparePackingFuel d+4+fuel) = t2+fuel := by
    rw [← eq2,← eq1]
    simp only [Nat.add_assoc]
  dsimp only
  rw [clock]
  refine ⟨p3,r3,b3,pass,?_,?_,?_⟩
  · simpa only [o2,o1,IPTCost.denseGcdCount] using cost
  · rw [s2] at space
    apply space.trans
    refine max_le (max_le s1 ?_) ?_ <;>
      exact (show _≤11*d+3 by omega).trans (le_max_right _ _)
  · let z := run code input (t2+fuel)
    let s := run code input time
    have nkeep (j : ℕ) (lo : 14 ≤ j) (hi : j ≤ 48) : z.naturals j=s.naturals j := by
      exact (gcdNats j lo).trans ((nats j (by omega) (by omega)).trans
        (packNats j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)))
    have fkeep (i : ℕ) (lo : 2 * d + 4 ≤ i) (hi : i < 10 * d + 2) : z.fields i=s.fields i := by
      exact (gcdFields i (by omega)).trans ((kept i (by omega) (by omega)).trans
        (packFields i (by omega) (Or.inl hi)))
    refine ⟨?_,?_,?_,?_,?_,fun j hj top ↦ nkeep j (by omega) top⟩
    · exact ⟨(nkeep 14 (by decide) (by decide)).trans regs.exp,
        (nkeep 15 (by decide) (by decide)).trans regs.mask,
        (nkeep 17 (by decide) (by decide)).trans regs.width,
        (nkeep 18 (by decide) (by decide)).trans regs.acc,
        (nkeep 19 (by decide) (by decide)).trans regs.work,
        (nkeep 20 (by decide) (by decide)).trans regs.scratch,
        (nkeep 21 (by decide) (by decide)).trans regs.base,
        (nkeep 22 (by decide) (by decide)).trans regs.one,
        (nkeep 23 (by decide) (by decide)).trans regs.pick,
        (nkeep 24 (by decide) (by decide)).trans regs.out⟩
    · intro i hi
      exact (gcdFields (10*d+2+i) (by omega)).trans
        ((kept _ (by omega) (by omega)).trans ((saved i hi).trans (banks.modulus i hi)))
    · intro wide i hi
      exact (fkeep (3*d+1+i) (by omega) (by omega)).trans (banks.acc i hi)
    · intro i hi
      exact (fkeep (5*d+1+i) (by omega) (by omega)).trans (banks.workZero i hi)
    · intro i hi
      exact (fkeep (7*d+1+i) (by omega) (by omega)).trans (banks.outZero i hi)

/-- Run the packed comparison and expose its verdict and resource bounds. -/
theorem compareResidue_correct {F : Type*} [Field F] (code : Program) (input : Input F)
    (time entry d q : ℕ) (f base a : F[X])
    (hd : 2 ≤ d) (df : f.natDegree=d) (hf : f.Monic) (da : a.natDegree<d)
    (packGet : ∀ j < 40, code[entry+j]?=(comparePackingCode entry)[j]?)
    (subGet : ∀ j < 4, code[(entry+40)+j]?=subtractPackedX[j]?)
    (gcdGet : ∀ j < 48, code[(entry+44)+j]?=
      (denseGcdUnitProgram[j]?).map (comparisonRelocate (entry+44) ((entry+44)+48)))
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (regs : PowerRegs (run code input time) d q 0)
    (banks : PowerBanks (run code input time) d f base a) :
    ∃ (fuel : ℕ) (verdict : Bool),
      let s := run code input time
      let z := run code input (time + fuel)
      z.pc=(entry+44)+48 ∧ z.status=.running ∧ z.naturals 2=verdict.toNat ∧
      (verdict=true ↔ IsCoprime (a-X) f) ∧
      z.fieldOps≤s.fieldOps+1+IPTCost.denseGcdCount (d+1) ∧
      z.fieldSpace≤max s.fieldSpace (11*d+3) := by
  obtain ⟨fuel,v,pc',live',flag,ok,ops,space,_⟩ :=
    compareResidue_framed code input time entry d q f base a hd df hf da packGet subGet gcdGet
      pc live regs banks
  exact ⟨fuel,v,pc',live',flag,ok,ops,space⟩


-- Compose actual run prefixes without evaluating their recursive fuel terms.
set_option maxHeartbeats 2000000 in
/-- One full Frobenius power and its Euclidean comparison execute in a
single run. The Boolean is precisely the coprimality test for that power. -/
theorem powerThenGcd_framed {F : Type*} [Field F] (code : Program) (input : Input F)
    (time entry d q : ℕ) (f u : F[X])
    (hd : 2≤d) (df : f.natDegree=d) (hf : f.Monic) (du : u.natDegree<d)
    (powerGet : ∀ j < 147, code[entry+j]?=(modularPowerCode entry)[j]?)
    (packGet : ∀ j < 40, code[(entry+147)+j]?=(comparePackingCode (entry+147))[j]?)
    (subGet : ∀ j < 4, code[((entry+147)+40)+j]?=subtractPackedX[j]?)
    (gcdGet : ∀ j < 48, code[((entry+147)+44)+j]?=
      (denseGcdUnitProgram[j]?).map
        (comparisonRelocate ((entry+147)+44) (((entry+147)+44)+48)))
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (regs : PowerRegs (run code input time) d q (powerMask (Nat.size q)))
    (banks : PowerBanks (run code input time) d f u 1) :
    ∃ (fuel : ℕ) (verdict : Bool),
      let s := run code input time
      let z := run code input (time+fuel)
      z.pc=((entry+147)+44)+48 ∧ z.status=.running ∧ z.naturals 2=verdict.toNat ∧
      (verdict=true ↔ IsCoprime ((u^q) %ₘ f-X) f) ∧
      z.fieldOps≤s.fieldOps+Nat.size q*(8*d*d)+1+IPTCost.denseGcdCount (d+1) ∧
      z.fieldSpace≤max s.fieldSpace (11*d+3) ∧
      PowerComparisonFrame s z d q f ((u^q) %ₘ f) := by
  let pFuel := Nat.size q*powerRoundFuel d+2
  let t := time+pFuel
  obtain ⟨p,rs,n,mem,op,sp,keep⟩ := modularPower_correct code input time entry d q f u
    powerGet (by omega) hf df du pc live regs banks
  have duq : ((u^q) %ₘ f).natDegree < d := by
    rw [←df]
    apply natDegree_modByMonic_lt _ hf
    intro h
    rw [h,natDegree_one] at df
    omega
  obtain ⟨fuel,b,p',rs',flag,truth,op',sp',frame⟩ :=
    compareResidue_framed code input t (entry+147) d q f u ((u^q) %ₘ f)
      hd df hf duq packGet subGet gcdGet p rs n mem
  have timeEq : time+(pFuel+fuel)=t+fuel := by simp only [t,Nat.add_assoc]
  refine ⟨pFuel+fuel,b,?_⟩
  dsimp only
  rw [timeEq]
  refine ⟨p',rs',flag,truth,?_,?_,?_⟩
  · have opAt : (run code input t).fieldOps=(run code input time).fieldOps+Nat.size q*(8*d*d) := op
    rw [opAt] at op'
    exact op'
  · exact sp'.trans
      (max_le (sp.trans (max_le (le_max_left _ _) ((by omega : 9*d+3≤11*d+3).trans (le_max_right _ _))))
        (le_max_right _ _))
  · exact ⟨frame.regs,frame.backup,frame.residue,frame.workZero,frame.outZero,
      fun j lo hi ↦ (frame.highNaturals j lo hi).trans (keep j lo)⟩

/-- Run one physical power and comparison with the original result interface. -/
theorem powerThenGcd_correct {F : Type*} [Field F] (code : Program) (input : Input F)
    (time entry d q : ℕ) (f u : F[X])
    (hd : 2≤d) (df : f.natDegree=d) (hf : f.Monic) (du : u.natDegree<d)
    (powerGet : ∀ j < 147, code[entry+j]?=(modularPowerCode entry)[j]?)
    (packGet : ∀ j < 40, code[(entry+147)+j]?=(comparePackingCode (entry+147))[j]?)
    (subGet : ∀ j < 4, code[((entry+147)+40)+j]?=subtractPackedX[j]?)
    (gcdGet : ∀ j < 48, code[((entry+147)+44)+j]?=
      (denseGcdUnitProgram[j]?).map
        (comparisonRelocate ((entry+147)+44) (((entry+147)+44)+48)))
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (regs : PowerRegs (run code input time) d q (powerMask (Nat.size q)))
    (banks : PowerBanks (run code input time) d f u 1) :
    ∃ (fuel : ℕ) (verdict : Bool),
      let s := run code input time
      let z := run code input (time+fuel)
      z.pc=((entry+147)+44)+48 ∧ z.status=.running ∧ z.naturals 2=verdict.toNat ∧
      (verdict=true ↔ IsCoprime ((u^q) %ₘ f-X) f) ∧
      z.fieldOps≤s.fieldOps+Nat.size q*(8*d*d)+1+IPTCost.denseGcdCount (d+1) ∧
      z.fieldSpace≤max s.fieldSpace (11*d+3) := by
  obtain ⟨fuel,v,pc',live',flag,ok,ops,space,_⟩ :=
    powerThenGcd_framed code input time entry d q f u hd df hf du powerGet packGet subGet gcdGet
      pc live regs banks
  exact ⟨fuel,v,pc',live',flag,ok,ops,space⟩


end ANTLocal.Ch20.FrobeniusMachine.IPTInput
end

@[expose] public section

namespace ANTLocal.Ch20.FrobeniusMachine.IPTInput

open Polynomial ANTLocal.Computation.FieldRAM

/-- The surviving power controls and the separately saved exponent. -/
structure RestoreRegs {F : Type*} (s : State F) (d q : ℕ) : Prop where
  exponent : s.naturals 48 = q
  mask : s.naturals 15 = 0
  width : s.naturals 17 = d
  acc : s.naturals 18 = 3*d+1
  work : s.naturals 19 = 5*d+1
  scratch : s.naturals 20 = 9*d+1
  base : s.naturals 21 = d+1
  one : s.naturals 22 = 2*d+1
  pick : s.naturals 23 = 4*d+1
  out : s.naturals 24 = 7*d+1

/-- Adapt a framed power comparison to the restoration input registers. -/
theorem RestoreRegs.ofPowerRegs {F : Type*} {s : State F} {d q : ℕ}
    (regs : PowerRegs s d q 0) (exponent : s.naturals 48 = q) : RestoreRegs s d q :=
  ⟨exponent, regs.mask, regs.width, regs.acc, regs.work, regs.scratch,
    regs.base, regs.one, regs.pick, regs.out⟩

/-- Load three copy registers while preserving the address controls. -/
def restoreMoveSetup (src dst : ℕ) : Program :=
  [.natAdd 49 src 58, .natAdd 50 dst 58, .natAdd 51 17 58]

/-- Restore the original divisor, move the newly computed residue into the
base bank, and recreate the two identity banks using the zero work bank. -/
def restorePowerCode (entry : ℕ) : Program :=
  [.natConst 57 1, .natConst 58 0, .natAdd 56 20 17, .natAdd 56 56 57,
   .natAdd 49 56 58, .natConst 50 0, .natAdd 51 17 57] ++
  copyBankCode (entry+7) ++ restoreMoveSetup 18 21 ++
  copyBankCode (entry+18) ++ restoreMoveSetup 19 22 ++
  copyBankCode (entry+29) ++ restoreMoveSetup 19 18 ++
  copyBankCode (entry+40) ++
  [.fieldConst 22 1, .fieldConst 18 1, .natAdd 14 48 58]

/-- Four bank copies and the uncharged setup and exit instructions. -/
def restorePowerFuel (d : ℕ) : ℕ :=
  24*d+37

/-- The restored exponent and fixed copy registers account for every
natural-register write, preserving the comparison flag and outer counter. -/
def restorePowerNaturalFrame {F : Type*} (s z : State F) : Prop :=
  ∀ i, i ≠ 14 → i ≠ 49 → i ≠ 50 → i ≠ 51 → i ≠ 54 → i ≠ 55 →
    i ≠ 56 → i ≠ 57 → i ≠ 58 → z.naturals i = s.naturals i

private theorem restore_nat_trans {F : Type*} {s u z : State F}
    (h : restorePowerNaturalFrame s u) (k : restorePowerNaturalFrame u z) :
    restorePowerNaturalFrame s z :=
  fun i a b c d e f g l m ↦ (k i a b c d e f g l m).trans (h i a b c d e f g l m)

private theorem restore_nat_of_copy {F : Type*} {s z : State F}
    (h : copyNaturalFrame s z) : restorePowerNaturalFrame s z :=
  fun i _ a b c d e _ _ _ ↦ h i a b c d e

private def FetchRestore (code : Program) (entry : ℕ) : Prop :=
  ∀ j < 51, code[entry+j]? = (restorePowerCode entry)[j]?

variable {F : Type*} [Ring F] {code : Program} {input : Input F} {entry : ℕ}

set_option maxHeartbeats 500000 in
private theorem restore_start (fetch : FetchRestore code entry) (t d : ℕ)
    (pc : (run code input t).pc = entry) (live : (run code input t).status = .running)
    (r17 : (run code input t).naturals 17 = d) (r20 : (run code input t).naturals 20 = 9*d+1) :
    let s := run code input t
    let z := run code input (t+7)
    z.pc=entry+7 ∧ z.status=.running ∧ z.fields=s.fields ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace ∧
      z.naturals 49=10*d+2 ∧ z.naturals 50=0 ∧ z.naturals 51=d+1 ∧ z.naturals 58=0 ∧
      restorePowerNaturalFrame s z := by
  have r0 : code[entry]? = some (.natConst 57 1) := fetch 0 (by decide)
  have r1 : code[entry+1]? = some (.natConst 58 0) := fetch 1 (by decide)
  have r2 : code[entry+2]? = some (.natAdd 56 20 17) := fetch 2 (by decide)
  have r3 : code[entry+3]? = some (.natAdd 56 56 57) := fetch 3 (by decide)
  have r4 : code[entry+4]? = some (.natAdd 49 56 58) := fetch 4 (by decide)
  have r5 : code[entry+5]? = some (.natConst 50 0) := fetch 5 (by decide)
  have r6 : code[entry+6]? = some (.natAdd 51 17 57) := fetch 6 (by decide)
  simp only [run]
  simp [step, pc, live, r0,r1,r2,r3,r4,r5,r6, nextNat, Nat.add_assoc, r17,r20,
    restorePowerNaturalFrame]
  constructor
  · omega
  · intro i _ a b c _ _ g l m
    simp only [Function.update_of_ne a, Function.update_of_ne b, Function.update_of_ne c,
      Function.update_of_ne g, Function.update_of_ne l, Function.update_of_ne m]

private theorem restore_move {pos src dst : ℕ}
    (fetch : ∀ j < 3, code[pos+j]? = (restoreMoveSetup src dst)[j]?) (t a b d : ℕ)
    (pc : (run code input t).pc=pos) (live : (run code input t).status=.running)
    (sr : (run code input t).naturals src=a) (dr : (run code input t).naturals dst=b)
    (width : (run code input t).naturals 17=d) (zero : (run code input t).naturals 58=0)
    (sep : dst ≠ 49) :
    let s := run code input t
    let z := run code input (t+3)
    z.pc=pos+3 ∧ z.status=.running ∧ z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace=s.fieldSpace ∧ z.naturals 49=a ∧ z.naturals 50=b ∧ z.naturals 51=d ∧
      copyNaturalFrame s z := by
  have f0 : code[pos]? = some (.natAdd 49 src 58) := fetch 0 (by decide)
  have f1 : code[pos+1]? = some (.natAdd 50 dst 58) := fetch 1 (by decide)
  have f2 : code[pos+2]? = some (.natAdd 51 17 58) := fetch 2 (by decide)
  simp only [run]
  simp [step,pc,live,f0,f1,f2,nextNat,sr,dr,width,zero,Function.update_of_ne sep,
    copyNaturalFrame]
  intro i g h k _ _
  simp only [Function.update_of_ne g, Function.update_of_ne h, Function.update_of_ne k]

private theorem restore_finish (fetch : FetchRestore code entry) (t d q : ℕ)
    (pc : (run code input t).pc=entry+48) (live : (run code input t).status=.running)
    (r22 : (run code input t).naturals 22=2*d+1) (r18 : (run code input t).naturals 18=3*d+1)
    (r48 : (run code input t).naturals 48=q) (r58 : (run code input t).naturals 58=0) :
    let s := run code input t
    let z := run code input (t+3)
    z.pc=entry+51 ∧ z.status=.running ∧
      z.fields=Function.update (Function.update s.fields (2*d+1) 1) (3*d+1) 1 ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace=max s.fieldSpace (3*d+2) ∧
      z.naturals 14=q ∧ restorePowerNaturalFrame s z := by
  have f0 : code[entry+48]? = some (.fieldConst 22 1) := fetch 48 (by decide)
  have f1 : code[entry+49]? = some (.fieldConst 18 1) := fetch 49 (by decide)
  have f2 : code[entry+50]? = some (.natAdd 14 48 58) := fetch 50 (by decide)
  have cap : 2*d+2 ≤ 3*d+2 := by omega
  simp only [run]
  simp [step,pc,live,f0,f1,f2,nextNat,nextField,touch,r22,r18,r48,r58,Int.cast_one,
    Nat.add_assoc,max_assoc,cap,restorePowerNaturalFrame]
  intro i g _ _ _ _ _ _ _ _
  simp only [Function.update_of_ne g]


private theorem RestoreRegs.keep {F : Type*} {s z : State F} {d q : ℕ}
    (regs : RestoreRegs s d q) (frame : restorePowerNaturalFrame s z) :
    RestoreRegs z d q := by
  exact ⟨
    (frame 48 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans regs.exponent,
    (frame 15 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans regs.mask,
    (frame 17 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans regs.width,
    (frame 18 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans regs.acc,
    (frame 19 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans regs.work,
    (frame 20 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans regs.scratch,
    (frame 21 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans regs.base,
    (frame 22 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans regs.one,
    (frame 23 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans regs.pick,
    (frame 24 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans regs.out⟩

private theorem RestoreRegs.result {F : Type*} {s : State F} {d q : ℕ}
    (regs : RestoreRegs s d q) (q14 : s.naturals 14 = q) : PowerRegs s d q 0 :=
  ⟨q14, regs.mask, regs.width, regs.acc, regs.work, regs.scratch,
    regs.base, regs.one, regs.pick, regs.out⟩

set_option maxHeartbeats 2500000 in
/-- The physical output of restoration is again a valid modular-power state.
A preserved zero work bank provides the zero coefficients of both identities.
The field-operation count is unchanged, and every address above the rebuilt
banks is framed, including the high backup of the divisor. -/
theorem restorePower_correct {F : Type*} [Field F] (code : Program) (input : Input F)
    (time entry d q : ℕ) (f residue : F[X])
    (fetch : ∀ j < 51, code[entry+j]? = (restorePowerCode entry)[j]?)
    (hd : 3 ≤ d) (pc : (run code input time).pc = entry)
    (live : (run code input time).status = .running)
    (regs : RestoreRegs (run code input time) d q)
    (saved : ∀ i < d+1, (run code input time).fields (10*d+2+i) = f.coeff i)
    (res : ∀ i < d, (run code input time).fields (3*d+1+i) = residue.coeff i)
    (work : ∀ i < 2*d, (run code input time).fields (5*d+1+i)=0)
    (out : ∀ i < 2*d, (run code input time).fields (7*d+1+i)=0) :
    let s := run code input time
    let z := run code input (time+restorePowerFuel d)
    z.pc = entry+51 ∧ z.status = .running ∧ PowerRegs z d q 0 ∧
      PowerBanks z d f residue 1 ∧ z.fieldOps = s.fieldOps ∧
      z.fieldSpace ≤ max s.fieldSpace (11*d+3) ∧ restorePowerNaturalFrame s z ∧
      (∀ i, 4*d+1 ≤ i → z.fields i = s.fields i) := by
  let s := run code input time
  obtain ⟨t0,h0⟩ : ∃ t, time+7 = t := ⟨_,rfl⟩
  obtain ⟨t1,h1⟩ : ∃ t, t0+2+6*(d+1)+1 = t := ⟨_,rfl⟩
  obtain ⟨t2,h2⟩ : ∃ t, t1+3 = t := ⟨_,rfl⟩
  obtain ⟨t3,h3⟩ : ∃ t, t2+2+6*d+1 = t := ⟨_,rfl⟩
  obtain ⟨t4,h4⟩ : ∃ t, t3+3 = t := ⟨_,rfl⟩
  obtain ⟨t5,h5⟩ : ∃ t, t4+2+6*d+1 = t := ⟨_,rfl⟩
  obtain ⟨t6,h6⟩ : ∃ t, t5+3 = t := ⟨_,rfl⟩
  obtain ⟨t7,h7⟩ : ∃ t, t6+2+6*d+1 = t := ⟨_,rfl⟩
  obtain ⟨t8,h8⟩ : ∃ t, t7+3 = t := ⟨_,rfl⟩
  let w0 := run code input t0
  let w1 := run code input t1
  let w2 := run code input t2
  let w3 := run code input t3
  let w4 := run code input t4
  let w5 := run code input t5
  let w6 := run code input t6
  let w7 := run code input t7
  let w8 := run code input t8
  have copyGet1 : ∀ j < 8,
      code[(entry+7)+j]? = (copyBankCode (entry+7))[j]? := by
    intro j hj
    interval_cases j
    · exact fetch 7 (by decide)
    · exact fetch 8 (by decide)
    · exact fetch 9 (by decide)
    · exact fetch 10 (by decide)
    · exact fetch 11 (by decide)
    · exact fetch 12 (by decide)
    · exact fetch 13 (by decide)
    · exact fetch 14 (by decide)
  have copyGet2 : ∀ j < 8,
      code[(entry+18)+j]? = (copyBankCode (entry+18))[j]? := by
    intro j hj
    interval_cases j
    · exact fetch 18 (by decide)
    · exact fetch 19 (by decide)
    · exact fetch 20 (by decide)
    · exact fetch 21 (by decide)
    · exact fetch 22 (by decide)
    · exact fetch 23 (by decide)
    · exact fetch 24 (by decide)
    · exact fetch 25 (by decide)
  have copyGet3 : ∀ j < 8,
      code[(entry+29)+j]? = (copyBankCode (entry+29))[j]? := by
    intro j hj
    interval_cases j
    · exact fetch 29 (by decide)
    · exact fetch 30 (by decide)
    · exact fetch 31 (by decide)
    · exact fetch 32 (by decide)
    · exact fetch 33 (by decide)
    · exact fetch 34 (by decide)
    · exact fetch 35 (by decide)
    · exact fetch 36 (by decide)
  have copyGet4 : ∀ j < 8,
      code[(entry+40)+j]? = (copyBankCode (entry+40))[j]? := by
    intro j hj
    interval_cases j
    · exact fetch 40 (by decide)
    · exact fetch 41 (by decide)
    · exact fetch 42 (by decide)
    · exact fetch 43 (by decide)
    · exact fetch 44 (by decide)
    · exact fetch 45 (by decide)
    · exact fetch 46 (by decide)
    · exact fetch 47 (by decide)
  have moveGet1 : ∀ j < 3,
      code[(entry+15)+j]? = (restoreMoveSetup 18 21)[j]? := by
    intro j hj
    interval_cases j
    · exact fetch 15 (by decide)
    · exact fetch 16 (by decide)
    · exact fetch 17 (by decide)
  have moveGet2 : ∀ j < 3,
      code[(entry+26)+j]? = (restoreMoveSetup 19 22)[j]? := by
    intro j hj
    interval_cases j
    · exact fetch 26 (by decide)
    · exact fetch 27 (by decide)
    · exact fetch 28 (by decide)
  have moveGet3 : ∀ j < 3,
      code[(entry+37)+j]? = (restoreMoveSetup 19 18)[j]? := by
    intro j hj
    interval_cases j
    · exact fetch 37 (by decide)
    · exact fetch 38 (by decide)
    · exact fetch 39 (by decide)
  have start := restore_start (code:=code) (input:=input) (entry:=entry) fetch time d
    pc live regs.width regs.scratch
  rw [h0] at start
  obtain ⟨p0,l0,f0,o0,s0,a0,b0,n0,k0,frame0⟩ := start
  have first := copyBank_correct (code:=code) (input:=input) (entry:=entry+7) copyGet1
    t0 (10*d+2) 0 (d+1) (Or.inr (by omega)) p0 l0 a0 b0 n0
  rw [h1] at first
  obtain ⟨p1,l1,o1,s1,frm1,mem1,keep1⟩ := first
  have frame1 := restore_nat_trans frame0 (restore_nat_of_copy frm1)
  have controls1 := regs.keep frame1
  have zero1 : w1.naturals 58 = 0 :=
    (frm1 58 (by decide) (by decide) (by decide) (by decide) (by decide)).trans k0
  have prep1 := restore_move (code:=code) (input:=input) (pos:=entry+15)
    (src:=18) (dst:=21) moveGet1 t1 (3*d+1) (d+1) d
    p1 l1 controls1.acc controls1.base controls1.width
    zero1 (by decide)
  rw [h2] at prep1
  obtain ⟨p2,l2,f2,o2,s2,a2,b2,n2,frm2⟩ := prep1
  have copied1 := copyBank_correct (code:=code) (input:=input) (entry:=entry+18) copyGet2
    t2 (3*d+1) (d+1) d (Or.inr (by omega)) p2 l2 a2 b2 n2
  rw [h3] at copied1
  obtain ⟨p3,l3,o3,s3,frm3,mem3,keep3⟩ := copied1
  have frame3 := restore_nat_trans frame1
    (restore_nat_trans (restore_nat_of_copy frm2) (restore_nat_of_copy frm3))
  have controls3 := regs.keep frame3
  have zero3 : w3.naturals 58 = 0 :=
    (frm3 58 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((frm2 58 (by decide) (by decide) (by decide) (by decide) (by decide)).trans zero1)
  have prep2 := restore_move (code:=code) (input:=input) (pos:=entry+26)
    (src:=19) (dst:=22) moveGet2 t3 (5*d+1) (2*d+1) d
    p3 l3 controls3.work controls3.one controls3.width
    zero3 (by decide)
  rw [h4] at prep2
  obtain ⟨p4,l4,f4,o4,s4,a4,b4,n4,frm4⟩ := prep2
  have copied2 := copyBank_correct (code:=code) (input:=input) (entry:=entry+29) copyGet3
    t4 (5*d+1) (2*d+1) d (Or.inr (by omega)) p4 l4 a4 b4 n4
  rw [h5] at copied2
  obtain ⟨p5,l5,o5,s5,frm5,mem5,keep5⟩ := copied2
  have frame5 := restore_nat_trans frame3
    (restore_nat_trans (restore_nat_of_copy frm4) (restore_nat_of_copy frm5))
  have controls5 := regs.keep frame5
  have zero5 : w5.naturals 58 = 0 :=
    (frm5 58 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((frm4 58 (by decide) (by decide) (by decide) (by decide) (by decide)).trans zero3)
  have prep3 := restore_move (code:=code) (input:=input) (pos:=entry+37)
    (src:=19) (dst:=18) moveGet3 t5 (5*d+1) (3*d+1) d
    p5 l5 controls5.work controls5.acc controls5.width
    zero5 (by decide)
  rw [h6] at prep3
  obtain ⟨p6,l6,f6,o6,s6,a6,b6,n6,frm6⟩ := prep3
  have copied3 := copyBank_correct (code:=code) (input:=input) (entry:=entry+40) copyGet4
    t6 (5*d+1) (3*d+1) d (Or.inr (by omega)) p6 l6 a6 b6 n6
  rw [h7] at copied3
  obtain ⟨p7,l7,o7,s7,frm7,mem7,keep7⟩ := copied3
  have frame7 := restore_nat_trans frame5
    (restore_nat_trans (restore_nat_of_copy frm6) (restore_nat_of_copy frm7))
  have controls7 := regs.keep frame7
  have zero7 : w7.naturals 58 = 0 :=
    (frm7 58 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((frm6 58 (by decide) (by decide) (by decide) (by decide) (by decide)).trans zero5)

  have finish := restore_finish (code:=code) (input:=input) (entry:=entry) fetch t7 d q
    p7 l7 controls7.one controls7.acc controls7.exponent zero7
  rw [h8] at finish
  obtain ⟨p8,l8,f8,o8,s8,q14,frameFinish⟩ := finish
  have frame8 := restore_nat_trans frame7 frameFinish
  have registers := (regs.keep frame8).result q14
  have ops : w8.fieldOps = s.fieldOps :=
    o8.trans (o7.trans (o6.trans (o5.trans (o4.trans (o3.trans (o2.trans (o1.trans o0)))))))
  let space := max s.fieldSpace (11*d+3)
  have limit : 11*d+3 ≤ space := le_max_right _ _
  have cap0 : w0.fieldSpace ≤ space := by rw [s0]; exact le_max_left _ _
  have cap1 : w1.fieldSpace ≤ space :=
    s1.trans (max_le cap0 (max_le (by omega) (by omega)))
  have cap2 : w2.fieldSpace ≤ space := s2 ▸ cap1
  have cap3 : w3.fieldSpace ≤ space :=
    s3.trans (max_le cap2 (max_le (by omega) (by omega)))
  have cap4 : w4.fieldSpace ≤ space := s4 ▸ cap3
  have cap5 : w5.fieldSpace ≤ space :=
    s5.trans (max_le cap4 (max_le (by omega) (by omega)))
  have cap6 : w6.fieldSpace ≤ space := s6 ▸ cap5
  have cap7 : w7.fieldSpace ≤ space :=
    s7.trans (max_le cap6 (max_le (by omega) (by omega)))
  have cap8 : w8.fieldSpace ≤ space := s8 ▸ max_le cap7 (by omega)
  have preserve1 (i : ℕ) (h : d+1 ≤ i) : w1.fields i = s.fields i := by
    rw [keep1 i (Or.inr (by omega)),f0]
  have preserve3 (i : ℕ) (h : i < d+1 ∨ 2*d+1 ≤ i) : w3.fields i = w1.fields i := by
    rw [keep3 i (by omega),f2]
  have preserve5 (i : ℕ) (h : i < 2*d+1 ∨ 3*d+1 ≤ i) : w5.fields i = w3.fields i := by
    rw [keep5 i (by omega),f4]
  have preserve7 (i : ℕ) (h : i < 3*d+1 ∨ 4*d+1 ≤ i) : w7.fields i = w5.fields i := by
    rw [keep7 i (by omega),f6]
  have preserve8 (i : ℕ) (u : i ≠ 2*d+1) (a : i ≠ 3*d+1) : w8.fields i = w7.fields i := by
    rw [f8,Function.update_of_ne a,Function.update_of_ne u]
  have keepHigh (i : ℕ) (hi : 4*d+1 ≤ i) : w8.fields i = s.fields i := by
    rw [preserve8 i (by omega) (by omega),preserve7 i (Or.inr hi),
      preserve5 i (Or.inr (by omega)),preserve3 i (Or.inr (by omega)),preserve1 i (by omega)]
  have banks : PowerBanks w8 d f residue 1 := by
    constructor
    · intro i hi
      rw [preserve8 i (by omega) (by omega),preserve7 i (Or.inl (by omega)),
        preserve5 i (Or.inl (by omega)),preserve3 i (Or.inl hi)]
      simpa only [Nat.zero_add,f0,saved i hi] using mem1 i hi
    · intro i hi
      rw [preserve8 (d+1+i) (by omega) (by omega),preserve7 _ (Or.inl (by omega)),
        preserve5 _ (Or.inl (by omega)),mem3 i hi,f2,preserve1 _ (by omega),res i hi]
    · intro i hi
      by_cases h : i=0
      · subst i
        simp [w8,f8,Function.update_of_ne (show 2*d+1 ≠ 3*d+1 by omega)]
      · rw [preserve8 (2*d+1+i) (by omega) (by omega),preserve7 _ (Or.inl (by omega)),
          mem5 i hi,f4,preserve3 _ (Or.inr (by omega)),preserve1 _ (by omega),work i (by omega)]
        simp [Polynomial.coeff_one,h]
    · intro i hi
      by_cases h : i=0
      · subst i
        simp [w8,f8]
      · rw [preserve8 (3*d+1+i) (by omega) (by omega),mem7 i hi,f6,preserve5 _ (Or.inr (by omega)),
          preserve3 _ (Or.inr (by omega)),preserve1 _ (by omega),work i (by omega)]
        simp [Polynomial.coeff_one,h]
    · intro i hi
      rw [keepHigh _ (by omega),work i hi]
    · intro i hi
      rw [keepHigh _ (by omega),out i hi]
  have eq : time+restorePowerFuel d=t8 := by
    unfold restorePowerFuel
    omega
  dsimp only
  rw [eq]
  exact ⟨p8,l8,registers,banks,ops,cap8,frame8,keepHigh⟩

end ANTLocal.Ch20.FrobeniusMachine.IPTInput

end

@[expose] public section
namespace ANTLocal.Ch20.FrobeniusMachine.IPTOuter

open Polynomial ANTLocal.Computation.FieldRAM ANTLocal.Ch20.IPTAssembly

/-- The physical banks just before an IPT comparison. Register 48 holds
the field cardinality across all preprocessing and Euclidean steps. -/
structure OuterReady {F : Type*} [Field F] (s : State F)
    (entry d q left : ℕ) (f residue : F[X]) : Prop where
  pc : s.pc=entry
  running : s.status=.running
  regs : PowerRegs s d q (powerMask (Nat.size q))
  banks : PowerBanks s d f residue 1
  left : s.naturals 44=left
  saved : s.naturals 48=q
  degree : residue.natDegree<d

private def roundEndpoint {F : Type*} [Field F] (z : State F)
    (entry d q left : ℕ) (f next : F[X]) (b : Bool) : Prop :=
  if b=true ∧ 0<left-1 then OuterReady z entry d q (left-1) f next
  else z.status=.done ∧ readOutput z=⟨[b.toNat],[]⟩

private theorem outerLoop_fromRound {F : Type*} [Field F] [DecidableEq F]
    (code : Program) (input : Input F) (entry d q : ℕ) (f : F[X])
    (stepRound : ∀ (time left : ℕ) (u : F[X]),
      0<left → left≤d/2 → OuterReady (run code input time) entry d q left f u →
      ∃ fuel : ℕ,
        let s := run code input time
        let z := run code input (time+fuel)
        let v := frobeniusStep q f u
        z.fieldOps≤s.fieldOps+IPTCost.testBudget d q ∧
        z.fieldSpace≤max s.fieldSpace (11*d+3) ∧
        roundEndpoint z entry d q left f v (gcdBit f v))
    (left time : ℕ) (u : F[X]) (pos : 0<left) (bound : left≤d/2)
    (ready : OuterReady (run code input time) entry d q left f u) :
    ∃ fuel : ℕ,
      let s := run code input time
      let z := run code input (time+fuel)
      z.status=.done ∧ readOutput z=⟨[(earlyLoop q f left u).toNat],[]⟩ ∧
      z.fieldOps≤s.fieldOps+left*IPTCost.testBudget d q ∧
      z.fieldSpace≤max s.fieldSpace (11*d+3) := by
  induction left generalizing time u with
  | zero => omega
  | succ n ih =>
    let v := frobeniusStep q f u
    let b := gcdBit f v
    obtain ⟨first,ops,space,after⟩ := stepRound time (n+1) u pos bound ready
    change roundEndpoint (run code input (time+first)) entry d q (n+1) f v b at after
    by_cases h : b=true ∧ 0<n
    · have h' : b=true ∧ 0 < n+1-1 := by simp [h]
      unfold roundEndpoint at after
      rw [if_pos h', Nat.add_sub_cancel] at after
      obtain ⟨remaining,done,out,cost,endSpace⟩ := ih (time+first) v h.2 (by omega) after
      have outEq : earlyLoop q f (n+1) u = earlyLoop q f n v :=
        earlyLoop_continue q f u n h.1
      refine ⟨first+remaining,?_⟩
      dsimp only
      rw [← Nat.add_assoc,outEq]
      refine ⟨done,out,?_,endSpace.trans (max_le space (le_max_right _ _))⟩
      rw [Nat.succ_mul]
      omega
    · have h' : ¬ (b=true ∧ 0 < n+1-1) := by simpa using h
      unfold roundEndpoint at after
      obtain ⟨done,out⟩ := if_neg h' ▸ after
      have outEq : earlyLoop q f (n+1) u = b := by
        by_cases hb : b=true
        · have hn : n=0 := Nat.eq_zero_of_not_pos (fun hn => h ⟨hb,hn⟩)
          subst n
          rw [earlyLoop_continue q f u 0 hb, earlyLoop, hb]
        · have hf : b=false := Bool.eq_false_of_not_eq_true hb
          exact (earlyLoop_exit q f u n hb).trans hf.symm
      refine ⟨first,done,?_,?_,space⟩
      · simpa only [outEq] using out
      · rw [Nat.succ_mul]
        omega

private theorem gcdFlag_eq {F : Type*} [Field F] [DecidableEq F]
    (f u : F[X]) (hf : f.Monic) (b : Bool)
    (truth : b=true ↔ IsCoprime (u-X) f) : b = gcdBit f u := by
  have hg : EuclideanDomain.gcd (u-X) f ≠ 0 := by
    intro h
    have hdiv := EuclideanDomain.gcd_dvd_right (u-X) f
    rw [h,zero_dvd_iff] at hdiv
    exact hf.ne_zero hdiv
  have h : gcdBit f u=true ↔ IsCoprime (u-X) f := by
    rw [gcdBit, decide_eq_true_eq, ← EuclideanDomain.gcd_isUnit_iff,
      Polynomial.isUnit_iff_degree_eq_zero, degree_eq_natDegree hg]
    simp
  have eq : b=true ↔ gcdBit f u=true := truth.trans h.symm
  cases b <;> cases e : gcdBit f u <;> simp_all

private theorem highestMask_eq {q : ℕ} (hq : 0<q) :
    powerMask (Nat.size q) = 2^(Nat.size q-1) := by
  cases h : Nat.size q with
  | zero => have z := Nat.size_pos.mpr hq; omega
  | succ n => simp [powerMask]

open ANTLocal.Ch20.FrobeniusMachine.IPTInput ANTLocal.Ch20.FrobeniusMachine.PowerControl
open ANTLocal.Ch20.FrobeniusTestMachine ANTLocal.Ch17.LongRemainder

def compareGcdCode (entry : ℕ) : Program :=
  (denseGcdUnitProgram.take 48).map (comparisonRelocate entry (entry+48))

def outerBodyCode (entry : ℕ) : Program :=
  modularPowerCode entry ++ comparePackingCode (entry+147) ++ subtractPackedX ++ compareGcdCode (entry+191) ++
    advanceCounterCode (entry+244) ++ testGuardCode (entry+244) (entry+247) (entry+307) ++
    restorePowerCode (entry+247) ++ highestMaskCode (entry+298) ++ [.jump entry] ++ finishCode

private theorem compareGcdCode_length (entry : ℕ) : (compareGcdCode entry).length=48 := by
  rw [compareGcdCode,List.length_map]
  rfl

/-- The return block is shared by the positive-degree dispatcher. -/
theorem outerBodyCode_length (entry : ℕ) : (outerBodyCode entry).length=311 := by
  rw [outerBodyCode]
  simp only [List.length_append,modularPowerCode_length,compareGcdCode_length]
  rfl

private theorem fetchBodyBlock (code full left block right : Program) (entry offset : ℕ)
    (same : full = left ++ block ++ right) (len : left.length=offset)
    (total : full.length=311)
    (fetch : ∀ j < 311, code[entry+j]?=full[j]?) (j : ℕ) (hj : j<block.length) :
    code[entry+offset+j]?=block[j]? := by
  have bound : offset+j<311 := by
    rw [same,List.length_append,List.length_append,len] at total
    omega
  rw [Nat.add_assoc,fetch (offset+j) bound,same,List.append_assoc]
  rw [List.getElem?_append_right (by rw [len]; omega : left.length≤offset+j),
    len,Nat.add_sub_cancel_left,List.getElem?_append_left hj]

private structure BodyFetch (code : Program) (e : ℕ) : Prop where
  power : ∀ j<147, code[e+j]?=(modularPowerCode e)[j]?
  pack : ∀ j<40, code[e+147+j]?=(comparePackingCode (e+147))[j]?
  sub : ∀ j<4, code[e+187+j]?=subtractPackedX[j]?
  gcd : ∀ j<48, code[e+191+j]?=(denseGcdUnitProgram[j]?).map (comparisonRelocate (e+191) (e+239))
  count : ∀ j<5, code[e+239+j]?=(advanceCounterCode (e+244))[j]?
  guard : ∀ j<3, code[e+244+j]?=(testGuardCode (e+244) (e+247) (e+307))[j]?
  restore : ∀ j<51, code[e+247+j]?=(restorePowerCode (e+247))[j]?
  mask : ∀ j<8, code[e+298+j]?=(highestMaskCode (e+298))[j]?
  back : code[e+306]?=some (.jump e)
  done : ∀ j<4, code[e+307+j]?=finishCode[j]?

private theorem bodyFetch (code : Program) (e : ℕ)
    (fetch : ∀ j < 311, code[e+j]?=(outerBodyCode e)[j]?) : BodyFetch code e := by
  let A := modularPowerCode e
  let B := comparePackingCode (e+147)
  let C := subtractPackedX
  let D := compareGcdCode (e+191)
  let E := advanceCounterCode (e+244)
  let G := testGuardCode (e+244) (e+247) (e+307)
  let H := restorePowerCode (e+247)
  let I := highestMaskCode (e+298)
  let J : Program := [.jump e]
  let K := finishCode
  have la : A.length=147 := modularPowerCode_length _
  have lb : B.length=40 := rfl
  have lc : C.length=4 := rfl
  have ld : D.length=48 := compareGcdCode_length _
  have le : E.length=5 := rfl
  have lg : G.length=3 := rfl
  have lh : H.length=51 := rfl
  have li : I.length=8 := rfl
  have lj : J.length=1 := rfl
  have lk : K.length=4 := rfl
  have total := outerBodyCode_length e
  have same : outerBodyCode e=A++B++C++D++E++G++H++I++J++K := rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    simpa only [Nat.add_zero] using fetchBodyBlock code (outerBodyCode e) [] A
      (B++C++D++E++G++H++I++J++K) e 0
      (by simpa only [List.nil_append,List.append_assoc] using same) rfl total fetch j (la.symm ▸ hj)
  · intro j hj
    exact fetchBodyBlock code (outerBodyCode e) A B (C++D++E++G++H++I++J++K) e 147
      (by simpa only [List.append_assoc] using same) la total fetch j (lb.symm ▸ hj)
  · intro j hj
    exact fetchBodyBlock code (outerBodyCode e) (A++B) C (D++E++G++H++I++J++K) e 187
      (by simpa only [List.append_assoc] using same) (by simp [la,lb]) total fetch j (lc.symm ▸ hj)
  · intro j hj
    have h := fetchBodyBlock code (outerBodyCode e) (A++B++C) D (E++G++H++I++J++K) e 191
      (by simpa only [List.append_assoc] using same) (by simp [la,lb,lc]) total fetch j (ld.symm ▸ hj)
    simpa only [D,compareGcdCode,List.getElem?_map,List.getElem?_take_of_lt hj,
      Nat.add_assoc,Nat.reduceAdd] using h
  · intro j hj
    exact fetchBodyBlock code (outerBodyCode e) (A++B++C++D) E (G++H++I++J++K) e 239
      (by simpa only [List.append_assoc] using same) (by simp [la,lb,lc,ld]) total fetch j (le.symm ▸ hj)
  · intro j hj
    exact fetchBodyBlock code (outerBodyCode e) (A++B++C++D++E) G (H++I++J++K) e 244
      (by simpa only [List.append_assoc] using same) (by simp [la,lb,lc,ld,le]) total fetch j (lg.symm ▸ hj)
  · intro j hj
    exact fetchBodyBlock code (outerBodyCode e) (A++B++C++D++E++G) H (I++J++K) e 247
      (by simpa only [List.append_assoc] using same) (by simp [la,lb,lc,ld,le,lg]) total fetch j (lh.symm ▸ hj)
  · intro j hj
    exact fetchBodyBlock code (outerBodyCode e) (A++B++C++D++E++G++H) I (J++K) e 298
      (by simpa only [List.append_assoc] using same) (by simp [la,lb,lc,ld,le,lg,lh]) total fetch j (li.symm ▸ hj)
  · have h := fetchBodyBlock code (outerBodyCode e) (A++B++C++D++E++G++H++I) J K e 306
      (by simpa only [List.append_assoc] using same) (by simp [la,lb,lc,ld,le,lg,lh,li]) total fetch 0 (by rw [lj]; decide)
    exact h
  · intro j hj
    exact fetchBodyBlock code (outerBodyCode e) (A++B++C++D++E++G++H++I++J) K [] e 307
      (by simpa only [List.append_assoc,List.append_nil] using same)
      (by simp [la,lb,lc,ld,le,lg,lh,li,lj]) total fetch j (lk.symm ▸ hj)


private theorem powerRegs_withMask {F : Type*} {s z : State F} {d q old new : ℕ}
    (regs : PowerRegs s d q old) (mask : z.naturals 15=new)
    (keep : ∀ j, 14≤j → j≤24 → j≠15 → z.naturals j=s.naturals j) :
    PowerRegs z d q new :=
  ⟨(keep 14 (by decide) (by decide) (by decide)).trans regs.exp,mask,
   (keep 17 (by decide) (by decide) (by decide)).trans regs.width,
   (keep 18 (by decide) (by decide) (by decide)).trans regs.acc,
   (keep 19 (by decide) (by decide) (by decide)).trans regs.work,
   (keep 20 (by decide) (by decide) (by decide)).trans regs.scratch,
   (keep 21 (by decide) (by decide) (by decide)).trans regs.base,
   (keep 22 (by decide) (by decide) (by decide)).trans regs.one,
   (keep 23 (by decide) (by decide) (by decide)).trans regs.pick,
   (keep 24 (by decide) (by decide) (by decide)).trans regs.out⟩

private theorem powerBanks_ofFieldEq {F : Type*} [Field F] {s z : State F} {d : ℕ}
    {f a r : F[X]} (same : z.fields=s.fields) (banks : PowerBanks s d f a r) :
    PowerBanks z d f a r := by
  exact ⟨fun i hi => same ▸ banks.modulus i hi,
    fun i hi => same ▸ banks.base i hi,
    fun i hi => same ▸ banks.unit i hi,
    fun i hi => same ▸ banks.acc i hi,
    fun i hi => same ▸ banks.workZero i hi,
    fun i hi => same ▸ banks.outZero i hi⟩

private def routeFuel (b : Bool) : ℕ := 5+(if b then 3 else 2)

set_option maxHeartbeats 1400000 in
-- Separate the five-instruction counter from the short branch that reads it.
private theorem routeAfterCompare {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time e left : ℕ) (b : Bool)
    (fetch : BodyFetch code e)
    (pc : (run code input time).pc=e+239) (running : (run code input time).status=.running)
    (count : (run code input time).naturals 44=left)
    (flag : (run code input time).naturals 2=b.toNat) :
    let s := run code input time
    let z := run code input (time+routeFuel b)
    z.pc=(if b=true ∧ 0<left-1 then e+247 else e+307) ∧ z.status=.running ∧
    z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace ∧ z.fields=s.fields ∧
    z.naturals 44=left-1 ∧ z.naturals 47=b.toNat ∧
    (∀ j, j≠44 → j≠45 → j≠46 → j≠47 → z.naturals j=s.naturals j) := by
  obtain ⟨p,l,o,s,m,n44,n47,frame⟩ := advanceCounter_correct code input time (e+239)
    (e+244) left b fetch.count pc running count flag
  generalize tt : time+5=t at p l o s m n44 n47 frame
  obtain ⟨p',l',o',s',m',n'⟩ := testGuard_correct code input t (e+244) (e+247) (e+307)
    (left-1) b fetch.guard p l n44 n47
  have te : time+routeFuel b=t+(if b then 3 else 2) := by simp only [routeFuel,Nat.add_assoc,← tt]
  dsimp only
  rw [te]
  refine ⟨p',l',o'.trans o,s'.trans s,m'.trans m,?_,?_,?_⟩
  · rw [n',Function.update_of_ne (by decide : (44:ℕ)≠46)]
    exact n44
  · rw [n',Function.update_of_ne (by decide : (47:ℕ)≠46)]
    exact n47
  · intro j a c d f
    rw [n',Function.update_of_ne d]
    exact frame j a c d f

private def returnFuel (d q : ℕ) : ℕ :=
  restorePowerFuel d+(4+4*(Nat.size q-1)+1)+1

private theorem jumpBack {F : Type*} [Ring F] (code : Program) (input : Input F)
    (time e : ℕ) (fetch : code[e+306]?=some (.jump e))
    (pc : (run code input time).pc=e+306) (running : (run code input time).status=.running) :
    run code input (time+1) = {(run code input time) with pc := e} := by
  simp [run,step,pc,running,fetch]

set_option maxHeartbeats 2500000 in
-- Combine restoration, mask recomputation, and the single backward jump.
private theorem returnToPower {F : Type*} [Field F] (code : Program) (input : Input F)
    (time e d q left : ℕ) (f u : F[X])
    (fetch : BodyFetch code e)
    (hd : 3≤d) (hq : 0<q) (du : u.natDegree<d)
    (pc : (run code input time).pc=e+247) (live : (run code input time).status=.running)
    (regs : PowerRegs (run code input time) d q 0)
    (count : (run code input time).naturals 44=left)
    (savedQ : (run code input time).naturals 48=q)
    (backup : ∀ i<d+1, (run code input time).fields (10*d+2+i)=f.coeff i)
    (residue : ∀ i<d, (run code input time).fields (3*d+1+i)=u.coeff i)
    (work : ∀ i<2*d, (run code input time).fields (5*d+1+i)=0)
    (out : ∀ i<2*d, (run code input time).fields (7*d+1+i)=0) :
    let s := run code input time
    let z := run code input (time+returnFuel d q)
    OuterReady z e d q left f u ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace≤max s.fieldSpace (11*d+3) := by
  obtain ⟨p,l,r,b,o,s,frame,_⟩ := restorePower_correct code input time (e+247) d q f u
    fetch.restore hd pc live (RestoreRegs.ofPowerRegs regs savedQ) backup residue work out
  generalize tt : time+restorePowerFuel d=t at p l r b o s frame
  have pe : (run code input t).pc=e+298 := by simpa only [Nat.add_assoc,Nat.reduceAdd] using p
  obtain ⟨p',mask,maskKeep⟩ := highestMask_correct fetch.mask q t hq pe l r.exp
  generalize tu : t+4+4*(Nat.size q-1)+1=t' at p' mask maskKeep
  have pe' : (run code input t').pc=e+306 := by simpa only [Nat.add_assoc,Nat.reduceAdd] using p'
  have live' := maskKeep.1.trans l
  have control : PowerRegs (run code input t') d q (powerMask (Nat.size q)) :=
    powerRegs_withMask r (mask.trans (highestMask_eq hq).symm)
      (fun j a c d => maskKeep.2.2.2.2 j d (by omega) (by omega) (by omega))
  have banks := powerBanks_ofFieldEq maskKeep.2.1 b
  have next44 : (run code input t').naturals 44=left :=
    (maskKeep.2.2.2.2 44 (by decide) (by decide) (by decide) (by decide)).trans
      ((frame 44 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans count)
  have next48 : (run code input t').naturals 48=q :=
    (maskKeep.2.2.2.2 48 (by decide) (by decide) (by decide) (by decide)).trans
      ((frame 48 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans savedQ)
  have te : time+returnFuel d q=t'+1 := by
    unfold returnFuel
    rw [← tu,← tt]
    omega
  have jump := jumpBack code input t' e fetch.back pe' live'
  dsimp only
  rw [te,jump]
  refine ⟨⟨rfl,live',?_,?_,next44,next48,du⟩,
    maskKeep.2.2.1.trans o,maskKeep.2.2.2.1 ▸ s⟩
  · exact powerRegs_withMask control control.mask (fun _ _ _ _ => rfl)
  · exact powerBanks_ofFieldEq (s := run code input t') rfl banks


set_option maxHeartbeats 3000000 in
-- The comparison may consume a data-dependent fuel. Keep its endpoint symbolic.
private theorem outerRound {F : Type*} [Field F] [DecidableEq F]
    (code : Program) (input : Input F) (time e d q left : ℕ) (f u : F[X])
    (hd : 2≤d) (df : f.natDegree=d) (hf : f.Monic) (hq : 0<q)
    (pos : 0<left) (bound : left≤d/2) (get : BodyFetch code e)
    (ready : OuterReady (run code input time) e d q left f u) :
    ∃ fuel : ℕ,
      let s := run code input time
      let z := run code input (time+fuel)
      let v := frobeniusStep q f u
      z.fieldOps≤s.fieldOps+IPTCost.testBudget d q ∧
      z.fieldSpace≤max s.fieldSpace (11*d+3) ∧
      roundEndpoint z e d q left f v (gcdBit f v) := by
  let v := frobeniusStep q f u
  have subGet (j : ℕ) (hj : j<4) : code[(e+147)+40+j]?=subtractPackedX[j]? := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using get.sub j hj
  have gcdGet (j : ℕ) (hj : j<48) : code[(e+147)+44+j]?=
      (denseGcdUnitProgram[j]?).map (comparisonRelocate ((e+147)+44) (((e+147)+44)+48)) := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using get.gcd j hj
  obtain ⟨fuel,b,p,l,flag,truth,ops,space,cmp⟩ := powerThenGcd_framed code input time e d q f u
    hd df hf ready.degree get.power get.pack subGet gcdGet ready.pc ready.running ready.regs ready.banks
  have cmpPc : (run code input (time+fuel)).pc=e+239 := by
    simpa only [Nat.add_assoc,Nat.reduceAdd] using p
  have vb : b = gcdBit f v := gcdFlag_eq f v hf b truth
  have count : (run code input (time+fuel)).naturals 44=left :=
    (cmp.highNaturals 44 (by decide) (by decide)).trans ready.left
  have savedQ : (run code input (time+fuel)).naturals 48=q :=
    (cmp.highNaturals 48 (by decide) (by decide)).trans ready.saved
  have powerCost : Nat.size q*(8*d*d)=8*d^2*Nat.size q := by ring
  have budget : (run code input (time+fuel)).fieldOps≤(run code input time).fieldOps+IPTCost.testBudget d q := by
    rw [powerCost] at ops
    unfold IPTCost.testBudget
    omega
  generalize tc : time+fuel=t1 at cmpPc l flag budget space cmp count savedQ
  obtain ⟨p2,l2,o2,s2,f2,c2,b2,keep⟩ := routeAfterCompare code input t1 e left b get cmpPc l count flag
  generalize tg : t1+routeFuel b=t2 at p2 l2 o2 s2 f2 c2 b2 keep
  by_cases again : b=true ∧ 0<left-1
  · rw [if_pos again] at p2
    have wide : 3≤d := by have := again.2; omega
    have vdeg : v.natDegree<d := by
      unfold v frobeniusStep
      rw [← df]
      apply natDegree_modByMonic_lt _ hf
      intro one
      rw [one,natDegree_one] at df
      omega
    have saved₂ : (run code input t2).naturals 48=q :=
      (keep 48 (by decide) (by decide) (by decide) (by decide)).trans savedQ
    have regs₂ : PowerRegs (run code input t2) d q 0 :=
      powerRegs_withMask cmp.regs
        ((keep 15 (by decide) (by decide) (by decide) (by decide)).trans cmp.regs.mask)
        (fun j lo hi _ => keep j (by omega) (by omega) (by omega) (by omega))
    have bk (i : ℕ) (hi : i<d+1) : (run code input t2).fields (10*d+2+i)=f.coeff i := by
      rw [f2]
      exact cmp.backup i hi
    have fieldRes (i : ℕ) (hi : i<d) : (run code input t2).fields (3*d+1+i)=v.coeff i := by
      rw [f2]
      exact cmp.residue wide i hi
    have work (i : ℕ) (hi : i<2*d) : (run code input t2).fields (5*d+1+i)=0 := by
      rw [f2]
      exact cmp.workZero i hi
    have out (i : ℕ) (hi : i<2*d) : (run code input t2).fields (7*d+1+i)=0 := by
      rw [f2]
      exact cmp.outZero i hi
    obtain ⟨restored,of_,sf⟩ := returnToPower code input t2 e d q (left-1) f v
      get wide hq vdeg p2 l2 regs₂ c2 saved₂ bk fieldRes work out
    refine ⟨fuel+routeFuel b+returnFuel d q,?_⟩
    have total : time+(fuel+routeFuel b+returnFuel d q)=t2+returnFuel d q := by
      rw [← tg,← tc]
      simp only [Nat.add_assoc]
    dsimp only
    rw [total]
    refine ⟨?_,?_,?_⟩
    · rw [of_,o2]
      exact budget
    · rw [s2] at sf
      exact sf.trans (max_le space (le_max_right _ _))
    · rw [← vb, roundEndpoint, if_pos again]
      exact restored
  · rw [if_neg again] at p2
    obtain ⟨done,output,of_,sf⟩ := finish_correct code input t2 (e+307) b get.done p2 l2 b2
    refine ⟨fuel+routeFuel b+4,?_⟩
    have total : time+(fuel+routeFuel b+4)=t2+4 := by
      rw [← tg,← tc]
      simp only [Nat.add_assoc]
    dsimp only
    rw [total]
    refine ⟨?_,?_,?_⟩
    · rw [of_,o2]
      exact budget
    · rw [sf,s2]
      exact space
    · rw [← vb, roundEndpoint, if_neg again]
      exact ⟨done,output⟩

/-- Execute the actual repeated Frobenius and GCD comparisons in one ambient
program, returning immediately after the first failed test or after the last
successful test. The field charge is one test budget per possible round. -/
theorem outerBody_correct {F : Type*} [Field F] [DecidableEq F]
    (code : Program) (input : Input F) (time e d q left : ℕ) (f u : F[X])
    (hd : 2≤d) (df : f.natDegree=d) (hf : f.Monic) (hq : 0<q)
    (pos : 0<left) (bound : left≤d/2)
    (fetch : ∀ j<311, code[e+j]?=(outerBodyCode e)[j]?)
    (ready : OuterReady (run code input time) e d q left f u) :
    ∃ fuel : ℕ,
      let s := run code input time
      let z := run code input (time+fuel)
      z.status=.done ∧ readOutput z=⟨[(earlyLoop q f left u).toNat],[]⟩ ∧
      z.fieldOps≤s.fieldOps+left*IPTCost.testBudget d q ∧
      z.fieldSpace≤max s.fieldSpace (11*d+3) := by
  have get := bodyFetch code e fetch
  exact outerLoop_fromRound code input e d q f
    (fun time i u good small prep => outerRound code input time e d q i f u hd df hf hq good small get prep)
    left time u pos bound ready

end ANTLocal.Ch20.FrobeniusMachine.IPTOuter
end

@[expose] public section

namespace ANTLocal.Ch20.FrobeniusMachine.OuterEntry
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.FrobeniusMachine.IPTInput ANTLocal.Ch20.FrobeniusMachine.PowerControl

/-- Set the first verdict to acceptance and save the field size in a
register retained by all field routines. -/
def seedControls : Program := [.natConst 47 1, .natConst 46 0, .natAdd 48 14 46]

def entryPrefix : Program := prelude ++ seedControls ++ testGuardCode 29 32 339

def fullCode (body : Program) : Program := entryPrefix ++ body

def startupFuel (q : ℕ) : ℕ := preludeFuel q+6

theorem entryPrefix_length : entryPrefix.length=32 := rfl

private theorem fetch_block (left middle right : Program) (j : ℕ) (hj : j < middle.length) :
    (left ++ middle ++ right)[left.length+j]?=middle[j]? := by
  rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left hj]

private theorem seed_get (body : Program) (j : ℕ) (h : j<3) :
    (fullCode body)[26+j]?=seedControls[j]? := by
  have e := fetch_block prelude seedControls (testGuardCode 29 32 339 ++ body) j h
  simpa only [fullCode,entryPrefix,List.append_assoc,show prelude.length=26 from rfl] using e

private theorem guard_get (body : Program) (j : ℕ) (h : j<3) :
    (fullCode body)[29+j]?=(testGuardCode 29 32 339)[j]? := by
  have e := fetch_block (prelude ++ seedControls) (testGuardCode 29 32 339) body j h
  simpa only [fullCode,entryPrefix,List.append_assoc,
    show (prelude ++ seedControls).length=29 from rfl] using e

private def KeepNats {F : Type*} (s z : State F) : Prop :=
  ∀ i, i ≠ 46 → i ≠ 47 → i ≠ 48 → z.naturals i=s.naturals i

private theorem seed_executes {F : Type*} [Ring F] (body : Program)
    (input : Input F) (t q : ℕ)
    (pc : (run (fullCode body) input t).pc=26)
    (live : (run (fullCode body) input t).status=.running)
    (q14 : (run (fullCode body) input t).naturals 14=q) :
    let s := run (fullCode body) input t
    let z := run (fullCode body) input (t+3)
    z.pc=29 ∧ z.status=.running ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace ∧
      z.fields=s.fields ∧ z.naturals 47=1 ∧ z.naturals 48=q ∧ KeepNats s z := by
  have h0 : (fullCode body)[26]?=some (.natConst 47 1) := seed_get body 0 (by decide)
  have h1 : (fullCode body)[27]?=some (.natConst 46 0) := seed_get body 1 (by decide)
  have h2 : (fullCode body)[28]?=some (.natAdd 48 14 46) := seed_get body 2 (by decide)
  simp only [run]
  simp [step,pc,live,h0,h1,h2,nextNat,q14,KeepNats]
  intro i a b c
  simp only [Function.update_of_ne a,Function.update_of_ne b,Function.update_of_ne c]

-- The intermediate header state is shared by the guard and the saved registers.
set_option maxHeartbeats 1500000 in
private theorem gate_executes {F : Type*} [Ring F] (body : Program)
    (input : Input F) (t q left : ℕ)
    (pc : (run (fullCode body) input t).pc=26)
    (live : (run (fullCode body) input t).status=.running)
    (q14 : (run (fullCode body) input t).naturals 14=q)
    (r44 : (run (fullCode body) input t).naturals 44=left) :
    let s := run (fullCode body) input t
    let z := run (fullCode body) input (t+6)
    z.pc=(if 0<left then 32 else 339) ∧ z.status=.running ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace=s.fieldSpace ∧ z.fields=s.fields ∧
      z.naturals 47=1 ∧ z.naturals 48=q ∧ KeepNats s z := by
  obtain ⟨p,r,o,m,f,b,n,keep⟩ := seed_executes body input t q pc live q14
  have leftAt := (keep 44 (by decide) (by decide) (by decide)).trans r44
  generalize hSeed : t+3=t1 at p r o m f b n keep leftAt
  obtain ⟨p',r',o',m',f',nat⟩ := testGuard_correct (fullCode body) input t1
    29 32 339 left true (guard_get body) p r leftAt b
  simp only [Bool.true_eq, true_and, if_true] at p' r' o' m' f' nat
  have clock : t+6=t1+3 := by omega
  dsimp only
  rw [clock]
  refine ⟨p',r',o'.trans o,m'.trans m,f'.trans f,?_,?_,?_⟩
  · rwa [nat,Function.update_of_ne (by decide : 47≠46)]
  · rwa [nat,Function.update_of_ne (by decide : 48≠46)]
  · intro i h46 h47 h48
    rw [nat,Function.update_of_ne h46]
    exact keep i h46 h47 h48

private theorem fields_zero_to_out {F : Type*} [Field F] {s : State F} {f : F[X]} {q : ℕ}
    (ready : InputReady s f q) (i : ℕ) (hi : i < 2*f.natDegree) :
    s.fields (7*f.natDegree+1+i) = 0 := by
  rw [show 7*f.natDegree+1+i = 5*f.natDegree+1+(2*f.natDegree+i) by omega]
  exact ready.cleared _ (by omega)

private theorem power_mask_eq (q : ℕ) (hq : 0<q) :
    powerMask (Nat.size q)=2^(Nat.size q-1) := by
  cases h : Nat.size q with
  | zero => have p := Nat.size_pos.mpr hq; omega
  | succ n => simp [powerMask]

private theorem startupPower_state {F : Type*} [Field F] (f : F[X]) (q : ℕ)
    (hf : f.Monic) (hd : 2≤f.natDegree) (hq : 0<q) (s z : State F)
    (ready : InputReady s f q)
    (p : z.pc=(if 0<f.natDegree/2 then 32 else 339)) (r : z.status=.running)
    (o : z.fieldOps=s.fieldOps) (m : z.fieldSpace=s.fieldSpace) (fields : z.fields=s.fields)
    (saved : z.naturals 48=q) (keep : KeepNats s z) :
    let d := f.natDegree
    z.pc=32 ∧ z.status=.running ∧ PowerRegs z d q (powerMask (Nat.size q)) ∧
      PowerBanks z d f (iptFrobeniusResidue q f 0) 1 ∧ z.naturals 44=d/2 ∧
      z.naturals 48=q ∧ (iptFrobeniusResidue q f 0).natDegree<d ∧ z.fieldOps=0 ∧
      z.fieldSpace≤3*d+2 := by
  let d := f.natDegree
  have k (i : ℕ) (a : i≠46) (b : i≠47) (c : i≠48) :
      z.naturals i=s.naturals i := keep i a b c
  have hmask : z.naturals 15=powerMask (Nat.size q) :=
    (k 15 (by decide) (by decide) (by decide)).trans
      (ready.mask15.trans (power_mask_eq q hq).symm)
  have pr : PowerRegs z d q (powerMask (Nat.size q)) :=
    ⟨(k 14 (by decide) (by decide) (by decide)).trans ready.q14,hmask,
      (k 17 (by decide) (by decide) (by decide)).trans ready.width17,
      (k 18 (by decide) (by decide) (by decide)).trans ready.acc18,
      (k 19 (by decide) (by decide) (by decide)).trans ready.work19,
      (k 20 (by decide) (by decide) (by decide)).trans ready.scratch20,
      (k 21 (by decide) (by decide) (by decide)).trans ready.base21,
      (k 22 (by decide) (by decide) (by decide)).trans ready.unit22,
      (k 23 (by decide) (by decide) (by decide)).trans ready.selector23,
      (k 24 (by decide) (by decide) (by decide)).trans ready.out24⟩
  have bank : PowerBanks z d f X 1 := by
    have eq : z.fields=s.fields := fields
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro i hi; rw [eq]; exact ready.modulus i (by omega)
    · intro i hi; rw [eq]; exact ready.base i hi
    · intro i hi; rw [eq]; exact ready.unit i hi
    · intro i hi; rw [eq]; exact ready.accumulator i hi
    · intro i hi; rw [eq]; exact ready.cleared i (by omega)
    · intro i hi; rw [eq]; exact fields_zero_to_out ready i hi
  have red : iptFrobeniusResidue q f 0=(X : F[X]) := by
    rw [iptFrobeniusResidue]
    apply (modByMonic_eq_self_iff hf).mpr
    rw [degree_X,degree_eq_natDegree hf.ne_zero]
    exact_mod_cast (show 1<f.natDegree by omega)
  refine ⟨?_,r,pr,?_,(k 44 (by decide) (by decide) (by decide)).trans ready.remaining44,
    saved,?_,o.trans ready.free, m ▸ ready.space⟩
  · have pos : 0 < f.natDegree / 2 := by omega
    simpa only [if_pos pos] using p
  · rw [red]; exact bank
  · rw [red,natDegree_X]; omega


/-- A monic input of degree at least two enters the real first test
with the source residue and every required physical bank. -/
theorem startupPower {F : Type*} [Field F] (f : F[X]) (q : ℕ) (body : Program)
    (hf : f.Monic) (hd : 2 ≤ f.natDegree) (hq : 0 < q) :
    let d := f.natDegree
    let s := run (fullCode body) (polynomialInput [q] [f]) (startupFuel q)
    s.pc=32 ∧ s.status=.running ∧ PowerRegs s d q (powerMask (Nat.size q)) ∧
      PowerBanks s d f (iptFrobeniusResidue q f 0) 1 ∧ s.naturals 44=d/2 ∧
      s.naturals 48=q ∧ (iptFrobeniusResidue q f 0).natDegree<d ∧ s.fieldOps=0 ∧
      s.fieldSpace≤3*d+2 := by
  let d := f.natDegree
  let code := fullCode body
  let input := polynomialInput [q] [f]
  have ready : InputReady (run code input (preludeFuel q)) f q := by
    simpa only [code,fullCode,entryPrefix,List.append_assoc] using
      prelude_correct f q (seedControls ++ testGuardCode 29 32 339 ++ body) hd hq
  generalize beforeTime : preludeFuel q = t at ready
  have stage := gate_executes body input t q (d/2) ready.pc ready.status ready.q14 ready.remaining44
  obtain ⟨p,r,o,m,fields,_,saved,keep⟩ := stage
  let z := run code input (t+6)
  have out := startupPower_state f q hf hd hq (run code input t) z ready
    p r o m fields saved keep
  have clock : startupFuel q=t+6 := by rw [startupFuel,beforeTime]
  change _ ∧ _ ∧ PowerRegs (run code input (startupFuel q)) d q _ ∧ _
  rw [clock]
  exact out

end ANTLocal.Ch20.FrobeniusMachine.OuterEntry
end


@[expose] public section
namespace ANTLocal.Ch20.FrobeniusMachine.OuterEntry
open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.FrobeniusMachine.IPTInput ANTLocal.Ch20.FrobeniusMachine.PowerControl

private structure InitialCounters {F : Type*} (s : State F) (pc d q : ℕ) : Prop where
  atPC : s.pc=pc
  live : s.status=.running
  left : s.naturals 44=d/2
  exp : s.naturals 14=q
  free : s.fieldOps=0
  cap : s.fieldSpace≤3*d+2

private theorem afterMaskCounters {F : Type*} [Field F] (code : Program) (input : Input F)
    (t d q : ℕ) (hq : 0<q) (ready : InitialCounters (run code input t) 18 d q)
    (fetch : ∀ j<8, code[18+j]?=(highestMaskCode 18)[j]?) :
    InitialCounters (run code input (t+4+4*(Nat.size q-1)+1)) 26 d q := by
  obtain ⟨pc,_,frame⟩ := highestMask_correct fetch q t hq ready.atPC ready.live ready.exp
  have keep (i : ℕ) (a : i≠15) (b : i≠40) (c : i≠42) (e : i≠43) :=
    frame.2.2.2.2 i a b c e
  refine ⟨pc,frame.1.trans ready.live,
    (keep 44 (by decide) (by decide) (by decide) (by decide)).trans ready.left,
    (keep 14 (by decide) (by decide) (by decide) (by decide)).trans ready.exp,
    frame.2.2.1.trans ready.free,?_⟩
  exact frame.2.2.2.1.le.trans ready.cap

private theorem preludeCounters {F : Type*} [Field F] (f : F[X]) (q : ℕ) (body : Program)
    (hd : 0<f.natDegree) (hq : 0<q) :
    InitialCounters
      (run (fullCode body) (polynomialInput [q] [f]) (preludeFuel q)) 26 f.natDegree q := by
  let code := fullCode body
  let input := polynomialInput [q] [f]
  let d := f.natDegree
  have setup : ∀ j<18, code[0+j]?=setupCode[j]? := by
    intro j hj
    have e := fetch_block [] setupCode (highestMaskCode 18 ++ seedControls ++
      testGuardCode 29 32 339 ++ body) j hj
    simpa only [code,fullCode,entryPrefix,prelude,List.append_assoc,
      List.nil_append,List.length_nil] using e
  have mask : ∀ j<8, code[18+j]?=(highestMaskCode 18)[j]? := by
    intro j hj
    have e := fetch_block setupCode (highestMaskCode 18)
      (seedControls ++ testGuardCode 29 32 339 ++ body) j hj
    simpa only [code,fullCode,entryPrefix,prelude,List.append_assoc,
      show setupCode.length=18 from rfl] using e
  obtain ⟨hq0,hd0,inSpace,_⟩ := setup_input_headers q f
  have zeroCharge : (run code input 0).fieldOps = 0 := rfl
  have smallSpace : (run code input 0).fieldSpace ≤ 3*d+2 := by
    change (initial input).fieldSpace ≤ 3*d+2
    rw [show (initial input).fieldSpace=d+1 from inSpace]
    omega
  have trace := setup_executes code input 0 0 d q hd setup rfl rfl hq0 hd0
  simp only [Nat.zero_add] at trace
  obtain ⟨pc,live,free,space,_,exp,_,_,_,_,_,_,_,_,left⟩ := trace
  have ready : InitialCounters (run code input 18) 18 d q :=
    ⟨pc,live,left,exp,free.trans zeroCharge,space.trans (max_le smallSpace le_rfl)⟩
  exact afterMaskCounters code input 18 d q hq ready mask

private theorem accept_from_finish {F : Type*} [Field F] (code : Program) (input : Input F)
    (time : ℕ) (fetch : ∀ j < 4, code[339+j]? = finishCode[j]?)
    (pc : (run code input time).pc = 339) (live : (run code input time).status = .running)
    (flag : (run code input time).naturals 47 = 1)
    (ops : (run code input time).fieldOps = 0) (space : (run code input time).fieldSpace ≤ 5) :
    ComputesWithWorkspace code input ⟨[1], []⟩ 0 5 := by
  let s := run code input time
  let z := run code input (time+4)
  obtain ⟨done,out,free,cap⟩ := finish_correct code input time 339 true fetch pc live flag
  refine ⟨time+4,0,z.fieldSpace,⟨done,out,free.trans ops,rfl⟩,le_rfl,?_⟩
  exact cap.le.trans (space.trans (Nat.le_add_left _ _))

-- Verify the transition using symbolic clock values before entering the finish block.
set_option maxHeartbeats 1100000 in
private theorem linear_from_prelude {F : Type*} [Field F] (body : Program) (input : Input F)
    (time q : ℕ) (ready : InitialCounters (run (fullCode body) input time) 26 1 q)
    (fetch : ∀ j < 4, (fullCode body)[339+j]? = finishCode[j]?) :
    ComputesWithWorkspace (fullCode body) input ⟨[1], []⟩ 0 5 := by
  have left : (run (fullCode body) input time).naturals 44 = 0 := ready.left
  have gate := gate_executes body input time q 0 ready.atPC ready.live ready.exp left
  obtain ⟨after, clock⟩ : ∃ after, time+6=after := ⟨_,rfl⟩
  rw [clock] at gate
  obtain ⟨pc,live,ops,space,_,flag,_,_⟩ := gate
  have atFinish : (run (fullCode body) input after).pc = 339 := by simpa using pc
  exact accept_from_finish (fullCode body) input after fetch atFinish live flag
    (ops.trans ready.free) (space.le.trans ready.cap)

/-- The same program reports acceptance on monic linear input without
entering the first power or touching field arithmetic. -/
theorem startupLinear {F : Type*} [Field F] (f : F[X]) (q : ℕ) (body : Program)
    (hf : f.Monic) (hdegree : f.natDegree=1) (hq : 0<q)
    (fetch : ∀ j<4, (fullCode body)[339+j]?=finishCode[j]?) :
    Irreducible f ∧ ComputesWithWorkspace (fullCode body)
      (polynomialInput [q] [f]) ⟨[1],[]⟩ 0 5 := by
  have degree : f.degree = 1 := by rw [degree_eq_natDegree hf.ne_zero,hdegree];rfl
  refine ⟨Polynomial.irreducible_of_degree_eq_one degree,?_⟩
  have hd : 0 < f.natDegree := by omega
  have ready := preludeCounters f q body hd hq
  obtain ⟨t, clock⟩ : ∃ t, preludeFuel q=t := ⟨_,rfl⟩
  rw [clock,hdegree] at ready
  exact linear_from_prelude body (polynomialInput [q] [f]) t q ready fetch

end ANTLocal.Ch20.FrobeniusMachine.OuterEntry

end


@[expose] public section
namespace ANTLocal.Ch20.FrobeniusMachine.OuterEntry

open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM

/-- A finished physical run gives the book's output and workspace
specification. The loop charge is bounded before converting the measured
space to the auxiliary-workspace convention. -/
theorem physicalIpt_trace_book {F : Type*} [Field F] [Fintype F]
    (code : Program) (f : F[X]) (hd : 0 < f.natDegree)
    (fuel : ℕ) (b : Bool)
    (correct : b = true ↔ Irreducible f)
    (done : (run code (polynomialInput [Fintype.card F] [f]) fuel).status = .done)
    (out : readOutput (run code (polynomialInput [Fintype.card F] [f]) fuel) = ⟨[b.toNat], []⟩)
    (ops : (run code (polynomialInput [Fintype.card F] [f]) fuel).fieldOps ≤
      (f.natDegree / 2) * IPTCost.testBudget f.natDegree (Fintype.card F))
    (space : (run code (polynomialInput [Fintype.card F] [f]) fuel).fieldSpace ≤
      11 * f.natDegree + 3) :
    ∃ o : Output F,
      o.fields = [] ∧
      ((o.naturals = [1] ∧ Irreducible f) ∨ (o.naturals = [0] ∧ ¬ Irreducible f)) ∧
      ComputesWithWorkspace code (polynomialInput [Fintype.card F] [f]) o
        (25 * f.natDegree ^ 3 * Nat.size (Fintype.card F)) (25 * (f.natDegree + 1) ^ 2) := by
  let input := polynomialInput [Fintype.card F] [f]
  let s := run code input fuel
  let r : Output F := ⟨[b.toNat], []⟩
  have hq : 0 < Nat.size (Fintype.card F) := Nat.size_pos.mpr Fintype.card_pos
  have total : (f.natDegree / 2) * IPTCost.testBudget f.natDegree (Fintype.card F) ≤
      25 * f.natDegree ^ 3 * Nat.size (Fintype.card F) := by
    simpa using IPTCost.concrete_loop_budget f.natDegree (Fintype.card F) hd hq
  have cap : 11 * f.natDegree + 3 ≤ 25 * (f.natDegree + 1) ^ 2 := by
    nlinarith [Nat.zero_le (f.natDegree ^ 2)]
  refine ⟨r, rfl, ?_, fuel, s.fieldOps, s.fieldSpace, ⟨done, out, rfl, rfl⟩,
    ops.trans total, space.trans (cap.trans (Nat.le_add_left _ _))⟩
  cases b with
  | false =>
    exact Or.inr ⟨rfl, fun h ↦ Bool.false_ne_true (correct.mpr h)⟩
  | true =>
    exact Or.inl ⟨rfl, correct.mp rfl⟩

/-- The linear branch uses the same program, with the explicit zero-charge
verdict and its measured workspace inflated to the common book bound. -/
theorem physicalIpt_linear_book {F : Type*} [Field F] [Fintype F]
    (code : Program) (f : F[X]) (linear : f.natDegree = 1)
    (irreducible : Irreducible f)
    (run : ComputesWithWorkspace code (polynomialInput [Fintype.card F] [f]) ⟨[1], []⟩ 0 5) :
    ∃ o : Output F,
      o.fields = [] ∧
      ((o.naturals = [1] ∧ Irreducible f) ∨ (o.naturals = [0] ∧ ¬ Irreducible f)) ∧
      ComputesWithWorkspace code (polynomialInput [Fintype.card F] [f]) o
        (25 * f.natDegree ^ 3 * Nat.size (Fintype.card F)) (25 * (f.natDegree + 1) ^ 2) := by
  obtain ⟨fuel, ops, space, ran, ho, hs⟩ := run
  refine ⟨⟨[1], []⟩, rfl, Or.inl ⟨rfl, irreducible⟩, fuel, ops, space, ran,
    ho.trans (Nat.zero_le _), ?_⟩
  rw [linear]
  exact hs.trans (Nat.add_le_add_left (by decide : 5 ≤ 25 * (1 + 1) ^ 2) _)

end ANTLocal.Ch20.FrobeniusMachine.OuterEntry
end

@[expose] public section
namespace ANTLocal.Ch20

open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.FrobeniusMachine
open ANTLocal.Ch20.FrobeniusMachine.IPTInput
open ANTLocal.Ch20.FrobeniusMachine.IPTOuter
open ANTLocal.Ch20.FrobeniusMachine.OuterEntry

set_option maxHeartbeats 2600000 in
-- Keep the startup and loop times abstract while assembling the physical trace.
/-- The same finite program covers both the linear branch and the repeated
Frobenius and GCD tests, with the measured field-operation and workspace bounds. -/
theorem irreducibility_test_algorithm :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F],
      ∀ f : F[X], f.Monic → 0 < f.natDegree →
        ∃ out : FieldRAM.Output F,
          out.fields=[] ∧
          ((out.naturals=[1] ∧ Irreducible f) ∨ (out.naturals=[0] ∧ ¬ Irreducible f)) ∧
          FieldRAM.ComputesWithWorkspace code (polynomialInput [Fintype.card F] [f]) out
            (C*f.natDegree^3*Nat.size (Fintype.card F)) (C*(f.natDegree+1)^2) := by
  let body := outerBodyCode 32
  let code := fullCode body
  have prefixLength : entryPrefix.length = 32 := entryPrefix_length
  have placed : ∀ j < 311, code[32+j]? = (outerBodyCode 32)[j]? := by
    intro j _
    change (entryPrefix ++ body)[32+j]? = body[j]?
    have room : entryPrefix.length ≤ 32 + j := by rw [prefixLength];omega
    rw [List.getElem?_append_right room, prefixLength, Nat.add_sub_cancel_left]
  have finishGet : ∀ j < 4, code[339+j]? = finishCode[j]? :=
    (ANTLocal.Ch20.FrobeniusMachine.IPTOuter.bodyFetch code 32 placed).done
  refine ⟨code, 25, by decide, ?_⟩
  intro F _ _ f hf hd
  classical
  let d := f.natDegree
  let q := Fintype.card F
  have hq : 0 < q := Fintype.card_pos
  by_cases linear : f.natDegree = 1
  · obtain ⟨prime, ran⟩ := startupLinear f q body hf linear hq finishGet
    exact physicalIpt_linear_book code f linear prime ran
  · have large : 2 ≤ d := by dsimp [d]; omega
    obtain ⟨t, ht⟩ : ∃ t, startupFuel q = t := ⟨_, rfl⟩
    let input := polynomialInput [q] [f]
    let u := iptFrobeniusResidue q f 0
    have entered := startupPower f q body hf large hq
    rw [ht] at entered
    obtain ⟨pc, live, regs, banks, remaining, saved, small, free, cap⟩ := entered
    have ready : OuterReady (run code input t) 32 d q (d/2) f u :=
      ⟨pc, live, regs, banks, remaining, saved, small⟩
    have count : 0 < d/2 := by omega
    obtain ⟨fuel, done, out, ops, space⟩ :=
      outerBody_correct code input t 32 d q (d/2) f u large rfl hf hq count le_rfl placed ready
    have correct : IPTAssembly.earlyLoop q f (d/2) u = true ↔ Irreducible f :=
      IPTAssembly.earlyVerdict_eq_true_iff hf hd
    have charged : (run code input (t+fuel)).fieldOps ≤ (d/2)*IPTCost.testBudget d q := by
      have eq : (run code input t).fieldOps = 0 := free
      simpa only [eq, Nat.zero_add] using ops
    have fullSpace : (run code input (t+fuel)).fieldSpace ≤ 11*d+3 :=
      space.trans (max_le (cap.trans (show 3*d+2 ≤ 11*d+3 by omega)) le_rfl)
    exact physicalIpt_trace_book code f hd (t+fuel) _ correct done out charged fullSpace

end ANTLocal.Ch20
end


@[expose] public section
namespace ANTLocal.Ch20.FrobeniusTestMachine

open Polynomial ANTLocal.Computation.FieldRAM ANTLocal.Ch17.DenseBezout ANTLocal.Ch17.LongRemainder

set_option maxHeartbeats 1800000 in
-- Transport the actual coefficients together with the continuation frame.
/-- The embedded Euclidean comparator leaves the packed gcd and its active width
in the caller's first bank. Keeping the second result avoids rerunning Euclid
when the caller requires a factor after the coprimality test. -/
theorem linkedGcdUnit_packed_rectangular {F : Type*} [Field F] (code : Program) (input : Input F)
    (time entry n : ℕ) (a b : F[X]) (hb : b≠0) (ha : width a≤n) (hbn : width b≤n)
    (fetch : ∀ k < 48, code[entry+k]?=
      (denseGcdUnitProgram[k]?).map (comparisonRelocate entry (entry+48)))
    (startPC : (run code input time).pc=entry)
    (startStatus : (run code input time).status=.running)
    (r0 : (run code input time).naturals 0=n)
    (r1 : (run code input time).naturals 1=width b)
    (left : ∀ j < n, (run code input time).fields j=a.coeff j)
    (right : ∀ (j : ℕ), j < width b → (run code input time).fields (n+j)=b.coeff j) :
    ∃ fuel : ℕ, ∃ v : Bool,
      let s := run code input time
      let result := run code input (time+fuel)
      result.pc=entry+48 ∧ result.status=.running ∧ result.naturals 2=v.toNat ∧
      (v=true ↔ IsCoprime a b) ∧
      result.fieldOps≤s.fieldOps+((2*width b+4)*(width a+width b)+n+1) ∧
      result.fieldSpace≤max s.fieldSpace (2*n+2) ∧
      (∀ j, 14≤j → result.naturals j=s.naturals j) ∧
      (∀ j, 2*n+2≤j → result.fields j=s.fields j) ∧
      result.naturals 0=width (packedGcd a b) ∧
      (∀ j<n, result.fields j=(packedGcd a b).coeff j) ∧ width (packedGcd a b)≤n := by
  let s := run code input time
  let t : State F := {s with pc:=0,fieldOps:=0,fieldSpace:=2*n}
  obtain ⟨fuel,v,pc,rs,flag,correct,ops,mem,active,packed,fit⟩ :=
    denseGcdUnitProgram_packed_rectangular_from_state t n a b hb ha hbn rfl startStatus r0 r1
      (by change n+width b≤2*n; omega) (by change 2*n≤2*n+2;omega) left right
  let z := (step denseGcdUnitProgram)^[fuel] t
  let bigSpace := max s.fieldSpace (2*n+2)
  have source : comparisonLinkedState entry (entry+48) (comparisonBias s.fieldOps bigSpace t) =
      {s with fieldSpace:=bigSpace} := by
    change s.status=.running at startStatus
    change s.pc=entry at startPC
    simp [comparisonLinkedState,comparisonBias,t,startStatus,startPC,bigSpace,
      max_eq_right (show 2*n≤max s.fieldSpace (2*n+2) from (by omega : 2*n≤2*n+2) |>.trans (le_max_right _ _))]
  refine ⟨fuel,v,?_⟩
  have stepRun := gcdUnit_relocated code entry s.fieldOps bigSpace fuel t fetch rs pc.le
  rw [source] at stepRun
  have hBias : comparisonBias 0 bigSpace s = {s with fieldSpace:=bigSpace} := by
    simp [comparisonBias,bigSpace,max_eq_right (le_max_left _ _)]
  rw [← hBias] at stepRun
  have changeBias (k : ℕ) :
      (step code)^[k] (comparisonBias 0 bigSpace s) =
        comparisonBias 0 bigSpace ((step code)^[k] s) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
      exact biased_step code code _ _ _ rfl
  rw [changeBias] at stepRun
  change (comparisonBias 0 bigSpace ((step code)^[fuel] s)) =
      comparisonLinkedState entry (entry+48) (comparisonBias s.fieldOps bigSpace z) at stepRun
  change z.status=.running at rs
  change z.pc=48 at pc
  have cap : max z.fieldSpace bigSpace=bigSpace := by
    exact max_eq_right (mem.trans (le_max_right _ _))
  rw [run_state_add]
  have pcEq := congrArg State.pc stepRun
  have rsEq := congrArg State.status stepRun
  have nEq := congrArg State.naturals stepRun
  have fieldEq := congrArg State.fields stepRun
  have opEq := congrArg State.fieldOps stepRun
  have big := congrArg State.fieldSpace stepRun
  simp [comparisonBias,comparisonLinkedState,rs,pc,cap] at pcEq rsEq nEq fieldEq opEq big
  refine ⟨pcEq,rsEq,?_,correct,?_,big,?_,?_,?_,?_,fit⟩
  · exact (congrFun nEq 2).trans flag
  · rw [opEq]
    change z.fieldOps≤0+((2*width b+4)*(width a+width b)+n+1) at ops
    change z.fieldOps+s.fieldOps≤s.fieldOps+((2*width b+4)*(width a+width b)+n+1)
    rw [Nat.add_comm z.fieldOps]
    exact Nat.add_le_add_left (by simpa only [Nat.zero_add] using ops) _
  · intro j hj
    exact (congrFun nEq j).trans (gcdUnit_iterate_natural_frame t fuel j hj)
  · intro j hj
    exact (congrFun fieldEq j).trans (field_iterate_preserves_above _ t fuel j (mem.trans hj))
  · exact (congrFun nEq 0).trans active
  · intro j hj
    exact (congrFun fieldEq j).trans (packed j hj)

/-- The embedded Euclidean comparator leaves the packed gcd and its active width
in the caller's first bank. Keeping the second result avoids rerunning Euclid
when the caller requires a factor after the coprimality test. -/
theorem linkedGcdUnit_packed {F : Type*} [Field F] (code : Program) (input : Input F)
    (time entry n : ℕ) (a b : F[X]) (hb : b≠0) (ha : width a≤n) (hbn : width b≤n)
    (fetch : ∀ k < 48, code[entry+k]?=
      (denseGcdUnitProgram[k]?).map (comparisonRelocate entry (entry+48)))
    (startPC : (run code input time).pc=entry)
    (startStatus : (run code input time).status=.running)
    (r0 : (run code input time).naturals 0=n)
    (r1 : (run code input time).naturals 1=width b)
    (left : ∀ j < n, (run code input time).fields j=a.coeff j)
    (right : ∀ (j : ℕ), j < width b → (run code input time).fields (n+j)=b.coeff j) :
    ∃ fuel : ℕ, ∃ v : Bool,
      let s := run code input time
      let result := run code input (time+fuel)
      result.pc=entry+48 ∧ result.status=.running ∧ result.naturals 2=v.toNat ∧
      (v=true ↔ IsCoprime a b) ∧
      result.fieldOps≤s.fieldOps+((2*n+4)*(2*n)+n+1) ∧
      result.fieldSpace≤max s.fieldSpace (2*n+2) ∧
      (∀ j, 14≤j → result.naturals j=s.naturals j) ∧
      (∀ j, 2*n+2≤j → result.fields j=s.fields j) ∧
      result.naturals 0=width (packedGcd a b) ∧
      (∀ j<n, result.fields j=(packedGcd a b).coeff j) ∧ width (packedGcd a b)≤n := by
  obtain ⟨fuel,v,pc,live,flag,correct,cost,space,naturals,frame,active,coeffs,fit⟩ :=
    linkedGcdUnit_packed_rectangular code input time entry n a b hb ha hbn fetch
      startPC startStatus r0 r1 left right
  have bound : (2 * width b + 4) * (width a + width b) ≤ (2 * n + 4) * (2 * n) :=
    Nat.mul_le_mul (by omega) (by omega)
  refine ⟨fuel,v,pc,live,flag,correct,cost.trans ?_,space,naturals,frame,active,coeffs,fit⟩
  omega

end ANTLocal.Ch20.FrobeniusTestMachine
end

#print axioms ANTLocal.Ch20.FrobeniusTestMachine.linkedGcdUnit_packed_rectangular
#print axioms ANTLocal.Ch20.FrobeniusTestMachine.linkedGcdUnit_packed
