/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.TraceNormSegments
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.OddSplit
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.FactorFamily
import Mathlib.Tactic

/-! The fast relative trace and norm select the same two factors as the
book's original random split, for each individual sample. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial EDFMachine CantorZassenhaus
open scoped BigOperators

private theorem gcd_of_image {F : Type*} [Field F] [DecidableEq F] {f u v : F[X]}
    (hm : f.Monic) (same : AdjoinRoot.mk f u=AdjoinRoot.mk f v) : monicGCD u f=monicGCD v f := by
  obtain ⟨um,hu⟩ := EqualDegreeOutput.monicGCD_spec u f hm
  obtain ⟨vm,hv⟩ := EqualDegreeOutput.monicGCD_spec v f hm
  have iff' (d : F[X]) (hd : d ∣ f) : d ∣ u ↔ d ∣ v :=
    dvd_iff_dvd_of_dvd_sub (hd.trans (AdjoinRoot.mk_eq_mk.mp same))
  have a := (hu _).mp dvd_rfl
  have b := (hv _).mp dvd_rfl
  exact eq_of_monic_of_associated um vm (associated_of_dvd_dvd
    ((hv _).2 ⟨(iff' _ a.2).1 a.1,a.2⟩) ((hu _).2 ⟨(iff' _ b.2).2 b.1,b.2⟩))

private theorem trace_tower {R : Type*} [CommRing R] [CharP R 2] (x : R) (w k : ℕ) :
    traceAt 2 w (traceAt (2^w) k x)=traceAt 2 (w*k) x := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction k with
  | zero => simp [traceAt]
  | succ k ih =>
    have row : traceAt (2^w) (k+1) x = traceAt (2^w) k x+x^((2^w)^k) := by
      simp only [traceAt,Finset.sum_range_succ]
    rw [row,Nat.mul_succ]
    simp only [traceAt,add_pow_char_pow,Finset.sum_add_distrib,Finset.sum_range_add] at ih ⊢
    rw [ih]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [←pow_mul,←pow_mul,←pow_add]

private theorem half_geometric (q k : ℕ) (odd : Odd q) :
    (∑ i ∈ Finset.range k,q^i)*((q-1)/2)=oddExponent q k := by
  obtain ⟨b,even⟩ := odd
  have hq : q=2*b+1 := by omega
  have calcExp : ∀ n, 2*((∑ i ∈ Finset.range n,q^i)*b)+1=q^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,pow_succ]
      calc 2*(((∑ i ∈ Finset.range n,q^i)+q^n)*b)+1 =
          (2*((∑ i ∈ Finset.range n,q^i)*b)+1)+q^n*(2*b) := by ring
           _ = q^n*q := by rw [ih,hq]; ring
  have e := calcExp k
  rw [show (q-1)/2=b by omega,oddExponent]
  omega

theorem norm_split_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] {g : F[X]}
    (gm : g.Monic) (ch : 2<ringChar F) (k : ℕ) (a : Fin g.natDegree → F) (x r : F[X])
    (h : SegmentKind.norm.Represents g (AdjoinRoot.mk g (ANTLocal.Ch18.boundedPolynomial a)) k (x,r)) :
    monicGCD ((r^((Fintype.card F-1)/2))%ₘg-1) g=monicGCD (oddValue g k a) g := by
  let q := Fintype.card F
  let v := ANTLocal.Ch18.boundedPolynomial a
  have image : AdjoinRoot.mk g r=∏ i∈Finset.range k,(AdjoinRoot.mk g v)^(q^i) := h.2.2.2
  apply gcd_of_image gm
  change AdjoinRoot.mk g (_-1)=AdjoinRoot.mk g (v^oddExponent q k-1)
  rw [map_sub,map_sub,AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub _ g),map_pow,map_pow,image,
    Finset.prod_pow_eq_pow_sum,←pow_mul,half_geometric q k (by
      have ho : q%2=1 := FiniteField.odd_card_of_char_ne_two ch.ne'
      exact ⟨q/2,by omega⟩)]

theorem trace_split_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] {g : F[X]}
    (gm : g.Monic) (ch : ringChar F=2) (k : ℕ) (a : Fin g.natDegree → F) (x r : F[X])
    (h : SegmentKind.trace.Represents g (AdjoinRoot.mk g (ANTLocal.Ch18.boundedPolynomial a)) k (x,r)) :
    monicGCD (traceResidue g r (fieldWidth F)) g=monicGCD (splitValue g k a) g := by
  let w := fieldWidth F
  let v := ANTLocal.Ch18.boundedPolynomial a
  have qeq : Fintype.card F=2^w := (EqualDegreeOutput.characteristicTwo_width (F:=F) ch).2
  letI : CharP F 2 := ch ▸ ringChar.charP F
  have image : AdjoinRoot.mk g r=AdjoinRoot.mk g (traceAt (2^w) k v) := by
    have H := h.2.2.2
    change AdjoinRoot.mk g r = traceAt (Fintype.card F) k (AdjoinRoot.mk g v) at H
    simpa only [qeq,traceAt,map_sum,map_pow] using H
  apply gcd_of_image gm
  change AdjoinRoot.mk g (traceResidue g r w) = AdjoinRoot.mk g ((binaryTracePolynomial w k).comp v)
  rw [← Nat.mul_one w,traceResidue_congr ch g r w 1,Nat.mul_one,binaryTrace_comp_mul,binaryTrace_comp_mul]
  simp only [Nat.mul_one,map_sum,map_pow,image]
  have eq := congrArg (AdjoinRoot.mk g) (trace_tower v w k)
  simpa only [traceAt,map_sum,map_pow] using eq

/-- The existing odd classifier with relative extension degree one yields
the original split without materializing the full extension exponent. -/
theorem norm_one_split {F : Type*} [Field F] [Fintype F] [DecidableEq F] {g : F[X]}
    (gm : g.Monic) (ch : 2<ringChar F) (k : ℕ) (a : Fin g.natDegree → F) (x r : F[X])
    (h : SegmentKind.norm.Represents g (AdjoinRoot.mk g (ANTLocal.Ch18.boundedPolynomial a)) k (x,r)) :
    monicGCD (r^oddExponent (Fintype.card F) 1-1) g=monicGCD (oddValue g k a) g := by
  rw [oddExponent,pow_one,←norm_split_eq gm ch k a x r h]
  apply gcd_of_image gm
  rw [map_sub,map_sub,AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub _ g)]

theorem trace_one_split {F : Type*} [Field F] [Fintype F] [DecidableEq F] {g : F[X]}
    (gm : g.Monic) (ch : ringChar F=2) (k : ℕ) (a : Fin g.natDegree → F) (x r : F[X])
    (h : SegmentKind.trace.Represents g (AdjoinRoot.mk g (ANTLocal.Ch18.boundedPolynomial a)) k (x,r)) :
    monicGCD ((binaryTracePolynomial (fieldWidth F) 1).comp r) g=monicGCD (splitValue g k a) g := by
  rw [←traceResidue_monicGCD ch g r (fieldWidth F) 1,Nat.mul_one,trace_split_eq gm ch k a x r h]

end ANTLocal.Ch20.FastFactor
end
