/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_1_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_1_2
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Finite.Extension
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_5_4_Ddf
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_1_DdfLoop
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_1_DdfLoop
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Finset.Sort
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Algorithm_20_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.FieldRAMMonicDivision
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomFieldRAM
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.FieldTheory.Finite.Basic
@[expose] public section
open Polynomial ANTLocal.Computation
open scoped ENNReal

namespace ANTLocal.Ch20
def distinctDegreeDecomposition {F : Type*} [Field F]
    (f : F[X]) (factors : List (F[X] × ℕ)) : Prop :=
  (∀ z ∈ factors, z.1.Monic ∧ z.1 ≠ 1 ∧ 0 < z.2 ∧
    ∀ r : F[X], Irreducible r → (r ∣ z.1 ↔ r ∣ f ∧ r.natDegree=z.2)) ∧
    factors.Pairwise (fun a b ↦ a.2 ≠ b.2) ∧ (factors.map Prod.fst).prod=f
end ANTLocal.Ch20

@[expose] public section

namespace ANTLocal.Ch20
open Polynomial UniqueFactorizationMonoid ANTLocal.Computation

/-- For a monic squarefree input the normalized irreducible factors can be
grouped in increasing degree. Each nonempty group gives exactly the book's
distinct-degree component, and both serialized output streams encode the
resulting list in that order. -/
theorem exists_encoded_distinct_degree_decomposition {F : Type*} [Field F]
    (f : F[X]) (monic : f.Monic) (sf : Squarefree f) :
    ∃ (out : FieldRAM.Output F) (factors : List (F[X] × ℕ)),
      factorizationOutput out factors ∧ distinctDegreeDecomposition f factors ∧
      factors.Pairwise (fun u v => u.2 < v.2) := by
  classical
  let S := (normalizedFactors f).toFinset
  let D := S.image Polynomial.natDegree
  let fiber := fun d : ℕ => S.filter (fun r => r.natDegree=d)
  let block := fun d : ℕ => (fiber d).prod id
  let ordered := D.sort (· ≤ ·)
  let factors := ordered.map fun d => (block d,d)
  let out : FieldRAM.Output F :=
    ⟨(factors.map (fun z => [z.1.natDegree+1,z.2])).flatten,
     (factors.map (fun z => polynomialCoefficients z.1)).flatten⟩
  have member {z : F[X]} (hz : z∈S) : Irreducible z ∧ z.Monic ∧ z∣f :=
    (Polynomial.mem_normalizedFactors_iff monic.ne_zero).mp (Multiset.mem_toFinset.mp hz)
  have prod_S : S.prod id=f := by
    rw [←Finset.prod_val]
    change (normalizedFactors f).toFinset.val.prod = f
    rw [Multiset.toFinset_val,((squarefree_iff_nodup_normalizedFactors monic.ne_zero).mp sf).dedup,
      prod_normalizedFactors_eq monic.ne_zero,(normalize_eq_self_iff_monic monic.ne_zero).mpr monic]
  have sameDegree {r z : F[X]} (hr : Irreducible r) (hz : z∈S) (dv : r∣z) : r.natDegree=z.natDegree := by
    have irr := (member hz).1
    exact le_antisymm (natDegree_le_of_dvd dv irr.ne_zero)
      (natDegree_le_of_dvd (hr.associated_of_dvd irr dv).dvd' hr.ne_zero)
  have goods (d : ℕ) (dmem : d∈D) : (block d).Monic ∧ block d ≠ 1 ∧ 0<d ∧
      ∀ r : F[X], Irreducible r → (r∣block d ↔ r∣f ∧ r.natDegree=d) := by
    obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp dmem
    have inF : q∈fiber d := Finset.mem_filter.mpr ⟨hq,eq⟩
    refine ⟨monic_prod_of_monic _ _ (fun a ha => (member (Finset.mem_filter.mp ha).1).2.1),?_,
      eq ▸ (member hq).1.natDegree_pos,?_⟩
    · intro one
      have dvd : q ∣ block d := Finset.dvd_prod_of_mem id inF
      rw [one] at dvd
      exact (member hq).1.not_isUnit (isUnit_of_dvd_one dvd)
    · intro r irr
      change r∣(fiber d).prod id ↔ _
      rw [irr.prime.dvd_finsetProd_iff]
      constructor
      · rintro ⟨z,hz,dv⟩
        obtain ⟨hs,deg⟩ := Finset.mem_filter.mp hz
        exact ⟨dv.trans (member hs).2.2,(sameDegree irr hs dv).trans deg⟩
      · rintro ⟨div,deg⟩
        rw [←prod_S,irr.prime.dvd_finsetProd_iff] at div
        obtain ⟨z,hs,dv⟩ := div
        exact ⟨z,Finset.mem_filter.mpr ⟨hs,(sameDegree irr hs dv).symm.trans deg⟩,dv⟩
  have inc : factors.Pairwise (fun u v => u.2 < v.2) := by
    rw [List.pairwise_map]
    exact D.sortedLT_sort.pairwise
  refine ⟨out,factors,⟨rfl,rfl⟩,⟨?_,inc.imp (fun h => ne_of_lt h),?_⟩,inc⟩
  · intro z hz
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hz
    exact goods d ((D.mem_sort _).mp hd)
  · change ((ordered.map (fun d => (block d,d))).map Prod.fst).prod=f
    rw [List.map_map]
    change (ordered.map block).prod=f
    calc (ordered.map block).prod = (D.toList.map block).prod := ((D.sort_perm_toList _).map block).prod_eq
         _ = D.prod block := D.prod_map_toList block
         _ = S.prod id := Finset.prod_image' id (fun _ _ => rfl)
         _ = f := prod_S

end ANTLocal.Ch20

end

@[expose] public section
namespace ANTLocal.Ch20.DistinctDegree
open Polynomial ANTLocal.Computation

variable {F : Type*} [Field F] [DecidableEq F]

/-- One iteration updates the reduced Frobenius power and removes its gcd
with the residual polynomial after subtracting X. -/
noncomputable def advancePower (q : ℕ) (g u : F[X]) : F[X] := u ^ q %ₘ g

private theorem power_step_mk (q k : ℕ) (g u : F[X])
    (hu : AdjoinRoot.mk g u = AdjoinRoot.mk g (X ^ (q ^ k))) :
    AdjoinRoot.mk g (advancePower q g u) =
      AdjoinRoot.mk g (X ^ (q ^ (k+1))) := by
  have red : AdjoinRoot.mk g (advancePower q g u) = AdjoinRoot.mk g (u ^ q) :=
    AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub _ _)
  rw [red,map_pow,hu,← map_pow,← pow_mul,pow_succ]

/-- An arbitrary irreducible polynomial, not necessarily monic, divides the
`k`th finite-field Frobenius polynomial exactly when its degree divides `k`. -/
theorem irreducible_dvd_frobenius_iff [Fintype F] {r : F[X]} (hr : Irreducible r) (k : ℕ) :
    r ∣ (X ^ (Fintype.card F ^ k) - X : F[X]) ↔ r.natDegree ∣ k := by
  classical
  constructor
  · intro h
    exact hr.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X
      (by simpa only [Nat.card_eq_fintype_card] using h)
  · rintro ⟨m, hm⟩
    letI : Fact (Irreducible r) := ⟨hr⟩
    haveI : FiniteDimensional F (AdjoinRoot r) :=
      (AdjoinRoot.powerBasis hr.ne_zero).finite
    haveI : Finite (AdjoinRoot r) := Module.finite_of_finite F
    letI := Fintype.ofFinite (AdjoinRoot r)
    have hcard :
        Fintype.card (AdjoinRoot r) = Fintype.card F ^ r.natDegree := by
      rw [Module.card_eq_pow_finrank (K := F),
        (AdjoinRoot.powerBasis hr.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
    apply AdjoinRoot.mk_eq_zero.mp
    rw [← AdjoinRoot.aeval_eq]
    simp only [map_sub, map_pow, aeval_X, sub_eq_zero]
    rw [hm, pow_mul, ← hcard]
    exact FiniteField.pow_card_pow m _


/-- Suppose all degrees at most k have been removed from g. The next
Frobenius update selects precisely degree k+1, and the quotient retains
exactly the original factors above degree k+1. -/
theorem advance_gcd_spec [Fintype F] (g u : F[X]) (k : ℕ) (hg : g.Monic)
    (hs : Squarefree g)
    (past : ∀ a : F[X], Irreducible a → a ∣ g → k < a.natDegree)
    (hu : AdjoinRoot.mk g u = AdjoinRoot.mk g (X ^ (Fintype.card F ^ k))) :
    let v := advancePower (Fintype.card F) g u
    let h := gcd g (v-X)
    let r := g /ₘ h
    h.Monic ∧ r.Monic ∧ Squarefree h ∧ Squarefree r ∧ h*r=g ∧
      (∀ a : F[X], Irreducible a → (a∣h ↔ a∣g ∧ a.natDegree=k+1)) ∧
      (∀ a : F[X], Irreducible a → (a∣r ↔ a∣g ∧ k+1<a.natDegree)) ∧
      AdjoinRoot.mk r v = AdjoinRoot.mk r (X ^ (Fintype.card F ^ (k+1))) := by
  let v := advancePower (Fintype.card F) g u
  let h := gcd g (v-X)
  let r := g /ₘ h
  have vd : g ∣ v-X ^ (Fintype.card F ^ (k+1)) :=
    AdjoinRoot.mk_eq_mk.mp (power_step_mk _ _ _ _ hu)
  have hd : h ∣ g := gcd_dvd_left _ _
  have hne : h ≠ 0 := fun z => hg.ne_zero (zero_dvd_iff.mp (z ▸ hd))
  have hm : h.Monic := (normalize_eq_self_iff_monic hne).mp (normalize_gcd _ _)
  have mul : h*r=g := by
    simpa only [modByMonic_eq_zero_iff_dvd hm |>.mpr hd,zero_add] using modByMonic_add_div g h
  have rm : r.Monic := by
    unfold Monic
    rw [leadingCoeff_divByMonic_of_monic hm (degree_le_of_dvd hd hg.ne_zero)]
    exact hg
  have hf : Squarefree (h*r) := mul.symm ▸ hs
  have specH (a : F[X]) (ha : Irreducible a) : a∣h ↔ a∣g ∧ a.natDegree=k+1 := by
    have equiv (dg : a∣g) :
        a∣v-X ↔ a∣X ^ (Fintype.card F ^ (k+1)) - X := by
      have ev : AdjoinRoot.mk a v = AdjoinRoot.mk a (X ^ (Fintype.card F ^ (k+1))) :=
        AdjoinRoot.mk_eq_mk.mpr (dg.trans vd)
      rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.mk_eq_zero,map_sub,map_sub,ev]
    constructor
    · intro ah
      have dg := ah.trans hd
      have power := (equiv dg).mp (ah.trans (gcd_dvd_right _ _))
      have ld := (irreducible_dvd_frobenius_iff ha (k+1)).mp power
      have le := Nat.le_of_dvd (Nat.succ_pos k) ld
      exact ⟨dg,by have := past a ha dg; omega⟩
    · rintro ⟨dg,dk⟩
      apply dvd_gcd dg
      apply (equiv dg).mpr
      rw [← dk]
      exact (irreducible_dvd_frobenius_iff ha a.natDegree).mpr dvd_rfl
  have rd : r∣g := mul ▸ dvd_mul_left r h
  have cop := IsRelPrime.of_squarefree_mul hf
  refine ⟨hm,rm,hf.of_mul_left,hf.of_mul_right,mul,specH,?_,AdjoinRoot.mk_eq_mk.mpr (rd.trans vd)⟩
  intro a ha
  constructor
  · intro ar
    have ag := ar.trans rd
    refine ⟨ag,?_⟩
    by_contra hn
    have deg : a.natDegree=k+1 := by have := past a ha ag; omega
    exact ha.not_isUnit (cop ((specH a ha).mpr ⟨ag,deg⟩) ar)
  · rintro ⟨ag,hk⟩
    rw [← mul] at ag
    rcases ha.prime.dvd_mul.mp ag with ah | ar
    · have := ((specH a ha).mp ah).2
      omega
    · exact ar

end ANTLocal.Ch20.DistinctDegree
namespace ANTLocal.Ch20.DistinctDegree
open Polynomial ANTLocal.Computation EdFComplexity

variable {F : Type*} [Field F] [DecidableEq F] [Fintype F]

/-- The normalized gcd in the existing source loop and the gcd used in
the degree classification are the same monic polynomial. -/
private theorem source_gcd (q : ℕ) (s : DdfState F) (ne : s.f ≠ 0) :
    ddfGcd q s = gcd s.f (advancePower q s.f s.h-X) := by
  let u := advancePower q s.f s.h-X
  let g := EuclideanDomain.gcd u s.f
  have gne : g ≠ 0 := fun h =>
    ne (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_right u s.f))
  change g * C g.leadingCoeff⁻¹ = gcd s.f u
  rw [← show normalize g = g * C g.leadingCoeff⁻¹ by
    rw [normalize_apply,Polynomial.coe_normUnit_of_ne_zero gne]]
  apply dvd_antisymm_of_normalize_eq (normalize_idem _) (normalize_gcd _ _)
  · exact normalize_dvd_iff.mpr (dvd_gcd (EuclideanDomain.gcd_dvd_right _ _) (EuclideanDomain.gcd_dvd_left _ _))
  · exact dvd_normalize_iff.mpr
      (EuclideanDomain.dvd_gcd (gcd_dvd_right _ _) (gcd_dvd_left _ _))

structure SweepLaw (f : F[X]) (s : DdfState F) : Prop where
  monic : s.f.Monic
  squarefree : Squarefree s.f
  reconstruct : (s.L.map Prod.fst).prod * s.f = f
  residual_factors : ∀ a : F[X], Irreducible a →
    (a ∣ s.f ↔ a ∣ f ∧ s.k < a.natDegree)
  power_law : AdjoinRoot.mk s.f s.h =
    AdjoinRoot.mk s.f (X ^ (Fintype.card F ^ s.k))
  blocks_spec : ∀ z ∈ s.L, z.1.Monic ∧ z.1 ≠ 1 ∧ 0 < z.2 ∧ z.2 ≤ s.k ∧
    ∀ a : F[X], Irreducible a → (a∣z.1 ↔ a∣f ∧ a.natDegree=z.2)
  increasing : s.L.Pairwise (fun a b => a.2 < b.2)

private theorem source_step_law {f : F[X]} {s : DdfState F} (ih : SweepLaw f s) :
    SweepLaw f (ddfStep (Fintype.card F) s) := by
  let k := s.k
  let u := advancePower (Fintype.card F) s.f s.h
  let h := gcd s.f (u-X)
  let r := s.f /ₘ h
  let b : List (F[X] × ℕ) := if h=1 then [] else [(h,k+1)]
  have pick := advance_gcd_spec s.f s.h s.k ih.monic ih.squarefree
    (fun a ha div => ((ih.residual_factors a ha).mp div).2) ih.power_law
  change h.Monic ∧ r.Monic ∧ Squarefree h ∧ Squarefree r ∧ h*r=s.f ∧
    (∀ a : F[X], Irreducible a → (a∣h ↔ a∣s.f ∧ a.natDegree=k+1)) ∧
    (∀ a : F[X], Irreducible a → (a∣r ↔ a∣s.f ∧ k+1<a.natDegree)) ∧
    AdjoinRoot.mk r u = AdjoinRoot.mk r (X ^ (Fintype.card F ^ (k+1))) at pick
  obtain ⟨hm,rm,_,rs,fac,pickH,pickR,pow⟩ := pick
  let nextPower := if h=1 then u else u %ₘ r
  have rep : ddfStep (Fintype.card F) s = ⟨r,s.L++b,nextPower,k+1⟩ := by
    unfold ddfStep
    rw [source_gcd _ _ ih.monic.ne_zero]
    change (if h=1 then DdfState.mk s.f s.L u (s.k+1) else
      DdfState.mk (s.f / h) (s.L++[(h,s.k+1)]) (u %ₘ (s.f/h)) (s.k+1)) =
      DdfState.mk r (s.L++b) nextPower (k+1)
    have div := divByMonic_eq_div s.f hm
    by_cases e : h=1
    · have rEq : r=s.f := by simpa [r,e,mul_one] using fac
      simp [e,b,nextPower,rEq,k]
    · simp [e,b,nextPower,r,div,k]
  have nextPow : AdjoinRoot.mk r nextPower = AdjoinRoot.mk r (X ^ (Fintype.card F ^ (k+1))) := by
    by_cases e : h=1
    · simpa [nextPower,e] using pow
    · simpa [nextPower,e] using
        (AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub u r)).trans pow
  have blockProduct : (b.map Prod.fst).prod = h := by
    by_cases e : h=1 <;> simp [b,e]
  have blockMember {z : F[X] × ℕ} (hz : z∈b) : z=(h,k+1) ∧ h≠1 := by
    by_cases e : h=1 <;> simp_all [b]
  rw [rep]
  refine ⟨rm,rs,?_,?_,nextPow,?_,?_⟩
  · change ((s.L++b).map Prod.fst).prod*r=f
    rw [List.map_append,List.prod_append,blockProduct,mul_assoc,fac]
    exact ih.reconstruct
  · intro a ha
    change a∣r ↔ a∣f ∧ k+1<a.natDegree
    rw [pickR a ha,ih.residual_factors a ha]
    constructor
    · rintro ⟨⟨d,_⟩,lt⟩
      exact ⟨d,lt⟩
    · rintro ⟨d,lt⟩
      exact ⟨⟨d,by dsimp [k] at lt; omega⟩,lt⟩
  · intro z hz
    rcases List.mem_append.mp hz with old | fresh
    · obtain ⟨a,b,c,d,e⟩ := ih.blocks_spec z old
      exact ⟨a,b,c,Nat.le_succ_of_le d,e⟩
    · obtain ⟨rfl,ne⟩ := blockMember fresh
      refine ⟨hm,ne,Nat.succ_pos _,le_rfl,?_⟩
      intro a ha
      rw [pickH a ha,ih.residual_factors a ha]
      constructor
      · rintro ⟨⟨d,_⟩,e⟩
        exact ⟨d,e⟩
      · rintro ⟨d,e⟩
        exact ⟨⟨d,by dsimp [k] at e; omega⟩,e⟩
  · change List.Pairwise _ (s.L++b)
    rw [List.pairwise_append]
    refine ⟨ih.increasing,?_,?_⟩
    · by_cases he : h=1 <;> simp [b,he]
    · intro a ha z hz
      obtain ⟨rfl,_⟩ := blockMember hz
      exact Nat.lt_succ_of_le (ih.blocks_spec a ha).2.2.2.1

private theorem source_run_law (D : DdfLoop F) (n : ℕ) :
    let s := ddfRun (Fintype.card F) D n
    SweepLaw D.f s ∧ (s.f = 1 ∨ s.k = n) := by
  let q := Fintype.card F
  change SweepLaw D.f (ddfRun q D n) ∧ _
  induction n with
  | zero =>
    change SweepLaw D.f ⟨D.f,[],X %ₘ D.f,0⟩ ∧ _
    refine ⟨⟨D.monic,D.squarefree,by simp,?_,?_,by simp,by simp⟩,Or.inr rfl⟩
    · intro a ha
      simpa [ha.natDegree_pos]
    · simpa using AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub (X : F[X]) D.f)
  | succ n ih =>
    let s := ddfRun q D n
    change SweepLaw D.f (ddfRun q D (n+1)) ∧
      ((ddfRun q D (n+1)).f=1 ∨ (ddfRun q D (n+1)).k=n+1)
    have step : ddfRun q D (n+1) = if s.f=1 then s else ddfStepMod q s := by
      unfold ddfRun s
      rw [Function.iterate_succ_apply']
      rfl
    rw [step]
    by_cases e : s.f=1
    · simpa [e] using And.intro ih.1 (Or.inl e : s.f=1 ∨ s.k=n+1)
    · rw [if_neg e]
      refine ⟨source_step_law ih.1,Or.inr ?_⟩
      have eq := ih.2.resolve_left e
      unfold ddfStepMod ddfStep
      dsimp only
      split <;> change s.k+1=n+1 <;> exact congrArg (fun j : ℕ => j+1) (show s.k=n from eq)

/-- The existing guarded DDF loop exhausts the input within its degree.
The accumulated groups are exactly the distinct-degree decomposition. -/
theorem source_run_correct (D : DdfLoop F) :
    let s := ddfRun (Fintype.card F) D D.f.natDegree
    s.f = 1 ∧ distinctDegreeDecomposition D.f s.L ∧
      s.L.Pairwise (fun a b => a.2 < b.2) := by
  let s := ddfRun (Fintype.card F) D D.f.natDegree
  have ⟨law,halt⟩ := source_run_law D D.f.natDegree
  change SweepLaw D.f s at law
  have rem : s.f=1 := by
    rcases halt with one | exactCount
    · exact one
    · apply law.monic.eq_one_of_isUnit
      by_contra hn
      obtain ⟨a,ha,div⟩ := WfDvdMonoid.exists_irreducible_factor hn law.monic.ne_zero
      have ⟨df,gt⟩ := (law.residual_factors a ha).mp div
      change s.k=D.f.natDegree at exactCount
      rw [exactCount] at gt
      exact (not_lt_of_ge (natDegree_le_of_dvd df D.monic.ne_zero)) gt
  refine ⟨rem,⟨?_,law.increasing.imp (fun lt => ne_of_lt lt),?_⟩,law.increasing⟩
  · intro z hz
    have ⟨a,b,c,_,d⟩ := law.blocks_spec z hz
    exact ⟨a,b,c,d⟩
  · have prod : (s.L.map Prod.fst).prod * s.f = D.f := law.reconstruct
    simpa only [rem,mul_one] using prod

/-- The actual output of the guarded loop admits the project's two dense
output streams with the factors in their source order. -/
theorem source_run_encoded (D : DdfLoop F) :
    let l := (ddfRun (Fintype.card F) D D.f.natDegree).L
    ∃ out : FieldRAM.Output F,
      factorizationOutput out l ∧ distinctDegreeDecomposition D.f l := by
  let l := (ddfRun (Fintype.card F) D D.f.natDegree).L
  exact ⟨⟨(l.map fun z => [z.1.natDegree+1,z.2]).flatten,
    (l.map fun z => polynomialCoefficients z.1).flatten⟩,
    ⟨rfl,rfl⟩,(source_run_correct D).2.1⟩

end ANTLocal.Ch20.DistinctDegree

namespace ANTLocal.Ch20.DistinctDegree
open Polynomial ANTLocal.Computation EdFComplexity

variable {F : Type*} [Field F] [DecidableEq F] [Fintype F]

/-- The bounded search in the existing DDF loop finds a terminal state
within the input degree. The encoded factors are those at that state. -/
theorem source_factor_list_correct (D : DdfLoop F) :
    let q := Fintype.card F
    ddfLoopLength q D ≤ D.f.natDegree ∧
      (ddfRun q D (ddfLoopLength q D)).f = 1 ∧
      distinctDegreeDecomposition D.f (ddfFactorList q D) ∧
      (ddfFactorList q D).Pairwise (fun a b => a.2 < b.2) := by
  classical
  let q := Fintype.card F
  let n := D.f.natDegree
  let test := fun i : ℕ => decide ((ddfRun q D i).f = 1)
  have yes : test n = true := decide_eq_true (source_run_correct D).1
  cases found : (List.range (n+1)).find? test with
  | none =>
    have impossible := List.find?_eq_none.mp found n (List.mem_range.mpr (by omega))
    exact False.elim (impossible yes)
  | some k =>
    have all : (List.range (n+2)).find? test = some k := by
      rw [List.range_succ,List.find?_append,found]
      rfl
    have stop : ddfLoopLength q D = k := by
      unfold ddfLoopLength ddfStepsFrom
      change ((List.range (n+2)).find? test).getD (n+1) = k
      rw [all]
      rfl
    have le : k ≤ n := by
      have := List.mem_range.mp (List.mem_of_find?_eq_some found)
      omega
    have foundK : test k = true := List.find?_some found
    have one : (ddfRun q D k).f=1 := of_decide_eq_true foundK
    have law := (source_run_law D k).1
    change ddfLoopLength q D ≤ n ∧ (ddfRun q D _).f = 1 ∧
      distinctDegreeDecomposition D.f (ddfRun q D _).L ∧
      (ddfRun q D _).L.Pairwise (fun a b => a.2 < b.2)
    rw [stop]
    refine ⟨le,one,⟨?_,law.increasing.imp (fun lt => ne_of_lt lt),?_⟩,law.increasing⟩
    · intro z hz
      have ⟨a,b,c,_,d⟩ := law.blocks_spec z hz
      exact ⟨a,b,c,d⟩
    · have prod : ((ddfRun q D k).L.map Prod.fst).prod * (ddfRun q D k).f = D.f :=
        law.reconstruct
      simpa only [one,mul_one] using prod

end ANTLocal.Ch20.DistinctDegree
end

@[expose] public section
namespace ANTLocal.Ch20.DdfMachine

open Polynomial ANTLocal.Computation.FieldRAM

/-- When DDF replaces its modulus by a monic factor of smaller degree, the
existing Frobenius residue can be reduced in its original coefficient block.
This execution preserves the source invariant in the new quotient. -/
theorem reduceFrobenius_after_factor_removal
    {F : Type*} [Field F] [Fintype F]
    (code : Program) (input : Input F) (time entry k d B U w T S : ℕ)
    (a oldModulus newModulus : F[X])
    (newDividesOld : newModulus ∣ oldModulus)
    (current : AdjoinRoot.mk oldModulus a =
      AdjoinRoot.mk oldModulus (X ^ (Fintype.card F ^ k)))
    (fetch : ∀ j < 20, code[entry+j]? = (FrobeniusMachine.monicReductionCode entry)[j]?)
    (pc : (run code input time).pc = entry) (running : (run code input time).status = .running)
    (regs : let s := run code input time
      s.naturals 8 = d ∧ s.naturals 9 = B ∧ s.naturals 10 = U ∧ s.naturals 11 = w ∧
        s.naturals 5 = T ∧ s.naturals 12 = S)
    (monic : newModulus.Monic) (degree : newModulus.natDegree = d)
    (width : a.degree < (w : ℕ)) (dw : d ≤ w)
    (disjoint : B+d+1 ≤ U) (hT : U+w ≤ T) (hS : U+w ≤ S) (sep : T ≠ S)
    (storedResidue : ∀ i < w, (run code input time).fields (U+i) = a.coeff i)
    (storedModulus : ∀ i < d, (run code input time).fields (B+i) = newModulus.coeff i) :
    let s := run code input time
    let z := run code input (time+3+(w-d)*(11+7*d)+1)
    let r := a %ₘ newModulus
    z.pc = entry+20 ∧ z.status = .running ∧
      z.fieldOps = s.fieldOps+2*d*(w-d) ∧
      z.fieldSpace ≤ max s.fieldSpace (max (T+1) (S+1)) ∧
      (∀ i < w, z.fields (U+i) = r.coeff i) ∧
      AdjoinRoot.mk newModulus r = AdjoinRoot.mk newModulus (X ^ (Fintype.card F ^ k)) := by
  obtain ⟨h8,h9,h10,h11,h5,h12⟩ := regs
  obtain ⟨p,r,ops,space,output,_,_⟩ := FrobeniusMachine.monicReduction_correct
    code input time entry d B U w T S a newModulus fetch pc running
    h8 h9 h10 h11 h5 h12 monic degree width dw disjoint hT hS sep storedResidue storedModulus
  refine ⟨p,r,ops,space,output,?_⟩
  exact (AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub a newModulus)).trans
    (AdjoinRoot.mk_eq_mk.mpr (newDividesOld.trans (AdjoinRoot.mk_eq_mk.mp current)))

end ANTLocal.Ch20.DdfMachine
end

@[expose] public section
namespace ANTLocal.Ch20.DistinctDegree

open Polynomial ANTLocal.Computation.FieldRAM ANTLocal.Ch20.FrobeniusMachine

/-- Compute the next DDF Frobenius residue on the actual machine. Applying
the existing gcd specification to this residue picks out precisely the next
factor degree and transports the residue to the residual quotient. -/
theorem advanceFrobenius_correct {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (code : Program) (input : Input F) (time entry d k : ℕ) (g u : F[X])
    (fetch : ∀ j < 147, code[entry+j]?=(modularPowerCode entry)[j]?)
    (hd : 0<d) (hg : g.Monic) (dg : g.natDegree=d) (du : u.natDegree<d)
    (hs : Squarefree g)
    (past : ∀ a : F[X], Irreducible a → a ∣ g → k < a.natDegree)
    (hu : AdjoinRoot.mk g u = AdjoinRoot.mk g (X ^ (Fintype.card F ^ k)))
    (pc : (run code input time).pc=entry) (running : (run code input time).status=.running)
    (regs : PowerRegs (run code input time) d (Fintype.card F) (powerMask (Nat.size (Fintype.card F))))
    (banks : PowerBanks (run code input time) d g u 1) :
    let q := Fintype.card F
    let z := run code input (time+Nat.size q*powerRoundFuel d+2)
    let v := advancePower q g u
    let h := gcd g (v-X)
    let r := g /ₘ h
    (z.pc=entry+147 ∧ z.status=.running ∧ PowerRegs z d q 0 ∧ PowerBanks z d g u v ∧
      z.fieldOps=(run code input time).fieldOps+Nat.size q*(8*d*d) ∧
      z.fieldSpace≤max (run code input time).fieldSpace (9*d+3) ∧
      (∀ j, 25≤j → z.naturals j=(run code input time).naturals j)) ∧
    h.Monic ∧ r.Monic ∧ Squarefree h ∧ Squarefree r ∧ h*r=g ∧
      (∀ a : F[X], Irreducible a → (a∣h ↔ a∣g ∧ a.natDegree=k+1)) ∧
      (∀ a : F[X], Irreducible a → (a∣r ↔ a∣g ∧ k+1<a.natDegree)) ∧
      AdjoinRoot.mk r v = AdjoinRoot.mk r (X ^ (q ^ (k+1))) := by
  constructor
  · simpa only [advancePower] using
      modularPower_correct code input time entry d (Fintype.card F) g u fetch hd hg dg du
        pc running regs banks
  · exact advance_gcd_spec g u k hg hs past hu

end ANTLocal.Ch20.DistinctDegree
end


@[expose] public section
namespace ANTLocal.Ch20.DistinctDegree

open Polynomial ANTLocal.Computation.FieldRAM ANTLocal.Ch17.DenseBezout ANTLocal.Ch17.LongRemainder
open ANTLocal.Ch20.FrobeniusMachine ANTLocal.Ch20.FrobeniusMachine.IPTInput
open ANTLocal.Ch20.FrobeniusTestMachine

set_option maxHeartbeats 3500000 in
-- Compose the packed comparison without forcing concrete execution times.
/-- Run the physical comparison and recover the gcd coefficients, keeping
the original modulus in the saved bank for the following quotient. -/
theorem packedComparison_correct {F : Type*} [Field F] (code : Program) (input : Input F)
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
      let z := run code input (time+fuel)
      let p := packedGcd (a-X) f
      z.pc=(entry+44)+48 ∧ z.status=.running ∧ z.naturals 2=verdict.toNat ∧
      (verdict=true ↔ IsCoprime (a-X) f) ∧
      z.fieldOps≤s.fieldOps+1+IPTCost.denseGcdCount (d+1) ∧
      z.fieldSpace≤max s.fieldSpace (11*d+3) ∧
      z.naturals 0=width p ∧ (∀ i<d+1, z.fields i=p.coeff i) ∧ width p≤d+1 ∧
      (∀ i<d+1, z.fields (10*d+2+i)=f.coeff i) ∧
      (3 ≤ d → ∀ i<d, z.fields (3*d+1+i)=a.coeff i) ∧
      (∀ i, 11*d+3 ≤ i → z.fields i=s.fields i) ∧
      (∀ j, 60 ≤ j → z.naturals j=s.naturals j) := by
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
  obtain ⟨fuel,b,p3,r3,b3,pass,cost,space,gcdNats,gcdFields,active,packed,fit⟩ :=
    linkedGcdUnit_packed code input t2 (entry+44) (d+1) (a-X) f hf.ne_zero wa
      wn.le gcdGet p2 r2 w0 w1 left right
  refine ⟨comparePackingFuel d+4+fuel,b,?_⟩
  have clock : time+(comparePackingFuel d+4+fuel) = t2+fuel := by
    rw [← eq2,← eq1]
    simp only [Nat.add_assoc]
  dsimp only
  rw [clock]
  refine ⟨p3,r3,b3,pass,?_,?_,active,packed,fit,?_,?_,?_,?_⟩
  · simpa only [o2,o1,IPTCost.denseGcdCount] using cost
  · rw [s2] at space
    apply space.trans
    refine max_le (max_le s1 ?_) ?_ <;>
      exact (show _≤11*d+3 by omega).trans (le_max_right _ _)
  · intro i hi
    rw [gcdFields (10*d+2+i) (by omega),kept _ (by omega) (by omega),saved i hi]
    exact banks.modulus _ hi
  · intro wide i hi
    rw [gcdFields _ (by omega),kept _ (by omega) (by omega),
      packFields _ (by omega) (Or.inl (by omega))]
    exact banks.acc _ hi
  · intro i lo
    rw [gcdFields i (by omega),kept i (by omega) (by omega),
      packFields i (by omega) (Or.inr lo)]
  · intro j low
    exact (gcdNats j (by omega)).trans ((nats j (by omega) (by omega)).trans
      (packNats j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)))

set_option maxHeartbeats 800000 in
-- Keep packedGcd opaque while applying the gcd divisibility axioms.
/-- The nonzero polynomial in the packed GCD bank gives the source factor
after multiplication by the inverse of its leading coefficient. -/
theorem packedFactor_normalizes {F : Type*} [Field F] [DecidableEq F] (a f : F[X]) (nf : f≠0) :
    let p := packedGcd (a-X) f
    p≠0 ∧ p * C p.leadingCoeff⁻¹ = gcd f (a-X) := by
  let p := packedGcd (a-X) f
  let h := gcd f (a-X)
  have dl : p ∣ f := by
    letI : DecidableEq F := fun x y => Classical.propDecidable (x=y)
    exact EuclideanDomain.gcd_dvd_left f (a-X)
  have dr : p ∣ a-X := by
    letI : DecidableEq F := fun x y => Classical.propDecidable (x=y)
    exact EuclideanDomain.gcd_dvd_right f (a-X)
  have np : p≠0 := fun z => nf (zero_dvd_iff.mp (z ▸ dl))
  have hl : h ∣ f := gcd_dvd_left _ _
  have hr : h ∣ a-X := gcd_dvd_right _ _
  have hp : h ∣ p := by
    letI : DecidableEq F := fun x y => Classical.propDecidable (x=y)
    exact EuclideanDomain.dvd_gcd hl hr
  change p≠0 ∧ p * C p.leadingCoeff⁻¹ = h
  refine ⟨np,?_⟩
  rw [← show normalize p = p * C p.leadingCoeff⁻¹ by
    rw [normalize_apply,Polynomial.coe_normUnit_of_ne_zero np]]
  exact dvd_antisymm_of_normalize_eq (normalize_idem _) (normalize_gcd _ _)
    (normalize_dvd_iff.mpr (dvd_gcd dl dr)) (dvd_normalize_iff.mpr hp)

end ANTLocal.Ch20.DistinctDegree
end

@[expose] public section
namespace ANTLocal.Ch20.DistinctDegree

open Polynomial ANTLocal.Computation.FieldRAM ANTLocal.Ch17.DenseBezout ANTLocal.Ch17.LongRemainder
open ANTLocal.Ch20.FrobeniusMachine ANTLocal.Ch20.FrobeniusMachine.IPTInput
open ANTLocal.Ch20.FrobeniusTestMachine

/-- The physical factor bank, saved modulus and resource frame seen by the
subsequent quotient phase. A leading-coefficient scaling recovers the monic
factor used in the algebraic DDF invariant. -/
structure PackedDdfOutcome {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (s z : State F) (entry d : ℕ) (g v : F[X]) : Prop where
  pc : z.pc = entry+239
  running : z.status = .running
  gcdWidth : z.naturals 0 = width (packedGcd (v-X) g)
  gcdCoefficients : ∀ i<d+1, z.fields i = (packedGcd (v-X) g).coeff i
  gcdFits : width (packedGcd (v-X) g) ≤ d+1
  rawNonzero : packedGcd (v-X) g ≠ 0
  monicFactor : let p := packedGcd (v-X) g
    p * C p.leadingCoeff⁻¹ = gcd g (v-X)
  modulus : ∀ i<d+1, z.fields (10*d+2+i)=g.coeff i
  residue : 3≤d → ∀ i<d, z.fields (3*d+1+i)=v.coeff i
  fieldOps : z.fieldOps ≤ s.fieldOps+Nat.size (Fintype.card F)*(8*d*d)+1+IPTCost.denseGcdCount (d+1)
  fieldSpace : z.fieldSpace ≤ max s.fieldSpace (11*d+3)
  highRegisters : ∀ j, 60≤j → z.naturals j=s.naturals j
  highFields : ∀ i, 11*d+3 ≤ i → z.fields i=s.fields i

theorem run_charge_mono {F : Type*} [Ring F] (P : Program) (I : Input F) :
    Monotone (fun t => (run P I t).fieldOps) := by
  apply monotone_nat_of_le_succ
  intro n
  change (run P I n).fieldOps ≤ (step P (run P I n)).fieldOps
  generalize run P I n = s
  classical
  unfold step
  split
  · rfl
  · split <;> first | rfl | (solve | simp [nextField,touch]) | (split <;> simp [nextField,touch])

set_option maxHeartbeats 2500000 in
-- Compose the two independently measured machine phases via their handoff facts.
/-- One physical DDF iteration produces the correctly classified gcd in its
first bank, with the saved modulus available for division. -/
theorem advanceFrobenius_packedFactor_measured {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (code : Program) (input : Input F) (time entry d k : ℕ) (g u : F[X])
    (powerGet : ∀ j<147, code[entry+j]?=(modularPowerCode entry)[j]?)
    (packGet : ∀ j<40, code[(entry+147)+j]?=(comparePackingCode (entry+147))[j]?)
    (subGet : ∀ j<4, code[((entry+147)+40)+j]?=subtractPackedX[j]?)
    (gcdGet : ∀ j<48, code[((entry+147)+44)+j]?=
      (denseGcdUnitProgram[j]?).map (comparisonRelocate ((entry+147)+44) (((entry+147)+44)+48)))
    (hd : 2≤d) (hg : g.Monic) (dg : g.natDegree=d) (du : u.natDegree<d)
    (hs : Squarefree g)
    (past : ∀ a : F[X], Irreducible a → a ∣ g → k < a.natDegree)
    (hu : AdjoinRoot.mk g u = AdjoinRoot.mk g (X ^ (Fintype.card F ^ k)))
    (pc : (run code input time).pc=entry) (running : (run code input time).status=.running)
    (regs : PowerRegs (run code input time) d (Fintype.card F) (powerMask (Nat.size (Fintype.card F))))
    (banks : PowerBanks (run code input time) d g u 1) :
    let q := Fintype.card F
    let v := advancePower q g u
    let h := gcd g (v-X)
    let r := g /ₘ h
    ∃ fuel,
      (run code input time).fieldOps+Nat.size q*(8*d*d)≤(run code input (time+fuel)).fieldOps ∧
      PackedDdfOutcome (run code input time) (run code input (time+fuel)) entry d g v ∧
      h.Monic ∧ r.Monic ∧ Squarefree h ∧ Squarefree r ∧ h*r=g ∧
      (∀ a : F[X], Irreducible a → (a∣h ↔ a∣g ∧ a.natDegree=k+1)) ∧
      (∀ a : F[X], Irreducible a → (a∣r ↔ a∣g ∧ k+1<a.natDegree)) ∧
      AdjoinRoot.mk r v = AdjoinRoot.mk r (X ^ (q ^ (k+1))) := by
  let q := Fintype.card F
  let v := advancePower q g u
  let pFuel := Nat.size q * powerRoundFuel d + 2
  let t := time+pFuel
  obtain ⟨p,rs,n,mem,op,sp,keep,powerFields⟩ :=
    modularPower_framed_correct code input time entry d q g u powerGet (by omega) hg dg du
      pc running regs banks
  have spec := advance_gcd_spec g u k hg hs past hu
  have dv : v.natDegree<d := by
    change ((u^q)%ₘ g).natDegree<d
    rw [←dg]
    apply natDegree_modByMonic_lt _ hg
    intro h
    rw [h,natDegree_one] at dg
    omega
  obtain ⟨fuel,_,pc',live',_,_,ops,space,width',coeff,fit,saved,residue,packedFields,nats⟩ :=
    packedComparison_correct code input t (entry+147) d q g u v hd dg hg dv
      packGet subGet gcdGet p rs n mem
  obtain ⟨np,norm⟩ := packedFactor_normalizes v g hg.ne_zero
  have elapsed : time+(pFuel+fuel)=t+fuel := by simp only [t,Nat.add_assoc]
  have lo : (run code input time).fieldOps+Nat.size q*(8*d*d) ≤ (run code input (t+fuel)).fieldOps := by
    exact (show (run code input t).fieldOps=(run code input time).fieldOps+Nat.size q*(8*d*d) from op).symm.le.trans
      (run_charge_mono code input (Nat.le_add_right t fuel))
  refine ⟨pFuel+fuel,elapsed ▸ lo,?_,spec⟩
  rw [elapsed]
  refine ⟨by convert pc' using 1 <;> omega,live',width',coeff,fit,np,norm,saved,residue,?_,?_,?_,?_⟩
  · have prior : (run code input t).fieldOps =
        (run code input time).fieldOps+Nat.size q*(8*d*d) := op
    rw [prior] at ops
    exact ops
  · exact space.trans
      (max_le (sp.trans (max_le (le_max_left _ _) ((by omega : 9*d+3≤11*d+3).trans (le_max_right _ _))))
        (le_max_right _ _))
  · intro j hi
    exact (nats j hi).trans (keep j (by omega))
  · intro i hi
    exact (packedFields i hi).trans (powerFields i (by omega))

theorem advanceFrobenius_packedFactor {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (code : Program) (input : Input F) (time entry d k : ℕ) (g u : F[X])
    (powerGet : ∀ j<147, code[entry+j]?=(modularPowerCode entry)[j]?)
    (packGet : ∀ j<40, code[(entry+147)+j]?=(comparePackingCode (entry+147))[j]?)
    (subGet : ∀ j<4, code[((entry+147)+40)+j]?=subtractPackedX[j]?)
    (gcdGet : ∀ j<48, code[((entry+147)+44)+j]?=
      (denseGcdUnitProgram[j]?).map (comparisonRelocate ((entry+147)+44) (((entry+147)+44)+48)))
    (hd : 2≤d) (hg : g.Monic) (dg : g.natDegree=d) (du : u.natDegree<d)
    (hs : Squarefree g)
    (past : ∀ a : F[X], Irreducible a → a ∣ g → k < a.natDegree)
    (hu : AdjoinRoot.mk g u = AdjoinRoot.mk g (X ^ (Fintype.card F ^ k)))
    (pc : (run code input time).pc=entry) (running : (run code input time).status=.running)
    (regs : PowerRegs (run code input time) d (Fintype.card F) (powerMask (Nat.size (Fintype.card F))))
    (banks : PowerBanks (run code input time) d g u 1) :
    let q := Fintype.card F
    let v := advancePower q g u
    let h := gcd g (v-X)
    let r := g /ₘ h
    ∃ fuel,
      PackedDdfOutcome (run code input time) (run code input (time+fuel)) entry d g v ∧
      h.Monic ∧ r.Monic ∧ Squarefree h ∧ Squarefree r ∧ h*r=g ∧
      (∀ a : F[X], Irreducible a → (a∣h ↔ a∣g ∧ a.natDegree=k+1)) ∧
      (∀ a : F[X], Irreducible a → (a∣r ↔ a∣g ∧ k+1<a.natDegree)) ∧
      AdjoinRoot.mk r v = AdjoinRoot.mk r (X ^ (q ^ (k+1))) := by
  obtain ⟨t,_,value⟩ := advanceFrobenius_packedFactor_measured code input time entry d k g u powerGet
    packGet subGet gcdGet hd hg dg du hs past hu pc running regs banks
  exact ⟨t,value⟩

end ANTLocal.Ch20.DistinctDegree
end

@[expose] public section
namespace ANTLocal.Ch20.DistinctDegree

open Polynomial ANTLocal.Computation.FieldRAM ANTLocal.Ch17.DenseBezout ANTLocal.Ch17.LongRemainder

/-- The width register locates the physical pivot used to make the returned
factor monic. This identifies every scaled field cell with the source factor. -/
theorem PackedDdfOutcome.factorCoeff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {s z : State F} {entry d : ℕ} {g v : F[X]}
    (outcome : PackedDdfOutcome s z entry d g v) (i : ℕ) (hi : i<d+1) :
    z.fields i * (z.fields (z.naturals 0-1))⁻¹ = (gcd g (v-X)).coeff i := by
  let p := packedGcd (v-X) g
  have w : z.naturals 0=p.natDegree+1 := by
    rw [outcome.gcdWidth, width]
    simp [outcome.rawNonzero, p]
  have within : p.natDegree<d+1 := by
    have h := outcome.gcdFits
    rw [show width p=p.natDegree+1 by rw [width]; simp [outcome.rawNonzero,p]] at h
    omega
  rw [w,Nat.add_sub_cancel, outcome.gcdCoefficients i hi,
    outcome.gcdCoefficients p.natDegree within, ← outcome.monicFactor, Polynomial.coeff_mul_C]
  rfl

end ANTLocal.Ch20.DistinctDegree
end


@[expose] public section
namespace ANTLocal.Ch20.DistinctDegree

open Polynomial EdFComplexity

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The live algebraic invariant at the first physical DDF loop entry. -/
theorem sweep_init (D : DdfLoop F) : SweepLaw D.f (ddfInit D) :=
  (source_run_law D 0).1

/-- The recomputed candidate is reduced modulo the new live divisor when a
factor is extracted. This preserves the classification invariant. -/
theorem sweep_step {f : F[X]} {s : DdfState F} (valid : SweepLaw f s) :
    SweepLaw f (ddfStep (Fintype.card F) s) :=
  source_step_law valid

/-- The exact source state observed at the next physical loop entry. -/
theorem sweep_step_data {f : F[X]} {s : DdfState F} (valid : SweepLaw f s) :
    let v := advancePower (Fintype.card F) s.f s.h
    let h := gcd s.f (v-X)
    let next := ddfStep (Fintype.card F) s
    next.f = s.f /ₘ h ∧
      next.L = s.L ++ (if h=1 then [] else [(h,s.k+1)]) ∧
      next.h = (if h=1 then v else v %ₘ (s.f /ₘ h)) ∧
      next.k = s.k+1 := by
  let v := advancePower (Fintype.card F) s.f s.h
  let h := gcd s.f (v-X)
  have pick := advance_gcd_spec s.f s.h s.k valid.monic valid.squarefree
    (fun a ha d => ((valid.residual_factors a ha).mp d).2) valid.power_law
  have hm : h.Monic := pick.1
  have div := divByMonic_eq_div s.f hm
  let rep : DdfState F := if h=1 then ⟨s.f,s.L,v,s.k+1⟩ else
    ⟨s.f/h,s.L++[(h,s.k+1)],v %ₘ (s.f/h),s.k+1⟩
  have rep_eq : ddfStep (Fintype.card F) s = rep := by
    unfold ddfStep
    rw [source_gcd _ _ valid.monic.ne_zero]
    rfl
  dsimp only
  rw [rep_eq]
  change rep.f = s.f /ₘ h ∧
    rep.L = s.L ++ (if h=1 then [] else [(h,s.k+1)]) ∧
    rep.h = (if h=1 then v else v %ₘ (s.f /ₘ h)) ∧ rep.k=s.k+1
  by_cases e : h=1
  · simp [rep,e]
  · simp [rep,e,div]

/-- The live modulus divides the original input. -/
theorem SweepLaw.residual_dvd {f : F[X]} {s : DdfState F} (valid : SweepLaw f s) : s.f ∣ f :=
  ⟨(s.L.map Prod.fst).prod, by rw [mul_comm,valid.reconstruct]⟩

/-- Every modulus passed to a physical sweep has degree at most the input's. -/
theorem SweepLaw.residual_degree_le {f : F[X]} {s : DdfState F} (valid : SweepLaw f s)
    (hf : f ≠ 0) : s.f.natDegree ≤ f.natDegree :=
  natDegree_le_of_dvd valid.residual_dvd hf

/-- The loop state stores its last tested degree. The next test can be
skipped when twice the next degree exceeds the remaining degree. -/
def sweepGuard (s : DdfState F) : Prop := 2*(s.k+1) ≤ s.f.natDegree

/-- Finish by writing the last nonunit residual as a single group. -/
noncomputable def sweepOutput (s : DdfState F) : List (F[X] × ℕ) :=
  if s.f=1 then s.L else s.L++[(s.f,s.f.natDegree)]

/-- If the early guard fails, a nonunit residual has only one irreducible
factor. Two factors would each have degree at least the next degree. -/
theorem SweepLaw.residual_irreducible {f : F[X]} {s : DdfState F} (valid : SweepLaw f s)
    (stop : ¬ sweepGuard s) (nonunit : s.f ≠ 1) : Irreducible s.f := by
  have noUnit : ¬ IsUnit s.f := fun a => nonunit (valid.monic.eq_one_of_isUnit a)
  obtain ⟨a,ha,b,ab⟩ := WfDvdMonoid.exists_irreducible_factor noUnit valid.monic.ne_zero
  have bn : b ≠ 0 := by
    intro e
    exact valid.monic.ne_zero (by simp [ab,e])
  by_cases unitB : IsUnit b
  · rw [ab]
    exact (irreducible_mul_isUnit unitB).mpr ha
  obtain ⟨c,hc,cd⟩ := WfDvdMonoid.exists_irreducible_factor unitB bn
  have aBig := ((valid.residual_factors a ha).mp ⟨b,ab⟩).2
  have db : b ∣ s.f := ⟨a,by rw [ab,mul_comm]⟩
  have cBig := ((valid.residual_factors c hc).mp (cd.trans db)).2
  have cb := natDegree_le_of_dvd cd bn
  have facDegree : s.f.natDegree = a.natDegree+b.natDegree := by
    rw [ab,natDegree_mul ha.ne_zero bn]
  unfold sweepGuard at stop
  omega

/-- A correctly stopped live state yields the full distinct-degree factor
list, including its final irreducible residual if there is one. -/
theorem sweep_finish {f : F[X]} {s : DdfState F} (valid : SweepLaw f s)
    (stop : ¬ sweepGuard s) :
    (s.f=1 ∨ Irreducible s.f) ∧ distinctDegreeDecomposition f (sweepOutput s) ∧
      (sweepOutput s).Pairwise (fun a b => a.2 < b.2) := by
  by_cases one : s.f=1
  · have spec : ∀ z ∈ s.L, z.1.Monic ∧ z.1 ≠ 1 ∧ 0 < z.2 ∧
        ∀ a : F[X], Irreducible a → (a ∣ z.1 ↔ a ∣ f ∧ a.natDegree=z.2) := by
      intro z hz
      obtain ⟨m,n,p,_,classify⟩ := valid.blocks_spec z hz
      exact ⟨m,n,p,classify⟩
    have prod : (s.L.map Prod.fst).prod=f := by
      simpa [one] using valid.reconstruct
    refine ⟨Or.inl one,?_⟩
    rw [sweepOutput,if_pos one]
    exact ⟨⟨spec,valid.increasing.imp (fun lt => ne_of_lt lt),prod⟩,valid.increasing⟩
  · have irr := valid.residual_irreducible stop one
    have above : s.k<s.f.natDegree := ((valid.residual_factors s.f irr).mp dvd_rfl).2
    have own : ∀ a : F[X], Irreducible a →
        (a∣s.f ↔ a∣f ∧ a.natDegree=s.f.natDegree) := by
      intro a ha
      constructor
      · intro h
        have degree : a.natDegree=s.f.natDegree := le_antisymm
          (natDegree_le_of_dvd h irr.ne_zero)
          (natDegree_le_of_dvd (ha.associated_of_dvd irr h).dvd' ha.ne_zero)
        exact ⟨h.trans valid.residual_dvd,degree⟩
      · rintro ⟨h,d⟩
        exact (valid.residual_factors a ha).mpr ⟨h,d ▸ above⟩
    have pairs : (s.L++[(s.f,s.f.natDegree)]).Pairwise (fun a b => a.2 < b.2) := by
      rw [List.pairwise_append]
      refine ⟨valid.increasing,by simp,?_⟩
      intro a ha b hb
      have equal : b=(s.f,s.f.natDegree) := List.mem_singleton.mp hb
      subst b
      exact lt_of_le_of_lt (valid.blocks_spec a ha).2.2.2.1 above
    have prod : ((s.L++[(s.f,s.f.natDegree)]).map Prod.fst).prod=f := by
      simpa [List.map_append,List.prod_append] using valid.reconstruct
    refine ⟨Or.inr irr,?_,by simpa [sweepOutput,one] using pairs⟩
    rw [sweepOutput,if_neg one]
    refine ⟨?_,pairs.imp (fun lt => ne_of_lt lt),prod⟩
    intro z hz
    rcases List.mem_append.mp hz with old | last
    · obtain ⟨m,n,p,_,pick⟩ := valid.blocks_spec z old
      exact ⟨m,n,p,pick⟩
    · have equal : z=(s.f,s.f.natDegree) := List.mem_singleton.mp last
      subst z
      exact ⟨valid.monic,one,irr.natDegree_pos,own⟩

end ANTLocal.Ch20.DistinctDegree
end


@[expose] public section
namespace ANTLocal.Ch20.DistinctDegree

open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM EdFComplexity

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Assemble bounded subroutines within the same physical DDF execution.
A live step runs the source body, and the finish branch serializes the
exact factor list. Accumulated charge uses the number of untested degrees;
workspace bounds compose with the already touched cells by taking maxima. -/
theorem sweep_machine (code : Program) (input : Input F) (f : F[X]) (nonzero : f≠0)
    (Ready : State F → DdfState F → Prop) (roundBudget finishBudget capacity : ℕ)
    (next : ∀ (time : ℕ) (s : DdfState F),
      Ready (run code input time) s → SweepLaw f s → sweepGuard s →
      ∃ fuel,
        Ready (run code input (time+fuel)) (ddfStep (Fintype.card F) s) ∧
        (run code input (time+fuel)).fieldOps ≤ (run code input time).fieldOps+roundBudget ∧
        (run code input (time+fuel)).fieldSpace ≤ max (run code input time).fieldSpace capacity)
    (finish : ∀ (time : ℕ) (s : DdfState F),
      Ready (run code input time) s → SweepLaw f s → ¬ sweepGuard s →
      ∃ fuel,
        (run code input (time+fuel)).status = .done ∧
        factorizationOutput (readOutput (run code input (time+fuel))) (sweepOutput s) ∧
        (run code input (time+fuel)).fieldOps ≤ (run code input time).fieldOps+finishBudget ∧
        (run code input (time+fuel)).fieldSpace ≤ max (run code input time).fieldSpace capacity)
    (time : ℕ) (s : DdfState F) (ready : Ready (run code input time) s)
    (valid : SweepLaw f s) (used : s.k ≤ f.natDegree) :
    ∃ stopTime factors,
      time≤stopTime ∧ (run code input stopTime).status=.done ∧
      factorizationOutput (readOutput (run code input stopTime)) factors ∧
      distinctDegreeDecomposition f factors ∧
      (run code input stopTime).fieldOps ≤
        (run code input time).fieldOps+(f.natDegree-s.k)*roundBudget+finishBudget ∧
      (run code input stopTime).fieldSpace ≤ max (run code input time).fieldSpace capacity := by
  have go (left time : ℕ) (s : DdfState F)
      (ready : Ready (run code input time) s) (valid : SweepLaw f s)
      (count : s.k+left=f.natDegree) :
      ∃ stopTime factors,
        time≤stopTime ∧ (run code input stopTime).status=.done ∧
        factorizationOutput (readOutput (run code input stopTime)) factors ∧
        distinctDegreeDecomposition f factors ∧
        (run code input stopTime).fieldOps ≤ (run code input time).fieldOps+left*roundBudget+finishBudget ∧
        (run code input stopTime).fieldSpace ≤ max (run code input time).fieldSpace capacity := by
    induction left using Nat.strong_induction_on generalizing time s with
    | h left ih =>
      by_cases active : sweepGuard s
      · have activeBound := valid.residual_degree_le nonzero
        have positive : 0<left := by unfold sweepGuard at active; omega
        obtain ⟨fuel,live',ops',space'⟩ := next time s ready valid active
        let s' := ddfStep (Fintype.card F) s
        have count' : s'.k+(left-1)=f.natDegree := by
          change (ddfStep (Fintype.card F) s).k + (left-1) = _
          rw [(sweep_step_data valid).2.2.2]
          omega
        obtain ⟨t,L,le,done,encode,ls,ops,space⟩ :=
          ih (left-1) (by omega) (time+fuel) s' live' (sweep_step valid) count'
        refine ⟨t,L,by omega,done,encode,ls,?_,?_⟩
        · have expand : left*roundBudget = (left-1)*roundBudget+roundBudget := by
            conv_lhs => rw [show left=(left-1)+1 by omega]
            exact Nat.succ_mul _ _
          rw [expand]
          omega
        · exact space.trans (max_le space' (le_max_right _ _))
      · obtain ⟨fuel,done,encode,ops,space⟩ := finish time s ready valid active
        exact ⟨time+fuel,sweepOutput s,by omega,done,encode,(sweep_finish valid active).2.1,by omega,space⟩
  exact go (f.natDegree-s.k) time s ready valid (by omega)

/-- Uniform quadratic bounds for the three phases imply the source's cubic
operation bound. The bound also applies when the size parameter is zero. -/
theorem sweep_cubic_budget (d q start each finish A B C : ℕ)
    (positive : 0<d)
    (startup : start ≤ A*d^2*Nat.size q)
    (round : each ≤ B*d^2*Nat.size q)
    (ending : finish ≤ C*d^2*Nat.size q) :
    start+d*each+finish ≤ (A+B+C)*d^3*Nat.size q := by
  have dLe : d^2≤d^3 := Nat.pow_le_pow_right positive (by decide)
  have sLe : A*d^2*Nat.size q ≤ A*d^3*Nat.size q :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ dLe)
  have fLe : C*d^2*Nat.size q ≤ C*d^3*Nat.size q :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ dLe)
  have rLe : d*each≤B*d^3*Nat.size q := by
    calc d*each ≤ d*(B*d^2*Nat.size q) := Nat.mul_le_mul_left d round
         _ = B*d^3*Nat.size q := by ring
  calc start+d*each+finish ≤ A*d^3*Nat.size q+B*d^3*Nat.size q+C*d^3*Nat.size q := by
         omega
       _ = (A+B+C)*d^3*Nat.size q := by ring

/-- Import a checked final state into the public workspace contract.
The peak bound refers to the raw state and includes the original input. -/
theorem computes_from_final {code : Program} {input : Input F} {t ops space : ℕ}
    (done : (run code input t).status=.done)
    (charge : (run code input t).fieldOps≤ops)
    (room : (run code input t).fieldSpace ≤ input.fields.length+space) :
    ComputesWithWorkspace code input (readOutput (run code input t)) ops space :=
  ⟨t,(run code input t).fieldOps,(run code input t).fieldSpace,⟨done,rfl,rfl,rfl⟩,charge,room⟩

end ANTLocal.Ch20.DistinctDegree
end


@[expose] public section
namespace ANTLocal.Ch20.DistinctDegree

open Polynomial ANTLocal.Computation EdFComplexity

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The initial Frobenius value fits the live modulus bank. -/
theorem sweep_init_reduced (D : DdfLoop F) :
    (ddfInit D).h.natDegree < (ddfInit D).f.natDegree := by
  change (X %ₘ D.f).natDegree < D.f.natDegree
  apply natDegree_modByMonic_lt _ D.monic
  intro one
  have hp := D.degree_pos
  simp [one] at hp

/-- After a physical round there is room in the next power bank whenever
the residual is nonunit. A unit residual goes to the finish branch. -/
theorem sweep_step_reduced {f : F[X]} {s : DdfState F} (valid : SweepLaw f s)
    (active : (ddfStep (Fintype.card F) s).f ≠ 1) :
    (ddfStep (Fintype.card F) s).h.natDegree <
      (ddfStep (Fintype.card F) s).f.natDegree := by
  let v := advancePower (Fintype.card F) s.f s.h
  let h := gcd s.f (v-X)
  let next := ddfStep (Fintype.card F) s
  have data := sweep_step_data valid
  change next.f = s.f /ₘ h ∧ _ ∧ next.h =
    (if h=1 then v else v %ₘ (s.f /ₘ h)) ∧ _ at data
  change next.f ≠ 1 at active
  change next.h.natDegree<next.f.natDegree
  by_cases one : h=1
  · have rf : next.f=s.f := by simpa [one] using data.1
    have hf : s.f≠1 := fun e => active (rf.trans e)
    rw [show next.h=v by simpa [one] using data.2.2.1,rf]
    exact natDegree_modByMonic_lt _ valid.monic hf
  · rw [show next.h=v %ₘ next.f by simpa [one,←data.1] using data.2.2.1]
    exact natDegree_modByMonic_lt _ (sweep_step valid).monic active

private theorem output_buffer_counts (L : List (F[X] × ℕ))
    (good : ∀ z ∈ L, z.1.Monic ∧ z.1≠1) :
    let product := (L.map Prod.fst).prod
    product.Monic ∧ L.length ≤ product.natDegree ∧
      ((L.map (fun z => polynomialCoefficients z.1)).flatten).length =
        product.natDegree+L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨aM,aNe⟩ := good a (by simp)
    obtain ⟨LM,Ln,Lf⟩ := ih (fun z hz => good z (by simp [hz]))
    have apos : 0<a.1.natDegree := by
      apply Nat.pos_of_ne_zero
      intro zero
      apply aNe
      have lead : a.1.coeff 0=1 := by
        change a.1.coeff a.1.natDegree=1 at aM
        simpa only [zero] using aM
      rw [eq_C_of_natDegree_eq_zero zero,lead,C_1]
    have deg : (a.1 * (L.map Prod.fst).prod).natDegree =
        a.1.natDegree + ((L.map Prod.fst).prod).natDegree :=
      natDegree_mul aM.ne_zero LM.ne_zero
    dsimp only
    rw [List.map_cons,List.prod_cons]
    refine ⟨aM.mul LM,?_,?_⟩
    · rw [List.length_cons,deg]
      omega
    · rw [List.map_cons,List.flatten_cons,List.length_append,Lf,deg,List.length_cons]
      simp [polynomialCoefficients]
      omega

/-- The dense output of any distinct-degree decomposition fits a linear
factor bank. Natural metadata uses two cells for each nonunit factor. -/
theorem decomposition_buffer_bound {f : F[X]} {L : List (F[X] × ℕ)}
    (out : distinctDegreeDecomposition f L) :
    L.length≤f.natDegree ∧
      ((L.map (fun z => polynomialCoefficients z.1)).flatten).length≤2*f.natDegree := by
  obtain ⟨_,len,fields⟩ := output_buffer_counts L
    (fun z hz => ⟨(out.1 z hz).1,(out.1 z hz).2.1⟩)
  rw [out.2.2] at len fields
  exact ⟨len,by omega⟩

/-- The partial output already written during any physical round also fits the
same linear bank. The unused degree remains in the active modulus. -/
theorem SweepLaw.buffer_bound {f : F[X]} {s : DdfState F} (valid : SweepLaw f s) :
    let product := (s.L.map Prod.fst).prod
    s.L.length ≤ f.natDegree - s.f.natDegree ∧
      ((s.L.map (fun z => polynomialCoefficients z.1)).flatten).length ≤
        2*(f.natDegree - s.f.natDegree) := by
  let product := (s.L.map Prod.fst).prod
  have counts := output_buffer_counts s.L
    (fun z hz => ⟨(valid.blocks_spec z hz).1,(valid.blocks_spec z hz).2.1⟩)
  obtain ⟨monic,len,fields⟩ := counts
  change s.L.length ≤ product.natDegree at len
  change ((s.L.map (fun z => polynomialCoefficients z.1)).flatten).length =
    product.natDegree+s.L.length at fields
  have degrees : f.natDegree=product.natDegree+s.f.natDegree := by
    rw [← valid.reconstruct,natDegree_mul monic.ne_zero valid.monic.ne_zero]
  exact ⟨by omega,by omega⟩

end ANTLocal.Ch20.DistinctDegree
end


@[expose] public section
namespace ANTLocal.Ch20.DistinctDegree

open Polynomial ANTLocal.Computation.FieldRAM ANTLocal.Ch17.DenseBezout ANTLocal.Ch17.LongRemainder

/-- Scale the active packed coefficient bank in place. Register 0 gives its
width. The leading cell holds its inverse while the lower cells are
scaled, and the final instruction writes the monic leading coefficient. -/
def normalizePackedCode (entry : ℕ) : Program :=
  [.natConst 52 0, .natConst 53 1, .natSub 54 0 53, .fieldInv 54 54,
   .branchNatEq 52 54 (entry+8) (entry+5), .fieldMul 52 52 54, .natAdd 52 52 53,
   .jump (entry+4), .fieldConst 54 1]

def normalizePackedFuel (w : ℕ) : ℕ := 4*(w-1)+6

/-- Only the loop index, the constant one and the pivot address are written. -/
def NormalizeNaturalFrame {F : Type*} (s z : State F) : Prop :=
  ∀ j, j ≠ 52 → j ≠ 53 → j ≠ 54 → z.naturals j=s.naturals j

private structure ScaleFrame {F : Type*} [Field F]
    (s z : State F) (entry w i : ℕ) (c : F) : Prop where
  pc : z.pc=entry+4
  live : z.status=.running
  width : z.naturals 0=w+1
  limit : z.naturals 54=w
  index : z.naturals 52=i
  one : z.naturals 53=1
  naturals : NormalizeNaturalFrame s z
  fields : ∀ j, z.fields j=(if j < i then s.fields j*c else if j=w then c else s.fields j)
  ops : z.fieldOps=s.fieldOps+1+i
  space : z.fieldSpace=max s.fieldSpace (w+1)

private abbrev FetchNormalize (code : Program) (entry : ℕ) : Prop :=
  ∀ j < 9, code[entry+j]?=(normalizePackedCode entry)[j]?

set_option maxHeartbeats 1600000 in
-- Expose the four selected instructions while keeping the prior execution opaque.
private theorem normalizeStart {F : Type*} [Field F] (code : Program) (input : Input F)
    (time entry w : ℕ) (fetch : FetchNormalize code entry)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (width : (run code input time).naturals 0=w+1)
    (pivot : (run code input time).fields w ≠ 0) :
    ScaleFrame (run code input time) (run code input (time+4)) entry w 0
      ((run code input time).fields w)⁻¹ := by
  let s := run code input time
  have h0 : code[entry]?=some (.natConst 52 0) := fetch 0 (by decide)
  have h1 : code[entry+1]?=some (.natConst 53 1) := fetch 1 (by decide)
  have h2 : code[entry+2]?=some (.natSub 54 0 53) := fetch 2 (by decide)
  have h3 : code[entry+3]?=some (.fieldInv 54 54) := fetch 3 (by decide)
  have unit : IsUnit (s.fields w) := isUnit_iff_ne_zero.mpr pivot
  have inv : ((unit.unit⁻¹ : Fˣ) : F) = (s.fields w)⁻¹ := by
    rw [Units.val_inv_eq_inv_val,unit.unit_spec]
  let a := nextNat s 52 0
  let b := nextNat a 53 1
  let c := nextNat b 54 w
  have atA : run code input (time+1)=a := by
    rw [run]
    simp [a,s,step,pc,live,h0]
  have atB : run code input (time+2)=b := by
    rw [run,atA]
    simp [a,b,s,nextNat,step,pc,live,h1]
  have atC : run code input (time+3)=c := by
    rw [run,atB]
    simp [a,b,c,s,nextNat,step,pc,live,h2,width,Nat.add_assoc]
  have atD : run code input (time+4)=nextField c w (s.fields w)⁻¹ [w] 1 := by
    rw [run,atC]
    have cp : c.pc=entry+3 := by simp [a,b,c,s,nextNat,pc,Nat.add_assoc]
    have cl : c.status=.running := live
    have cr : c.naturals 54=w := by simp [c,nextNat]
    have cf : c.fields=s.fields := rfl
    simp [step,cp,cl,h3,cr,cf,inv,show s.fields w ≠ 0 from pivot]
  rw [atD]
  constructor <;>
    simp [a,b,c,s,nextNat,nextField,touch,pc,live,width,Nat.add_assoc,NormalizeNaturalFrame]
  · intro j n52 n53 n54
    simp [Function.update_of_ne n52,Function.update_of_ne n53,Function.update_of_ne n54]
  · intro j
    by_cases hj : j=w <;> simp [hj]

set_option maxHeartbeats 1800000 in
-- Read the indirect loop addresses and unfold one four-instruction pass.
private theorem normalizeCycle {F : Type*} [Field F] (code : Program) (input : Input F)
    (s : State F) (time entry w i : ℕ) (c : F) (fetch : FetchNormalize code entry)
    (frame : ScaleFrame s (run code input time) entry w i c) (hi : i < w) :
    ScaleFrame s (run code input (time+4)) entry w (i+1) c := by
  obtain ⟨pc,live,r0,r54,r52,r53,nats,fields,ops,space⟩ := frame
  have h4 : code[entry+4]?=some (.branchNatEq 52 54 (entry+8) (entry+5)) := fetch 4 (by decide)
  have h5 : code[entry+5]?=some (.fieldMul 52 52 54) := fetch 5 (by decide)
  have h6 : code[entry+6]?=some (.natAdd 52 52 53) := fetch 6 (by decide)
  have h7 : code[entry+7]?=some (.jump (entry+4)) := fetch 7 (by decide)
  have atI : (run code input time).fields i=s.fields i := by
    simpa [hi.ne] using fields i
  have atW : (run code input time).fields w=c := by
    simpa [show ¬w < i by omega] using fields w
  have spI : max (max s.fieldSpace (w+1)) (i+1) = max s.fieldSpace (w+1) :=
    max_eq_left ((by omega : i+1 ≤ w+1).trans (le_max_right _ _))
  let u := run code input time
  let a := {u with pc:=entry+5}
  let b := nextField a i (s.fields i*c) [i,w] 1
  let e := nextNat b 52 (i+1)
  have first : run code input (time+1)=a := by
    rw [run]
    simp [a,u,step,pc,live,h4,r52,r54,hi.ne]
  have second : run code input (time+2)=b := by
    rw [run,first]
    change step code a=b
    have ha : a.status=.running := live
    have i' : a.naturals 52=i := r52
    have w' : a.naturals 54=w := r54
    have sa : a.fields i=s.fields i := atI
    have wa : a.fields w=c := atW
    simp [step,b,ha,show a.pc=entry+5 from rfl,h5,i',w',sa,wa]
  have third : run code input (time+3)=e := by
    rw [run,second]
    have hb : b.status=.running := live
    have bp : b.pc=entry+6 := rfl
    change step code b=e
    have i' : b.naturals 52=i := r52
    have one : b.naturals 53=1 := r53
    simp [step,e,hb,bp,h6,i',one]
  have last : run code input (time+4)={e with pc:=entry+4} := by
    rw [run,third]
    have el : e.status=.running := live
    have ep : e.pc=entry+7 := rfl
    simp [step,el,ep,h7]
  rw [last]
  constructor <;>
    simp [e,b,a,u,nextNat,nextField,touch,r0,r54,r53,live,ops,space,spI,
      NormalizeNaturalFrame,Nat.add_assoc]
  · intro j n52 n53 n54
    rw [Function.update_of_ne n52]
    exact nats j n52 n53 n54
  · intro j
    by_cases eq : j=i
    · subst j; simp
    · rw [Function.update_of_ne eq,fields]
      by_cases small : j < i
      · simp [small,small.le]
      · simp [small,show ¬j ≤ i by omega]

private theorem normalizeLoop {F : Type*} [Field F] (code : Program) (input : Input F)
    (s : State F) (entry w : ℕ) (c : F) (fetch : FetchNormalize code entry)
    (k i time : ℕ) (remaining : i+k=w)
    (frame : ScaleFrame s (run code input time) entry w i c) :
    ScaleFrame s (run code input (time+4*k)) entry w w c := by
  induction k generalizing i time with
  | zero => simpa [show i=w by omega] using frame
  | succ k ih =>
    rw [show time+4*(k+1)=time+4+4*k by omega]
    exact ih (i+1) (time+4) (by omega)
      (normalizeCycle code input s time entry w i c fetch frame (by omega))

/-- The normalization restores the packed output, charges one inversion and one
multiplication per lower coefficient, and frames the rest of the caller state. -/
structure NormalizePackedResult {F : Type*} [Field F]
    (s z : State F) (entry w : ℕ) : Prop where
  pc : z.pc=entry+9
  running : z.status=.running
  width : z.naturals 0=w
  scaled : ∀ i < w, z.fields i=s.fields i*(s.fields (w-1))⁻¹
  fields : ∀ i, w ≤ i → z.fields i=s.fields i
  naturals : NormalizeNaturalFrame s z
  ops : z.fieldOps=s.fieldOps+w
  space : z.fieldSpace=max s.fieldSpace w

set_option maxHeartbeats 1500000 in
-- Apply the final branch and restoration to the finished loop invariant.
private theorem normalizeFinish {F : Type*} [Field F] (code : Program) (input : Input F)
    (s : State F) (time entry m : ℕ) (fetch : FetchNormalize code entry)
    (pivot : s.fields m ≠ 0)
    (frame : ScaleFrame s (run code input time) entry m m (s.fields m)⁻¹) :
    NormalizePackedResult s (run code input (time+2)) entry (m+1) := by
  obtain ⟨pc,live,r0,r54,r52,_,nats,fields,ops,space⟩ := frame
  have h4 : code[entry+4]?=some (.branchNatEq 52 54 (entry+8) (entry+5)) := fetch 4 (by decide)
  have h8 : code[entry+8]?=some (.fieldConst 54 1) := fetch 8 (by decide)
  let u := run code input time
  let a := {u with pc:=entry+8}
  have first : run code input (time+1)=a := by
    rw [run]
    simp [a,u,step,pc,live,h4,r52,r54]
  have second : run code input (time+2)=nextField a m 1 [] 0 := by
    rw [run,first]
    have al : a.status=.running := live
    have ar : a.naturals 54=m := r54
    simp [step,show a.pc=entry+8 from rfl,al,ar,h8]
  rw [second]
  refine ⟨by simp [a,nextField,touch,Nat.add_assoc],live,r0,?_,?_,nats,?_,?_⟩
  · intro i hi
    change Function.update u.fields m 1 i = s.fields i*(s.fields (m+1-1))⁻¹
    rw [Nat.add_sub_cancel]
    by_cases eq : i=m
    · subst i; simp [pivot]
    · have small : i < m := by omega
      rw [Function.update_of_ne eq,fields,if_pos small]
  · intro i hi
    change Function.update u.fields m 1 i = s.fields i
    rw [Function.update_of_ne (by omega : i ≠ m),fields,if_neg (by omega : ¬i < m),
      if_neg (by omega : i ≠ m)]
  · rw [show (nextField a m 1 [] 0).fieldOps=u.fieldOps from Nat.add_zero _,ops]
    omega
  · change max u.fieldSpace (m+1) = max s.fieldSpace (m+1)
    simp [u,space]

/-- The caller's active bank is scaled by the inverse of its original final
coefficient, with no writes outside the bank and no extra field cells. -/
theorem normalizePacked_executes {F : Type*} [Field F] (code : Program) (input : Input F)
    (time entry w : ℕ) (fetch : ∀ j < 9, code[entry+j]?=(normalizePackedCode entry)[j]?)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (width : (run code input time).naturals 0=w) (pos : 0 < w)
    (pivot : (run code input time).fields (w-1) ≠ 0) :
    NormalizePackedResult (run code input time)
      (run code input (time+normalizePackedFuel w)) entry w := by
  let s := run code input time
  let m := w-1
  have wm : m+1=w := by dsimp [m]; omega
  let c := (s.fields m)⁻¹
  have head := normalizeStart code input time entry m fetch pc live (width.trans wm.symm) pivot
  have scaled := normalizeLoop code input s entry m c fetch m 0 (time+4) (by omega) head
  have tail := normalizeFinish code input s (time+4+4*m) entry m fetch pivot scaled
  rw [wm] at tail
  rw [show time+normalizePackedFuel w = time+4+4*m+2 by unfold normalizePackedFuel m; omega]
  exact tail

end ANTLocal.Ch20.DistinctDegree
end

@[expose] public section
namespace ANTLocal.Ch20.DistinctDegree

open Polynomial ANTLocal.Computation.FieldRAM ANTLocal.Ch17.DenseBezout ANTLocal.Ch17.LongRemainder

/-- The quotient phase receives the monic factor and unchanged saved modulus
and residue banks, with the normalizing operation charge recorded exactly. -/
structure NormalizedDdfOutcome {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (s z r : State F) (entry d : ℕ) (g v : F[X]) : Prop where
  pc : r.pc = entry+248
  running : r.status = .running
  width : r.naturals 0 = (gcd g (v-X)).natDegree+1
  widthPreserved : r.naturals 0 = z.naturals 0
  factorMonic : (gcd g (v-X)).Monic
  coefficients : ∀ i < d+1, r.fields i = (gcd g (v-X)).coeff i
  fields : ∀ i, d+1 ≤ i → r.fields i = z.fields i
  modulus : ∀ i < d+1, r.fields (10*d+2+i) = g.coeff i
  residue : 3 ≤ d → ∀ i < d, r.fields (3*d+1+i) = v.coeff i
  naturals : NormalizeNaturalFrame z r
  highRegisters : ∀ j, 60 ≤ j → r.naturals j = s.naturals j
  fieldOps : r.fieldOps = z.fieldOps+z.naturals 0
  fieldSpace : r.fieldSpace = max z.fieldSpace (z.naturals 0)
  room : r.fieldSpace ≤ max s.fieldSpace (11*d+3)

private structure PackedFactorData {F : Type*} [Field F] [DecidableEq F]
    (z : State F) (d : ℕ) (g v : F[X]) : Prop where
  positive : 0 < z.naturals 0
  fits : z.naturals 0 ≤ d+1
  pivot : z.fields (z.naturals 0-1) ≠ 0
  width : z.naturals 0 = (gcd g (v-X)).natDegree+1
  monic : (gcd g (v-X)).Monic
  padding : ∀ i < d+1, z.naturals 0 ≤ i → z.fields i = 0

private theorem PackedDdfOutcome.factorData {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {s z : State F} {entry d : ℕ} {g v : F[X]} (outcome : PackedDdfOutcome s z entry d g v) :
    PackedFactorData z d g v := by
  let p := packedGcd (v-X) g
  let h := gcd g (v-X)
  have hn : p ≠ 0 := outcome.rawNonzero
  have wp : width p = p.natDegree+1 := if_neg hn
  have w : z.naturals 0 = p.natDegree+1 := outcome.gcdWidth.trans wp
  have fit : z.naturals 0 ≤ d+1 := outcome.gcdWidth.le.trans outcome.gcdFits
  have pd : p.natDegree < d+1 := by omega
  have cell : z.fields p.natDegree = p.coeff p.natDegree := outcome.gcdCoefficients _ pd
  have norm : p * C p.leadingCoeff⁻¹ = h := outcome.monicFactor
  have dd : h.natDegree = p.natDegree :=
    (congrArg Polynomial.natDegree norm).symm.trans (natDegree_mul_leadingCoeff_self_inv p)
  have monic : h.Monic := norm ▸ monic_mul_leadingCoeff_inv hn
  refine ⟨by omega,fit,?_,w.trans (congrArg (·+1) dd.symm),monic,?_⟩
  · rw [w,Nat.add_sub_cancel,cell,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hn
  · intro i hi lower
    have bound : p.natDegree+1 ≤ i := by rwa [← w]
    calc
      z.fields i = p.coeff i := outcome.gcdCoefficients i hi
      _ = 0 := coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le bound)

private theorem PackedDdfOutcome.acceptNormalization
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {s z r : State F} {entry d : ℕ} {g v : F[X]}
    (outcome : PackedDdfOutcome s z entry d g v)
    (result : NormalizePackedResult z r (entry+239) (z.naturals 0)) :
    NormalizedDdfOutcome s z r entry d g v := by
  let data := outcome.factorData
  have preserve (i : ℕ) (hi : d+1 ≤ i) : r.fields i=z.fields i :=
    result.fields i (data.fits.trans hi)
  refine ⟨by simpa [Nat.add_assoc] using result.pc,result.running,
    result.width.trans data.width,result.width,data.monic,?_,preserve,?_,?_,
    result.naturals,?_,result.ops,result.space,?_⟩
  · intro i hi
    have coeff := outcome.factorCoeff i hi
    by_cases low : i < z.naturals 0
    · exact (result.scaled i low).trans coeff
    · have above : z.naturals 0 ≤ i := le_of_not_gt low
      have zero := data.padding i hi above
      rw [result.fields i above]
      simpa [zero] using coeff
  · intro i hi
    exact (preserve _ (by omega)).trans (outcome.modulus i hi)
  · intro hd i hi
    exact (preserve _ (by omega)).trans (outcome.residue hd i hi)
  · intro j hi
    exact (result.naturals j (by omega) (by omega) (by omega)).trans
      (outcome.highRegisters j hi)
  · rw [result.space]
    exact max_le outcome.fieldSpace (data.fits.trans (by omega))

/-- Normalize the actual packed Euclidean result of one DDF step in place. -/
theorem PackedDdfOutcome.normalize_correct
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (code : Program) (input : Input F)
    {s : State F} {time entry d : ℕ} {g v : F[X]}
    (outcome : PackedDdfOutcome s (run code input time) entry d g v)
    (fetch : ∀ j < 9, code[(entry+239)+j]?=(normalizePackedCode (entry+239))[j]?) :
    NormalizedDdfOutcome s (run code input time)
      (run code input (time+normalizePackedFuel ((run code input time).naturals 0)))
      entry d g v := by
  let data := outcome.factorData
  exact outcome.acceptNormalization (normalizePacked_executes code input time (entry+239)
    ((run code input time).naturals 0) fetch outcome.pc outcome.running rfl data.positive data.pivot)

end ANTLocal.Ch20.DistinctDegree
end


@[expose] public section
namespace ANTLocal.Ch20.DdfMachine

open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.RIP

def controlTape (xs : List Assignment) : Program :=
  RandomFieldRAM.deterministicCode (controls xs)

def bufferTape (entry : ℕ) (copy : Bool) : Program :=
  RandomFieldRAM.deterministicCode (bufferCode entry copy)

private theorem lift_controlTape (xs : List Assignment) :
    liftFieldProgram (controlTape xs) = controls xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases a <;> exact congrArg (List.cons _) ih

private theorem lift_bufferTape (entry : ℕ) (copy : Bool) :
    liftFieldProgram (bufferTape entry copy) = bufferCode entry copy := by
  cases copy <;> rfl

private theorem lift_fetch {code p : Program} {a i : ℕ} (get : code[a+i]? = p[i]?) :
    (liftFieldProgram code)[a+i]? = (liftFieldProgram p)[i]? := by
  simp only [liftFieldProgram, List.getElem?_map, get]

private theorem advance_lifted {F : Type*} [Field F] [Fintype F]
    (code : Program) (input : Input F) (time fuel : ℕ) (z : State F)
    (h : advance (liftFieldProgram code) fuel (PMF.pure (run code input time,0)) = PMF.pure (z,0)) :
    run code input (time+fuel) = z := by
  have eq := continueLiftedFieldProgram_eq_run code input time fuel 0
  change advance (liftFieldProgram code) fuel (PMF.pure (run code input time,0)) = _ at eq
  rw [h] at eq
  have h : (z,0) ∈ (PMF.pure (run code input (time+fuel),0)).support := by
    rw [← eq]
    simp
  have same : z = run code input (time+fuel) := by simpa using h
  exact same.symm

/-- A straight-line block of integer controls, executed as part of a
single deterministic FieldRAM tape. -/
theorem controls_on_run {F : Type*} [Field F] [Fintype F]
    (code : Program) (input : Input F) (time entry : ℕ) (xs : List Assignment)
    (fetch : ∀ i < xs.length, code[entry+i]? = (controlTape xs)[i]?)
    (pc : (run code input time).pc = entry) (live : (run code input time).status = .running) :
    run code input (time+xs.length) = afterControls (run code input time) xs := by
  apply advance_lifted
  apply controls_correct _ _ _ _ live
  intro i hi
  rw [pc, ← lift_controlTape]
  exact lift_fetch (fetch i hi)

/-- A copy or zeroing block on the deterministic tape, with the same
coefficient and counter guarantees as its counted interpreter version. -/
theorem buffer_on_run {F : Type*} [Field F] [Fintype F]
    (code : Program) (input : Input F) (time entry dst src width : ℕ) (copy : Bool)
    (fetch : ∀ i < 6, code[entry+i]? = (bufferTape entry copy)[i]?)
    (ready : BufferEntry (run code input time) entry dst src width)
    (apart : copy = true → dst+width ≤ src ∨ src+width ≤ dst) :
    BufferResult (run code input time) (run code input (time+(6*width+1))) entry dst src width copy := by
  have loc : ∀ i<6, (liftFieldProgram code)[entry+i]? = (bufferCode entry copy)[i]? := by
    intro i hi
    rw [← lift_bufferTape]
    exact lift_fetch (fetch i hi)
  obtain ⟨z,ran,res⟩ := bufferCode_correct (liftFieldProgram code) (run code input time)
    entry dst src width 0 copy ready apart loc
  rwa [advance_lifted code input time (6*width+1) z ran]

/-- A verifier for a segment can fetch that segment out of a concatenated
program without unfolding the instructions in the preceding segment. -/
theorem ddf_fetch (code left block right : Program) (entry : ℕ)
    (fetch : ∀ j < (left++block++right).length, code[entry+j]?=(left++block++right)[j]?) :
    ∀ i < block.length, code[entry+left.length+i]?=block[i]? := by
  intro i hi
  rw [Nat.add_assoc,fetch _ (by simp; omega),List.append_assoc,
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_append_left hi]

end ANTLocal.Ch20.DdfMachine
end



@[expose] public section
namespace ANTLocal.Ch20.DdfMachine

open Polynomial ANTLocal.Computation.FieldRAM

/-- The physical comparison, changing to a monic factor, exact division,
and reduction into the residual quotient all fit one uniform round budget. -/
theorem ddf_round_budget (d q e t w : ℕ) (hd : 0 < d) (hq : 0 < q)
    (he : e ≤ d) (ht : t ≤ d) (hw : w ≤ d+1) :
    Nat.size q*(8*d*d)+1+IPTCost.denseGcdCount (d+1)+w+
      2*e*(d+1-e)+2*t*(d-t) ≤ 56*d^2*Nat.size q := by
  have hb := IPTCost.testBudget_le d q hd (Nat.size_pos.mpr hq)
  have root : Nat.size q*(8*d*d)+1+IPTCost.denseGcdCount (d+1)+w ≤ IPTCost.testBudget d q := by
    unfold IPTCost.testBudget
    have same : Nat.size q*(8*d*d) = 8*d^2*Nat.size q := by ring
    omega
  have div : 2*e*(d+1-e) ≤ 2*d*(d+1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 he) (Nat.sub_le _ _)
  have red : 2*t*(d-t) ≤ 2*d*d :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 ht) (Nat.sub_le _ _)
  have add : 2*d*(d+1)+2*d*d ≤ 6*d^2 := by
    have sq : d ≤ d^2 := by simpa [pow_two] using Nat.mul_le_mul_left d (show 1≤d by omega)
    nlinarith
  have scale : 6*d^2 ≤ 6*d^2 * Nat.size q := by
    simpa using Nat.mul_le_mul_left (6*d^2) (Nat.size_pos.mpr hq)
  calc
    _ ≤ IPTCost.testBudget d q + (2*d*(d+1)+2*d*d) := by omega
    _ ≤ 50*d^2*Nat.size q + (6*d^2*Nat.size q) := Nat.add_le_add hb (add.trans scale)
    _ = _ := by ring

def sweepGuardCode (entry runBody finish : ℕ) : Program :=
  [.natAdd 77 73 63,.natAdd 78 77 77,.branchNatLt 61 78 finish runBody]

/-- The physical guard tests the next, rather than the last completed,
degree. Register 77 is also the label for a factor produced by this round. -/
theorem sweepGuard_correct {F : Type*} [Field F] (code : Program) (input : Input F)
    (time entry runBody finish d k : ℕ)
    (fetch : ∀ i < 3, code[entry+i]? = (sweepGuardCode entry runBody finish)[i]?)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (degree : (run code input time).naturals 61=d)
    (iteration : (run code input time).naturals 73=k)
    (one : (run code input time).naturals 63=1) :
    let s := run code input time
    let z := run code input (time+3)
    z.pc=(if 2*(k+1)≤d then runBody else finish) ∧ z.status=.running ∧ z.naturals 77=k+1 ∧
      z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace ∧
      ∀ i, i≠77 → i≠78 → z.naturals i=s.naturals i := by
  have a : code[entry]?=some (.natAdd 77 73 63) := by simpa [sweepGuardCode] using fetch 0 (by decide)
  have b : code[entry+1]?=some (.natAdd 78 77 77) := fetch 1 (by decide)
  have c : code[entry+2]?=some (.branchNatLt 61 78 finish runBody) := fetch 2 (by decide)
  dsimp only
  simp only [run]
  by_cases h : 2*(k+1)≤d
  · have h' : ¬ d < k+(1+(k+1)) := by omega
    simp [step,pc,live,a,b,c,degree,iteration,one,nextNat,Nat.add_assoc,h,h']
    intro i x y
    rw [Function.update_of_ne y,Function.update_of_ne x]
  · have h' : d < k+(1+(k+1)) := by omega
    simp [step,pc,live,a,b,c,degree,iteration,one,nextNat,Nat.add_assoc,h,h']
    intro i x y
    rw [Function.update_of_ne y,Function.update_of_ne x]

end ANTLocal.Ch20.DdfMachine
end



@[expose] public section
namespace ANTLocal.Ch20.DdfMachine

open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.Proposal.RIP

/-- Read the original and active degree from the canonical polynomial width
and initialize the sweep counts. Register 66 addresses the linear coefficient
in the first Frobenius base bank. -/
def ddfInitialControls : List Assignment :=
  [.const 62 0, .const 63 1, .sub 60 1 63, .add 61 60 62,
   .add 64 0 62, .add 65 60 62, .const 73 0, .const 74 0, .const 75 0,
   .add 66 60 63, .add 66 66 63]

/-- The fixed DDF prefix retains the input polynomial and creates the initial
Frobenius base in the second coefficient bank. -/
def ddfInitialCode : Program :=
  controlTape ddfInitialControls ++ [.fieldConst 66 1]

theorem ddfInitialCode_length : ddfInitialCode.length=12 := rfl

/-- The physical state for the first guard or reset. Output streams start empty
and the field-arithmetic counter is still zero. -/
structure DdfInitialFrame {F : Type*} [Field F]
    (s : State F) (d q : ℕ) (f : F[X]) : Prop where
  pc : s.pc=12
  live : s.status=.running
  r60 : s.naturals 60=d
  r61 : s.naturals 61=d
  r62 : s.naturals 62=0
  r63 : s.naturals 63=1
  r64 : s.naturals 64=q
  r65 : s.naturals 65=d
  r66 : s.naturals 66=d+2
  r73 : s.naturals 73=0
  r74 : s.naturals 74=0
  r75 : s.naturals 75=0
  modulus : ∀ i < d+1, s.fields i=f.coeff i
  base : ∀ i < d, s.fields (d+1+i)=(X : F[X]).coeff i
  ops : s.fieldOps=0
  space : s.fieldSpace=d+3

set_option maxHeartbeats 1900000 in
-- Keep the integer prefix separate from the single indirect field write.
/-- Execute the original-input prefix on an ambient DDF instruction tape. -/
theorem ddfInitialCode_correct {F : Type*} [Field F] [Fintype F]
    (code : Program) (f : F[X]) (q : ℕ)
    (get : ∀ j<12, code[j]?=ddfInitialCode[j]?) :
    DdfInitialFrame (run code (polynomialInput [q] [f]) 12) f.natDegree q f := by
  let d := f.natDegree
  let I := polynomialInput [q] [f]
  let start := initial I
  let s := afterControls start ddfInitialControls
  have headers := FrobeniusMachine.IPTInput.setup_input_headers q f
  have n0 : start.naturals 0=q := headers.1
  have n1 : start.naturals 1=d+1 := headers.2.1
  have initialSpace : start.fieldSpace=d+1 := headers.2.2.1
  have old (i : ℕ) : start.fields i=f.coeff i := headers.2.2.2 i
  have controlLen : (controlTape ddfInitialControls).length=11 := rfl
  have loc : ∀ i < ddfInitialControls.length, code[0+i]?=(controlTape ddfInitialControls)[i]? := by
    intro i hi
    have small : i<11 := hi
    simpa only [Nat.zero_add,ddfInitialCode,
      List.getElem?_append_left (show i < (controlTape ddfInitialControls).length from
        controlLen.symm ▸ small)] using get i (by omega)
  have controls : run code I 11=s :=
    controls_on_run code I 0 0 ddfInitialControls loc rfl rfl
  obtain ⟨sp,sl,sf,so,ss⟩ := afterControls_frame start ddfInitialControls
  have sp' : s.pc=11 := sp
  have sl' : s.status=.running := sl.trans rfl
  have last : code[11]?=some (.fieldConst 66 1) := get 11 (by decide)
  have r66 : s.naturals 66=d+2 := by
    change start.naturals 1-1+1+1=d+2
    rw [n1,Nat.add_sub_cancel]
  have ran : run code I 12=nextField s (d+2) 1 [] 0 := by
    change run code I (11+1)=_
    rw [run,controls]
    simp [step,sp',sl',last,r66]
  have r60 : s.naturals 60=d := by
    change start.naturals 1-1=d
    rw [n1,Nat.add_sub_cancel]
  have r61 : s.naturals 61=d := by
    change start.naturals 1-1=d
    rw [n1,Nat.add_sub_cancel]
  have r64 : s.naturals 64=q := by
    exact n0
  have r65 : s.naturals 65=d := by
    change start.naturals 1-1=d
    rw [n1,Nat.add_sub_cancel]
  rw [ran]
  refine ⟨congrArg (·+1) sp',sl',r60,r61,rfl,rfl,r64,r65,r66,rfl,rfl,rfl,?_,?_,?_,?_⟩
  · intro i hi
    change Function.update s.fields (d+2) 1 i=f.coeff i
    rw [Function.update_of_ne (by omega),show s.fields=start.fields from sf,old]
  · intro i hi
    change Function.update s.fields (d+2) 1 (d+1+i)=(X : F[X]).coeff i
    by_cases linear : i=1
    · subst i; simp [Nat.add_assoc]
    · rw [Function.update_of_ne (by omega : d+1+i≠d+2),
        show s.fields=start.fields from sf,old,coeff_X,if_neg (Ne.symm linear)]
      exact coeff_eq_zero_of_natDegree_lt (by dsimp [d]; omega)
  · change s.fieldOps+0=0
    exact (Nat.add_zero _).trans (so.trans rfl)
  · change max s.fieldSpace (d+3)=d+3
    rw [show s.fieldSpace=start.fieldSpace from ss,initialSpace]
    omega

/-- Before the first comparison, the linear base already has its canonical
reduced representation whenever the input degree is at least two. -/
theorem DdfInitialFrame.base_reduced {F : Type*} [Field F] {s : State F}
    {d q : ℕ} {f : F[X]} (frame : DdfInitialFrame s d q f)
    (monic : f.Monic) (degree : f.natDegree=d) (hd : 2 ≤ d) :
    ∀ i < d, s.fields (d+1+i)=((X : F[X]) %ₘ f).coeff i := by
  have width : (X : F[X]).degree < f.degree := by
    rw [degree_X,degree_eq_natDegree monic.ne_zero,degree]
    exact_mod_cast (show 1 < d by omega)
  simpa only [(modByMonic_eq_self_iff monic).mpr width] using frame.base

end ANTLocal.Ch20.DdfMachine
end


@[expose] public section
namespace ANTLocal.Ch20.DdfMachine

open ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.FrobeniusMachine.IPTInput

/-- Factor coefficients are retained beyond the transient Frobenius banks. -/
def factorFieldBase (N : ℕ) : ℕ := 11*N+10

/-- Metadata lives beyond every fixed register used by the factor routines. -/
def factorNatBase (N : ℕ) : ℕ := 100+2*N

def appendFactorHead : Program :=
  [.natConst 78 11,.natMul 78 78 60,.natConst 79 10,.natAdd 78 78 79,
   .natAdd 50 78 74,.natConst 49 0,.natAdd 51 76 62]

def appendFactorMeta (resume : ℕ) : Program :=
  [.natConst 78 2,.natMul 78 78 60,.natConst 79 100,.natAdd 78 78 79,
   .natAdd 78 78 75,.natStore 78 76,.natAdd 78 78 63,.natStore 78 77,
   .natAdd 75 75 63,.natAdd 75 75 63,.natAdd 74 74 76,.jump resume]

/-- Append the low factor coefficients, followed by the width/degree record.
Registers 74 and 75 are the counts of previously written field and natural
cells. The factor width and its degree tag come from registers 76 and 77. -/
def appendFactorCode (entry resume : ℕ) : Program :=
  appendFactorHead ++ copyBankCode (entry+7) ++ appendFactorMeta resume

theorem appendFactorCode_length (entry resume : ℕ) : (appendFactorCode entry resume).length=27 := rfl

private abbrev AppendFetch (code : Program) (entry resume : ℕ) :=
  ∀ j < 27, code[entry+j]? = (appendFactorCode entry resume)[j]?

private theorem append_get_head {code : Program} {e resume : ℕ} (fetch : AppendFetch code e resume)
    (j : ℕ) (hj : j<7) : code[e+j]?=appendFactorHead[j]? := by
  rw [fetch j (by omega)]
  simp only [appendFactorCode,List.append_assoc]
  rw [List.getElem?_append_left (by simpa [appendFactorHead] using hj)]

private theorem append_get_copy {code : Program} {e resume : ℕ} (fetch : AppendFetch code e resume) :
    ∀ j<8, code[e+7+j]?=(copyBankCode (e+7))[j]? := by
  intro j hj
  rw [Nat.add_assoc, fetch (7+j) (by omega)]
  simp only [appendFactorCode,List.append_assoc]
  rw [List.getElem?_append_right (by simp [appendFactorHead]),
    show 7+j-appendFactorHead.length=j by simp [appendFactorHead],
    List.getElem?_append_left (by simpa [copyBankCode] using hj)]

private theorem append_get_meta {code : Program} {e resume : ℕ} (fetch : AppendFetch code e resume) :
    ∀ j<12, code[e+15+j]?=(appendFactorMeta resume)[j]? := by
  intro j hj
  rw [Nat.add_assoc,fetch (15+j) (by omega)]
  simp only [appendFactorCode,←List.append_assoc]
  rw [List.getElem?_append_right (by simp [appendFactorHead,copyBankCode])]
  simp [appendFactorHead,copyBankCode]

private theorem append_head {F : Type*} [Ring F] (code : Program) (input : Input F)
    (t e resume N used width : ℕ) (fetch : AppendFetch code e resume)
    (pc : (run code input t).pc=e) (live : (run code input t).status=.running)
    (degree : (run code input t).naturals 60=N) (zero : (run code input t).naturals 62=0)
    (fieldUsed : (run code input t).naturals 74=used)
    (factorWidth : (run code input t).naturals 76=width) :
    let s := run code input t
    let z := run code input (t+7)
    z.pc=e+7 ∧ z.status=.running ∧ z.naturals 49=0 ∧
      z.naturals 50=factorFieldBase N+used ∧ z.naturals 51=width ∧
      z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace ∧
      ∀ j, j≠49 → j≠50 → j≠51 → j≠78 → j≠79 → z.naturals j=s.naturals j := by
  have f0 : code[e]?=some (.natConst 78 11) := by
    simpa [appendFactorHead] using append_get_head fetch 0 (by decide)
  have f1 : code[e+1]?=some (.natMul 78 78 60) := append_get_head fetch 1 (by decide)
  have f2 : code[e+2]?=some (.natConst 79 10) := append_get_head fetch 2 (by decide)
  have f3 : code[e+3]?=some (.natAdd 78 78 79) := append_get_head fetch 3 (by decide)
  have f4 : code[e+4]?=some (.natAdd 50 78 74) := append_get_head fetch 4 (by decide)
  have f5 : code[e+5]?=some (.natConst 49 0) := append_get_head fetch 5 (by decide)
  have f6 : code[e+6]?=some (.natAdd 51 76 62) := append_get_head fetch 6 (by decide)
  simp only [run]
  simp [step,nextNat,pc,live,degree,zero,fieldUsed,factorWidth,
    f0,f1,f2,f3,f4,f5,f6,Nat.add_assoc,factorFieldBase]
  intro j h49 h50 h51 h78 h79
  simp only [Function.update_of_ne h49,Function.update_of_ne h50,Function.update_of_ne h51,
    Function.update_of_ne h78,Function.update_of_ne h79]

private theorem append_run_after {F : Type*} [Ring F] (code : Program) (input : Input F)
    (t n : ℕ) : run code input (t+n) = (step code)^[n] (run code input t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ,run,Function.iterate_succ_apply',ih]

private theorem append_store_pair {F : Type*} [Ring F] (code : Program)
    (u : State F) (e a width tag : ℕ)
    (up : u.pc=e+20) (ul : u.status=.running)
    (u63 : u.naturals 63=1) (u76 : u.naturals 76=width)
    (u77 : u.naturals 77=tag) (u78 : u.naturals 78=a) (high : 100≤a)
    (f5 : code[e+20]?=some (.natStore 78 76))
    (f6 : code[e+21]?=some (.natAdd 78 78 63))
    (f7 : code[e+22]?=some (.natStore 78 77)) :
    let m := (step code)^[3] u
    m.pc=e+23 ∧ m.status=.running ∧ m.fields=u.fields ∧ m.fieldOps=u.fieldOps ∧
      m.fieldSpace=u.fieldSpace ∧ m.naturals =
        Function.update (Function.update (Function.update u.naturals a width) 78 (a+1)) (a+1) tag := by
  have keep (j : ℕ) (low : j<100) : j≠a := by omega
  simp [Function.iterate_succ_apply,step,nextNat,up,ul,u63,u76,u77,u78,
    f5,f6,f7,Nat.add_assoc,keep 63 (by decide),keep 77 (by decide),keep 78 (by decide)]

private theorem append_update_counts {F : Type*} [Ring F] (code : Program)
    (m : State F) (e resume used count width : ℕ)
    (mp : m.pc=e+23) (ml : m.status=.running)
    (m63 : m.naturals 63=1) (m74 : m.naturals 74=used)
    (m75 : m.naturals 75=count) (m76 : m.naturals 76=width)
    (f8 : code[e+23]?=some (.natAdd 75 75 63))
    (f9 : code[e+24]?=some (.natAdd 75 75 63))
    (f10 : code[e+25]?=some (.natAdd 74 74 76))
    (f11 : code[e+26]?=some (.jump resume)) :
    let z := (step code)^[4] m
    z.pc=resume ∧ z.status=.running ∧ z.fields=m.fields ∧ z.fieldOps=m.fieldOps ∧ z.fieldSpace=m.fieldSpace ∧
      z.naturals = Function.update (Function.update m.naturals 75 (count+2)) 74 (used+width) := by
  simp [Function.iterate_succ_apply,step,nextNat,mp,ml,m63,m74,m75,m76,
    f8,f9,f10,f11,Nat.add_assoc]

section
attribute [local irreducible] ANTLocal.Computation.FieldRAM.step ANTLocal.Computation.FieldRAM.run

set_option maxHeartbeats 700000 in
private theorem append_meta_state {F : Type*} [Ring F] (code : Program)
    (s : State F)
    (e resume N used count width tag : ℕ) (fetch : AppendFetch code e resume)
    (pc : s.pc=e+15) (live : s.status=.running)
    (degree : s.naturals 60=N) (one : s.naturals 63=1)
    (fieldUsed : s.naturals 74=used)
    (natUsed : s.naturals 75=count)
    (factorWidth : s.naturals 76=width)
    (factorTag : s.naturals 77=tag) :
    let a := factorNatBase N+count
    let z := (step code)^[12] s
    z.pc=resume ∧ z.status=.running ∧
      z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace ∧
      z.naturals 74=used+width ∧ z.naturals 75=count+2 ∧
      z.naturals a=width ∧ z.naturals (a+1)=tag ∧
      (∀ j, j≠74 → j≠75 → j≠78 → j≠79 → j≠a → j≠a+1 → z.naturals j=s.naturals j) := by
  let a := factorNatBase N+count
  have above : 100≤a := by unfold a factorNatBase;omega
  have keep0 (j : ℕ) (low : j<100) : j≠a := by omega
  have keep1 (j : ℕ) (low : j<100) : j≠a+1 := by omega
  have f0 : code[e+15]?=some (.natConst 78 2) := by
    simpa [appendFactorMeta] using append_get_meta fetch 0 (by decide)
  have f1 : code[e+16]?=some (.natMul 78 78 60) := append_get_meta fetch 1 (by decide)
  have f2 : code[e+17]?=some (.natConst 79 100) := append_get_meta fetch 2 (by decide)
  have f3 : code[e+18]?=some (.natAdd 78 78 79) := append_get_meta fetch 3 (by decide)
  have f4 : code[e+19]?=some (.natAdd 78 78 75) := append_get_meta fetch 4 (by decide)
  have f5 : code[e+20]?=some (.natStore 78 76) := append_get_meta fetch 5 (by decide)
  have f6 : code[e+21]?=some (.natAdd 78 78 63) := append_get_meta fetch 6 (by decide)
  have f7 : code[e+22]?=some (.natStore 78 77) := append_get_meta fetch 7 (by decide)
  have f8 : code[e+23]?=some (.natAdd 75 75 63) := append_get_meta fetch 8 (by decide)
  have f9 : code[e+24]?=some (.natAdd 75 75 63) := append_get_meta fetch 9 (by decide)
  have f10 : code[e+25]?=some (.natAdd 74 74 76) := append_get_meta fetch 10 (by decide)
  have f11 : code[e+26]?=some (.jump resume) := append_get_meta fetch 11 (by decide)
  let u := (step code)^[5] s
  have calcAddr : 2*N+100+count=a := by simp [a,factorNatBase,Nat.add_comm]
  have head :
      u.pc=e+20 ∧ u.status=.running ∧ u.fields=s.fields ∧ u.fieldOps=s.fieldOps ∧
        u.fieldSpace=s.fieldSpace ∧ u.naturals =
          Function.update (Function.update s.naturals 79 100) 78 a := by
    simp [u,Function.iterate_succ_apply,step,nextNat,pc,live,degree,natUsed,
      f0,f1,f2,f3,f4,Nat.add_assoc,calcAddr]
    funext j
    by_cases u : j=78
    · simp [u]
    · by_cases v : j=79
      · simp [v]
      · simp [u,v]
  obtain ⟨up,ul,uf,uc,us,un⟩ := head
  have u63 : u.naturals 63=1 := by rw [un]; exact one
  have u74 : u.naturals 74=used := by rw [un]; exact fieldUsed
  have u75 : u.naturals 75=count := by rw [un]; exact natUsed
  have u76 : u.naturals 76=width := by rw [un]; exact factorWidth
  have u77 : u.naturals 77=tag := by rw [un]; exact factorTag
  have u78 : u.naturals 78=a := by rw [un]; exact Function.update_self _ _ _
  let m := (step code)^[3] u
  have middle :
      m.pc=e+23 ∧ m.status=.running ∧ m.fields=u.fields ∧ m.fieldOps=u.fieldOps ∧
      m.fieldSpace=u.fieldSpace ∧ m.naturals =
        Function.update (Function.update (Function.update u.naturals a width) 78 (a+1)) (a+1) tag := by
    exact append_store_pair code u e a width tag up ul u63 u76 u77 u78 above f5 f6 f7
  obtain ⟨mp,ml,mf,mc,ms,mn⟩ := middle
  have mKeep (j : ℕ) (low : j<100) (outside : j≠78) : m.naturals j=u.naturals j := by
    rw [mn,Function.update_of_ne (keep1 j low),Function.update_of_ne outside,
      Function.update_of_ne (keep0 j low)]
  have m63 := (mKeep 63 (by decide) (by decide)).trans u63
  have m74 := (mKeep 74 (by decide) (by decide)).trans u74
  have m75 := (mKeep 75 (by decide) (by decide)).trans u75
  have m76 := (mKeep 76 (by decide) (by decide)).trans u76
  let z := (step code)^[4] m
  have after :
      z.pc=resume ∧ z.status=.running ∧ z.fields=m.fields ∧ z.fieldOps=m.fieldOps ∧ z.fieldSpace=m.fieldSpace ∧
      z.naturals = Function.update (Function.update m.naturals 75 (count+2)) 74 (used+width) := by
    exact append_update_counts code m e resume used count width mp ml m63 m74 m75 m76 f8 f9 f10 f11
  obtain ⟨zp,zl,zf,zc,zs,zn⟩ := after
  rw [mn] at zn
  have elapsed : (step code)^[12] s = z := by
    change (step code)^[4+(3+5)] s = z
    rw [Function.iterate_add_apply, Function.iterate_add_apply]
  dsimp only
  rw [elapsed]
  change z.pc=resume ∧ z.status=.running ∧ z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace ∧
    z.naturals 74=used+width ∧ z.naturals 75=count+2 ∧
    z.naturals a=width ∧ z.naturals (a+1)=tag ∧ _
  refine ⟨zp,zl,zf.trans (mf.trans uf),zc.trans (mc.trans uc),zs.trans (ms.trans us),?_,?_,?_,?_,?_⟩
  · rw [zn,Function.update_self]
  · rw [zn,Function.update_of_ne (by decide),Function.update_self]
  · rw [zn,Function.update_of_ne (by omega),Function.update_of_ne (by omega),
      Function.update_of_ne (by omega),Function.update_of_ne (by omega),Function.update_self]
  · rw [zn,Function.update_of_ne (by omega),Function.update_of_ne (by omega),Function.update_self]
  · intro j j74 j75 j78 j79 ja ja'
    rw [zn,Function.update_of_ne j74,Function.update_of_ne j75,Function.update_of_ne ja',
      Function.update_of_ne j78,Function.update_of_ne ja,un,Function.update_of_ne j78,Function.update_of_ne j79]


private theorem append_meta {F : Type*} [Ring F] (code : Program) (input : Input F)
    (t e resume N used count width tag : ℕ) (fetch : AppendFetch code e resume)
    (pc : (run code input t).pc=e+15) (live : (run code input t).status=.running)
    (degree : (run code input t).naturals 60=N) (one : (run code input t).naturals 63=1)
    (fieldUsed : (run code input t).naturals 74=used)
    (natUsed : (run code input t).naturals 75=count)
    (factorWidth : (run code input t).naturals 76=width)
    (factorTag : (run code input t).naturals 77=tag) :
    let a := factorNatBase N+count
    let s := run code input t
    let z := run code input (t+12)
    z.pc=resume ∧ z.status=.running ∧
      z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace ∧
      z.naturals 74=used+width ∧ z.naturals 75=count+2 ∧
      z.naturals a=width ∧ z.naturals (a+1)=tag ∧
      (∀ j, j≠74 → j≠75 → j≠78 → j≠79 → j≠a → j≠a+1 → z.naturals j=s.naturals j) := by
  dsimp only
  rw [append_run_after code input t 12]
  exact append_meta_state code (run code input t) e resume N used count width tag fetch
    pc live degree one fieldUsed natUsed factorWidth factorTag

/-- The physical factor append retains both earlier output streams and
unrelated live banks. Charges arise only in the preceding factor arithmetic. -/
structure AppendFactorResult {F : Type*} (s z : State F)
    (resume N fields naturals width tag : ℕ) : Prop where
  pc : z.pc=resume
  live : z.status=.running
  charge : z.fieldOps=s.fieldOps
  space : z.fieldSpace≤max s.fieldSpace (factorFieldBase N+fields+width)
  fieldCount : z.naturals 74=fields+width
  naturalCount : z.naturals 75=naturals+2
  widthValue : z.naturals (factorNatBase N+naturals)=width
  tagValue : z.naturals (factorNatBase N+naturals+1)=tag
  fieldValue : ∀ j<width, z.fields (factorFieldBase N+fields+j)=s.fields j
  fieldFrame : ∀ j, j<factorFieldBase N+fields ∨ factorFieldBase N+fields+width≤j →
    z.fields j=s.fields j
  naturalFrame : ∀ j, j≠49 → j≠50 → j≠51 → j≠54 → j≠55 → j≠74 → j≠75 → j≠78 → j≠79 →
    j≠factorNatBase N+naturals → j≠factorNatBase N+naturals+1 →
    z.naturals j=s.naturals j

/-- Execute the append inside the caller's deterministic tape, with exact
output addresses, pointer updates and preservation of both input banks. -/
theorem appendFactor_correct {F : Type*} [Ring F] (code : Program) (input : Input F)
    (t e resume N fields naturals width tag : ℕ) (widthBound : width ≤ N+1)
    (fetch : ∀ j<27, code[e+j]?=(appendFactorCode e resume)[j]?)
    (pc : (run code input t).pc=e) (live : (run code input t).status=.running)
    (degree : (run code input t).naturals 60=N) (zero : (run code input t).naturals 62=0)
    (one : (run code input t).naturals 63=1)
    (fieldUsed : (run code input t).naturals 74=fields)
    (natUsed : (run code input t).naturals 75=naturals)
    (factorWidth : (run code input t).naturals 76=width)
    (factorTag : (run code input t).naturals 77=tag) :
    AppendFactorResult (run code input t) (run code input (t+22+6*width))
      resume N fields naturals width tag := by
  let dst := factorFieldBase N+fields
  have apart : 0+width≤dst := by unfold dst factorFieldBase; omega
  obtain ⟨hp,hl,a,b,c,hf,hc,hs,hn⟩ :=
    append_head code input t e resume N fields width fetch pc live degree zero fieldUsed factorWidth
  obtain ⟨cp,cl,charge,room,cn,stored,kept⟩ :=
    copyBank_correct (code := code) (input := input) (append_get_copy fetch)
      (t+7) 0 dst width (Or.inl apart) hp hl a b c
  let mid := t+7+2+6*width+1
  have frame (j : ℕ) (a : j≠49) (b : j≠50) (c : j≠51) (d : j≠54) (f : j≠55)
      (g : j≠78) (h : j≠79) : (run code input mid).naturals j=(run code input t).naturals j :=
    (cn j a b c d f).trans (hn j a b c g h)
  have cp' : (run code input mid).pc=e+15 := by simpa [mid,Nat.add_assoc] using cp
  obtain ⟨zp,zl,zf,zo,zs,z74,z75,zw,zt,zn⟩ :=
    append_meta code input mid e resume N fields naturals width tag fetch cp' cl
      ((frame 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans degree)
      ((frame 63 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans one)
      ((frame 74 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans fieldUsed)
      ((frame 75 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans natUsed)
      ((frame 76 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans factorWidth)
      ((frame 77 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans factorTag)
  rw [show t+22+6*width=mid+12 by dsimp [mid]; omega]
  refine ⟨zp,zl,zo.trans (charge.trans hc),?_,z74,z75,zw,zt,?_,?_,?_⟩
  · rw [zs]
    exact room.trans (by rw [hs,max_eq_right (by omega : 0+width≤dst+width)])
  · intro j hj
    rw [zf]
    exact (stored j hj).trans (by rw [hf,Nat.zero_add])
  · intro j hj
    rw [zf]
    exact (kept j hj).trans (congrFun hf j)
  · intro j a b c d f g h i k left right
    exact (zn j g h i k left right).trans (frame j a b c d f i k)

end
end ANTLocal.Ch20.DdfMachine
end

@[expose] public section
namespace ANTLocal.Ch20.DdfMachine

open Polynomial ANTLocal.Computation ANTLocal.Computation.FieldRAM

/-- The coefficient stream of the output list. -/
noncomputable def factorFields {F : Type*} [Semiring F] (L : List (F[X] × ℕ)) : List F :=
  (L.map (fun z => polynomialCoefficients z.1)).flatten

/-- The width and degree metadata of the output list. -/
def factorNaturals {F : Type*} [Semiring F] (L : List (F[X] × ℕ)) : List ℕ :=
  (L.map (fun z => [z.1.natDegree+1,z.2])).flatten

/-- Live output streams below the high-water extent. These cells are recorded
throughout the loop and copied to the public output locations on exit. -/
structure StoredFactors {F : Type*} [Semiring F] (s : State F)
    (N : ℕ) (L : List (F[X] × ℕ)) : Prop where
  fieldCount : s.naturals 74=(factorFields L).length
  naturalCount : s.naturals 75=(factorNaturals L).length
  fieldValues : ∀ j < (factorFields L).length,
    (factorFields L)[j]?=some (s.fields (factorFieldBase N+j))
  naturalValues : ∀ j < (factorNaturals L).length,
    (factorNaturals L)[j]?=some (s.naturals (factorNatBase N+j))

theorem StoredFactors.empty {F : Type*} [Semiring F] (s : State F) (N : ℕ)
    (fields : s.naturals 74=0) (nats : s.naturals 75=0) : StoredFactors s N [] :=
  ⟨fields,nats,fun _ h => (Nat.not_lt_zero _ h).elim,fun _ h => (Nat.not_lt_zero _ h).elim⟩

/-- Propagate a stored list across arithmetic that preserves the output
banks and their counts. -/
theorem StoredFactors.transport {F : Type*} [Semiring F] {s z : State F} {N : ℕ}
    {L : List (F[X] × ℕ)} (before : StoredFactors s N L)
    (fieldCount : z.naturals 74=s.naturals 74) (natCount : z.naturals 75=s.naturals 75)
    (fields : ∀ j≥factorFieldBase N, z.fields j=s.fields j)
    (nats : ∀ j≥factorNatBase N, z.naturals j=s.naturals j) :
    StoredFactors z N L := by
  refine ⟨fieldCount.trans before.fieldCount,natCount.trans before.naturalCount,?_,?_⟩
  · intro j h
    rw [fields _ (Nat.le_add_right _ _)]
    exact before.fieldValues j h
  · intro j h
    rw [nats _ (Nat.le_add_right _ _)]
    exact before.naturalValues j h

/-- The physical append leaves all active outer-work registers unchanged. -/
theorem AppendFactorResult.outerRegisters {F : Type*} {s z : State F}
    {resume N fs ns width tag : ℕ} (result : AppendFactorResult s z resume N fs ns width tag) :
    ∀ j, 60≤j → j≤73 → z.naturals j=s.naturals j := by
  have a : 100≤factorNatBase N+ns := by unfold factorNatBase; omega
  intro j lower upper
  exact result.naturalFrame j (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Append correctness at the representation boundary. The two stored
streams grow by exactly the applicable polynomial and its source degree. -/
theorem AppendFactorResult.stores {F : Type*} [Semiring F] {s z : State F}
    {resume N k : ℕ} {L : List (F[X] × ℕ)} {p : F[X]}
    (prior : StoredFactors s N L)
    (appended : AppendFactorResult s z resume N (factorFields L).length
      (factorNaturals L).length (p.natDegree+1) k)
    (factor : ∀ j < p.natDegree+1, s.fields j=p.coeff j) :
    StoredFactors z N (L++[(p,k)]) := by
  let nf := (factorFields L).length
  let nn := (factorNaturals L).length
  have field_append : factorFields (L++[(p,k)]) = factorFields L ++ polynomialCoefficients p := by
    simp [factorFields,List.map_append,List.flatten_append]
  have nat_append : factorNaturals (L++[(p,k)]) = factorNaturals L ++ [p.natDegree+1,k] := by
    simp [factorNaturals,List.map_append,List.flatten_append]
  have coeff_len : (polynomialCoefficients p).length=p.natDegree+1 := by simp [polynomialCoefficients]
  refine ⟨?_,?_,?_,?_⟩
  · rw [field_append,List.length_append,coeff_len]
    exact appended.fieldCount
  · rw [nat_append,List.length_append]
    exact appended.naturalCount
  · intro j jLt
    rw [field_append,List.length_append,coeff_len] at jLt
    rw [field_append]
    by_cases old : j < nf
    · rw [List.getElem?_append_left old,prior.fieldValues j old,appended.fieldFrame _ (Or.inl (by omega))]
    · have new : j-nf<p.natDegree+1 := by omega
      have loc : factorFieldBase N+j = factorFieldBase N+nf+(j-nf) := by omega
      rw [List.getElem?_append_right (by omega : nf≤j),loc,appended.fieldValue _ new,factor _ new]
      change (List.ofFn (fun i : Fin (p.natDegree+1) => p.coeff i.val))[j-nf]? = some (p.coeff (j-nf))
      rw [List.getElem?_ofFn]
      simp [new]
  · intro j jLt
    rw [nat_append,List.length_append] at jLt
    change j<nn+2 at jLt
    rw [nat_append]
    by_cases old : j < nn
    · have high : 100≤factorNatBase N+j := by unfold factorNatBase; omega
      rw [List.getElem?_append_left old,prior.naturalValues j old]
      rw [appended.naturalFrame _ (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    · have start : nn≤j := by omega
      rw [List.getElem?_append_right start]
      by_cases first : j=nn
      · rw [first,Nat.sub_self,appended.widthValue]
        rfl
      · have second : j=nn+1 := by omega
        rw [second,Nat.add_sub_cancel_left,← Nat.add_assoc,appended.tagValue]
        rfl

/-- Two copied banks and the exact header lengths give the canonical output
record used by the main theorem. -/
theorem StoredFactors.readout {F : Type*} [Semiring F] {s z : State F} {N : ℕ}
    {L : List (F[X] × ℕ)} (source : StoredFactors s N L)
    (nHeader : z.naturals 0=(factorNaturals L).length)
    (fHeader : z.naturals 1=(factorFields L).length)
    (naturals : ∀ j < (factorNaturals L).length, z.naturals (j+2)=s.naturals (factorNatBase N+j))
    (fields : ∀ j < (factorFields L).length, z.fields j=s.fields (factorFieldBase N+j)) :
    factorizationOutput (readOutput z) L := by
  change (readOutput z).naturals=factorNaturals L ∧ (readOutput z).fields=factorFields L
  constructor
  · apply List.ext_getElem?
    intro j
    by_cases h : j < (factorNaturals L).length
    · rw [source.naturalValues j h]
      simp [readOutput,List.getElem?_ofFn,nHeader,h,naturals]
    · have absent : (factorNaturals L)[j]?=none := List.getElem?_eq_none (by omega)
      rw [absent]
      simp [readOutput,List.getElem?_ofFn,nHeader,h]
  · apply List.ext_getElem?
    intro j
    by_cases h : j < (factorFields L).length
    · rw [source.fieldValues j h]
      simp [readOutput,List.getElem?_ofFn,fHeader,h,fields]
    · have absent : (factorFields L)[j]?=none := List.getElem?_eq_none (by omega)
      rw [absent]
      simp [readOutput,List.getElem?_ofFn,fHeader,h]

end ANTLocal.Ch20.DdfMachine
end

@[expose] public section
namespace ANTLocal.Ch20.DdfMachine

open ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.FrobeniusMachine.IPTInput

/-- Prepare the final field-copy pointers. -/
def outputFieldHead : Program :=
  [.natConst 49 11,.natMul 49 49 60,.natConst 79 10,.natAdd 49 49 79,
    .natConst 50 0,.natAdd 51 74 62]

/-- The subsequent natural-copy block receives the header lengths and the
address of the saved natural stream. -/
def outputFieldHeaders (resume : ℕ) : Program :=
  [.natAdd 0 75 62,.natAdd 1 74 62,.natConst 8 2,.natMul 8 8 60,
    .natConst 79 100,.natAdd 8 8 79,.jump resume]

/-- Copy the completed field-output bank to its public low addresses. -/
def outputFieldCode (entry resume : ℕ) : Program :=
  outputFieldHead ++ copyBankCode (entry+6) ++ outputFieldHeaders resume

theorem outputFieldCode_length (entry resume : ℕ) : (outputFieldCode entry resume).length=21 := rfl

private theorem output_headers_exact {F : Type*} [Ring F] (code : Program)
    (m : State F) (e resume N fieldCount natCount : ℕ)
    (mp : m.pc=e+14) (ml : m.status=.running)
    (m60 : m.naturals 60=N) (m62 : m.naturals 62=0)
    (m74 : m.naturals 74=fieldCount) (m75 : m.naturals 75=natCount)
    (get : ∀ j<7, code[e+14+j]?=(outputFieldHeaders resume)[j]?) :
    let z := (step code)^[7] m
    z.pc=resume ∧ z.status=.running ∧ z.naturals 0=natCount ∧
      z.naturals 1=fieldCount ∧ z.naturals 8=factorNatBase N ∧
      z.fields=m.fields ∧ z.fieldOps=m.fieldOps ∧ z.fieldSpace=m.fieldSpace ∧
      (∀ j≥100, z.naturals j=m.naturals j) := by
  have n0 : code[e+14]?=some (.natAdd 0 75 62) := get 0 (by decide)
  have n1 : code[e+15]?=some (.natAdd 1 74 62) := get 1 (by decide)
  have n2 : code[e+16]?=some (.natConst 8 2) := get 2 (by decide)
  have n3 : code[e+17]?=some (.natMul 8 8 60) := get 3 (by decide)
  have n4 : code[e+18]?=some (.natConst 79 100) := get 4 (by decide)
  have n5 : code[e+19]?=some (.natAdd 8 8 79) := get 5 (by decide)
  have n6 : code[e+20]?=some (.jump resume) := get 6 (by decide)
  have address : 2*N+100=factorNatBase N := by unfold factorNatBase;omega
  simp [Function.iterate_succ_apply,step,nextNat,mp,ml,m60,m62,m74,m75,
    n0,n1,n2,n3,n4,n5,n6,Nat.add_assoc,address]
  intro j high
  have no (i : ℕ) (small : i<100) : j≠i := by omega
  simp only [Function.update_of_ne (no 8 (by decide)),Function.update_of_ne (no 79 (by decide)),
    Function.update_of_ne (no 1 (by decide)),Function.update_of_ne (no 0 (by decide))]

section
attribute [local irreducible] ANTLocal.Computation.FieldRAM.run ANTLocal.Computation.FieldRAM.step

set_option maxHeartbeats 700000 in
/-- Actual final field-copy execution with retained natural metadata. -/
theorem outputField_correct {F : Type*} [Ring F] (code : Program) (input : Input F)
    (t e resume N fieldCount natCount : ℕ) (fits : fieldCount≤factorFieldBase N)
    (getHead : ∀ j<6, code[e+j]?=outputFieldHead[j]?)
    (getCopy : ∀ j<8, code[e+6+j]?=(copyBankCode (e+6))[j]?)
    (getHeaders : ∀ j<7, code[e+14+j]?=(outputFieldHeaders resume)[j]?)
    (pc : (run code input t).pc=e) (live : (run code input t).status=.running)
    (r60 : (run code input t).naturals 60=N) (r62 : (run code input t).naturals 62=0)
    (r74 : (run code input t).naturals 74=fieldCount)
    (r75 : (run code input t).naturals 75=natCount) :
    let s := run code input t
    let z := run code input (t+16+6*fieldCount)
    z.pc=resume ∧ z.status=.running ∧
      z.naturals 0=natCount ∧ z.naturals 1=fieldCount ∧ z.naturals 8=factorNatBase N ∧
      (∀ j≥100, z.naturals j=s.naturals j) ∧
      (∀ j<fieldCount, z.fields j=s.fields (factorFieldBase N+j)) ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace≤max s.fieldSpace (factorFieldBase N+fieldCount) := by
  have h0 : code[e]?=some (.natConst 49 11) := by
    simpa [outputFieldHead] using getHead 0 (by decide)
  have h1 : code[e+1]?=some (.natMul 49 49 60) := getHead 1 (by decide)
  have h2 : code[e+2]?=some (.natConst 79 10) := getHead 2 (by decide)
  have h3 : code[e+3]?=some (.natAdd 49 49 79) := getHead 3 (by decide)
  have h4 : code[e+4]?=some (.natConst 50 0) := getHead 4 (by decide)
  have h5 : code[e+5]?=some (.natAdd 51 74 62) := getHead 5 (by decide)
  let s := run code input t
  let a := run code input (t+6)
  have head : a.pc=e+6 ∧ a.status=.running ∧
      a.naturals 49=factorFieldBase N ∧ a.naturals 50=0 ∧ a.naturals 51=fieldCount ∧
      a.fields=s.fields ∧ a.fieldOps=s.fieldOps ∧ a.fieldSpace=s.fieldSpace ∧
      ∀ j, j≠49 → j≠79 → j≠50 → j≠51 → a.naturals j=s.naturals j := by
    simp [a,run,step,nextNat,pc,live,h0,h1,h2,h3,h4,h5,r60,r62,r74,
      factorFieldBase,Nat.add_assoc,s]
    intro j j49 j79 j50 j51
    simp only [Function.update_of_ne j49,Function.update_of_ne j79,
      Function.update_of_ne j50,Function.update_of_ne j51]
  obtain ⟨ap,al,a49,a50,a51,af,ac,asp,ar⟩ := head
  obtain ⟨midPc,midLive,midCharge,midRoom,midN,midCopy,_⟩ := copyBank_correct getCopy
    (t+6) (factorFieldBase N) 0 fieldCount (Or.inr (by simpa using fits)) ap al a49 a50 a51
  let mtime := t+6+2+6*fieldCount+1
  let m := run code input mtime
  have mp : m.pc=e+14 := midPc
  have ml : m.status=.running := midLive
  have nr (j : ℕ) (j49 : j≠49) (j50 : j≠50) (j51 : j≠51) (j54 : j≠54) (j55 : j≠55) (j79 : j≠79) :
      m.naturals j=s.naturals j :=
    (midN j j49 j50 j51 j54 j55).trans (ar j j49 j79 j50 j51)
  have m60 := (nr 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r60
  have m62 := (nr 62 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r62
  have m74 := (nr 74 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r74
  have m75 := (nr 75 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r75
  let z := run code input (mtime+7)
  have sequence : z = (step code)^[7] m := append_run_after code input mtime 7
  have after := output_headers_exact code m e resume N fieldCount natCount mp ml
    m60 m62 m74 m75 getHeaders
  rw [←sequence] at after
  obtain ⟨zp,zl,z0,z1,z3,zf,zc,zs,zr⟩ := after
  have timeline : t+16+6*fieldCount=mtime+7 := by dsimp [mtime];omega
  dsimp only
  rw [timeline]
  refine ⟨zp,zl,z0,z1,z3,?_,?_,zc.trans (midCharge.trans ac),?_⟩
  · intro j high
    exact (zr j high).trans (nr j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  · intro j hj
    change z.fields j=s.fields (factorFieldBase N+j)
    rw [zf]
    exact (by simpa [m,mtime] using midCopy j hj : m.fields j=a.fields (factorFieldBase N+j)).trans
      (congrFun af _)
  · change z.fieldSpace ≤ max s.fieldSpace (factorFieldBase N+fieldCount)
    rw [zs]
    exact midRoom.trans (by rw [asp, Nat.zero_add, max_eq_left (Nat.le_add_left _ _)])

end
end ANTLocal.Ch20.DdfMachine
end


@[expose] public section
namespace ANTLocal.Ch20.DdfMachine

open ANTLocal.Computation.FieldRAM

/-- Materialize the high metadata bank into the machine's standard natural
output range. High output registers are copied first so no loop register is
overwritten until it is no longer needed. -/
def serializationTape (entry : ℕ) : Program :=
  [.natConst 2 7, .natConst 3 1, .natConst 7 2,
   .branchNatLt 2 0 (entry+4) (entry+10), .natAdd 4 8 2,
   .natAdd 5 2 7, .natLoad 6 4, .natStore 5 6, .natAdd 2 2 3, .jump (entry+3),
   .natConst 7 0, .natAdd 7 8 7, .natLoad 2 7,
   .natConst 7 1, .natAdd 7 8 7, .natLoad 3 7,
   .natConst 7 2, .natAdd 7 8 7, .natLoad 4 7,
   .natConst 7 3, .natAdd 7 8 7, .natLoad 5 7,
   .natConst 7 4, .natAdd 7 8 7, .natLoad 6 7,
   .natConst 7 6, .natAdd 8 8 7, .natConst 7 1, .natSub 7 8 7,
   .natLoad 7 7, .natLoad 8 8, .halt]

def serializationFuel (count : ℕ) : ℕ := 26+7*(count-7)

private structure SerialReady {F : Type*} (s : State F)
    (entry count fieldLen metaBase i : ℕ) : Prop where
  pc : s.pc=entry+3
  running : s.status=.running
  count : s.naturals 0=count
  fieldLen : s.naturals 1=fieldLen
  counter : s.naturals 2=i
  one : s.naturals 3=1
  two : s.naturals 7=2
  metaBase : s.naturals 8=metaBase

variable {F : Type*} [Field F] {code : Program} {input : Input F}
variable {time entry count fieldLen metaBase i : ℕ}

private theorem serial_start
    (fetch : ∀ j<32, code[entry+j]?=(serializationTape entry)[j]?)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (c : (run code input time).naturals 0=count) (f : (run code input time).naturals 1=fieldLen)
    (m : (run code input time).naturals 8=metaBase) :
    let s := run code input time
    let z := run code input (time+3)
    SerialReady z entry count fieldLen metaBase 7 ∧ z.fields=s.fields ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace ∧
      (∀ j, 9 ≤ j → z.naturals j=s.naturals j) := by
  have f0 : code[entry]?=some (.natConst 2 7) := by
    have h : code[entry+0]?=some (.natConst 2 7) := fetch 0 (by decide)
    rwa [Nat.add_zero] at h
  have f1 : code[entry+1]?=some (.natConst 3 1) := fetch 1 (by decide)
  have f2 : code[entry+2]?=some (.natConst 7 2) := fetch 2 (by decide)
  simp only [run]
  simp [step,pc,live,f0,f1,f2,nextNat,Nat.add_assoc]
  refine ⟨⟨rfl,rfl,by simp [c],by simp [f],by simp,by simp,by simp,by simp [m]⟩,?_⟩
  intro j hj
  simp [Function.update_of_ne (show j ≠ 2 by omega),
    Function.update_of_ne (show j ≠ 3 by omega),Function.update_of_ne (show j ≠ 7 by omega)]

set_option maxHeartbeats 1200000 in
private theorem serial_cycle
    (fetch : ∀ j<32, code[entry+j]?=(serializationTape entry)[j]?)
    (h : SerialReady (run code input time) entry count fieldLen metaBase i)
    (first : 7 ≤ i) (more : i<count) :
    let s := run code input time
    let z := run code input (time+7)
    SerialReady z entry count fieldLen metaBase (i+1) ∧ z.fields=s.fields ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace ∧
      z.naturals (i+2)=s.naturals (metaBase+i) ∧
      (∀ j, 9 ≤ j → j ≠ i+2 → z.naturals j=s.naturals j) := by
  have f3 : code[entry+3]?=some (.branchNatLt 2 0 (entry+4) (entry+10)) := fetch 3 (by decide)
  have f4 : code[entry+4]?=some (.natAdd 4 8 2) := fetch 4 (by decide)
  have f5 : code[entry+5]?=some (.natAdd 5 2 7) := fetch 5 (by decide)
  have f6 : code[entry+6]?=some (.natLoad 6 4) := fetch 6 (by decide)
  have f7 : code[entry+7]?=some (.natStore 5 6) := fetch 7 (by decide)
  have f8 : code[entry+8]?=some (.natAdd 2 2 3) := fetch 8 (by decide)
  have f9 : code[entry+9]?=some (.jump (entry+3)) := fetch 9 (by decide)
  let s := run code input time
  let t := run code input (time+4)
  have head : t.pc=entry+7 ∧ t.status=.running ∧ t.fields=s.fields ∧
      t.fieldOps=s.fieldOps ∧ t.fieldSpace=s.fieldSpace ∧ t.naturals=
        Function.update (Function.update (Function.update s.naturals 4 (metaBase+i)) 5 (i+2))
          6 (Function.update (Function.update s.naturals 4 (metaBase+i)) 5 (i+2) (metaBase+i)) := by
    simp only [t,s,run]
    simp [step,h.pc,h.running,h.counter,h.count,h.two,h.metaBase,more,f3,f4,f5,f6,nextNat,Nat.add_assoc]
  obtain ⟨tp,tl,tf,to',ts,tn⟩ := head
  have highMeta : metaBase+i ≠ 4 ∧ metaBase+i ≠ 5 := by omega
  rw [Function.update_of_ne highMeta.2,Function.update_of_ne highMeta.1] at tn
  have split : time+7=time+4+3 := by omega
  have tstep : run code input (time+7)=step code (step code (step code t)) := by
    rw [split]; rfl
  dsimp only
  rw [tstep]
  simp [step,tp,tl,tf,to',ts,tn,f7,f8,f9,nextNat,Nat.add_assoc,s,
    Function.update_of_ne (show 2 ≠ i+2 by omega),Function.update_of_ne (show 3 ≠ i+2 by omega),
    Function.update_of_ne (show i+2 ≠ 2 by omega),h.counter,h.one]
  refine ⟨⟨rfl,rfl,?_,?_,by simp,?_,?_,?_⟩,?_⟩
  · simp [h.count,Function.update_of_ne (show 0 ≠ i+2 by omega)]
  · simp [h.fieldLen,Function.update_of_ne (show 1 ≠ i+2 by omega)]
  · simp [h.one,Function.update_of_ne (show 3 ≠ i+2 by omega)]
  · simp [h.two,Function.update_of_ne (show 7 ≠ i+2 by omega)]
  · simp [h.metaBase,Function.update_of_ne (show 8 ≠ i+2 by omega)]
  · intro j hj apart
    simp [Function.update_of_ne apart,Function.update_of_ne (show j ≠ 2 by omega),
      Function.update_of_ne (show j ≠ 4 by omega),Function.update_of_ne (show j ≠ 5 by omega),
      Function.update_of_ne (show j ≠ 6 by omega)]


private structure SerialBulk {F : Type*} (s z : State F)
    (entry count fieldLen metaBase k : ℕ) : Prop where
  ready : SerialReady z entry count fieldLen metaBase (7+k)
  fields : z.fields=s.fields
  ops : z.fieldOps=s.fieldOps
  space : z.fieldSpace=s.fieldSpace
  done : ∀ i, 7 ≤ i → i<7+k → z.naturals (i+2)=s.naturals (metaBase+i)
  saved : ∀ i, metaBase ≤ i → z.naturals i=s.naturals i

private theorem serial_bulk
    (fetch : ∀ j<32, code[entry+j]?=(serializationTape entry)[j]?)
    (ready : SerialReady (run code input time) entry count fieldLen metaBase 7)
    (sep : count+2 ≤ metaBase) (high : 9 ≤ metaBase) (k : ℕ) (fit : k ≤ count-7) :
    SerialBulk (run code input time) (run code input (time+7*k)) entry count fieldLen metaBase k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact ⟨ready,rfl,rfl,rfl,fun i hi lo ↦ False.elim (by omega),fun _ _ ↦ rfl⟩
  | succ k ih =>
    let t := time+7*k
    have prior := ih (by omega)
    have more : 7+k<count := by omega
    obtain ⟨next,field,op,sp,set,frame⟩ :=
      serial_cycle (time:=t) fetch prior.ready (by omega) more
    rw [show time+7*(k+1)=t+7 by dsimp [t]; omega]
    refine ⟨next,field.trans prior.fields,op.trans prior.ops,sp.trans prior.space,?_,?_⟩
    · intro i hi it
      by_cases eq : i=7+k
      · subst i
        exact set.trans (prior.saved _ (by omega))
      · exact (frame _ (by omega) (by omega)).trans (prior.done _ hi (by omega))
    · intro i hi
      exact (frame _ (by omega) (by omega)).trans (prior.saved _ hi)

private theorem serial_leave
    (fetch : ∀ j<32, code[entry+j]?=(serializationTape entry)[j]?)
    (ready : SerialReady (run code input time) entry count fieldLen metaBase i)
    (done : count ≤ i) :
    run code input (time+1) = {run code input time with pc := entry+10} := by
  have f3 : code[entry+3]?=some (.branchNatLt 2 0 (entry+4) (entry+10)) := fetch 3 (by decide)
  simp [run,step,ready.running,ready.pc,ready.counter,ready.count,f3,not_lt.mpr done]

/-- Produce the high part of the output in physical natural memory, preserving
the supplied source metadata and the complete field state. -/
theorem serialization_bulk_correct
    (fetch : ∀ j<32, code[entry+j]?=(serializationTape entry)[j]?)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (c : (run code input time).naturals 0=count) (f : (run code input time).naturals 1=fieldLen)
    (m : (run code input time).naturals 8=metaBase) (sep : count+2 ≤ metaBase) (high : 9 ≤ metaBase) :
    let s := run code input time
    let z := run code input (time+(4+7*(count-7)))
    z.pc=entry+10 ∧ z.status=.running ∧ z.naturals 0=count ∧ z.naturals 1=fieldLen ∧
      z.naturals 8=metaBase ∧ (∀ i,7 ≤ i → i<count → z.naturals (i+2)=s.naturals (metaBase+i)) ∧
      (∀ i,metaBase ≤ i → z.naturals i=s.naturals i) ∧
      z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  obtain ⟨ready,fields,ops,space,nat⟩ := serial_start fetch pc live c f m
  have bulk := serial_bulk (time:=time+3) fetch ready sep high (count-7) le_rfl
  have stop := serial_leave fetch bulk.ready (by omega)
  dsimp only
  rw [show time+(4+7*(count-7))=time+3+7*(count-7)+1 by omega,stop]
  refine ⟨rfl,bulk.ready.running,bulk.ready.count,bulk.ready.fieldLen,bulk.ready.metaBase,?_,?_,
    bulk.fields.trans fields,bulk.ops.trans ops,bulk.space.trans space⟩
  · intro i hi ic
    exact (bulk.done i hi (by omega)).trans (nat _ (by omega))
  · intro i hi
    exact (bulk.saved i hi).trans (nat _ (by omega))


private theorem slot_fetch (entry k : ℕ) (h : k<5) :
    (serializationTape entry)[10+3*k]?=some (.natConst 7 k) ∧
    (serializationTape entry)[10+3*k+1]?=some (.natAdd 7 8 7) ∧
    (serializationTape entry)[10+3*k+2]?=some (.natLoad (k+2) 7) := by
  interval_cases k <;> exact ⟨rfl,rfl,rfl⟩

private theorem serial_slot
    (fetch : ∀ j<32, code[entry+j]?=(serializationTape entry)[j]?)
    (k : ℕ) (h : k<5)
    (pc : (run code input time).pc=entry+(10+3*k)) (live : (run code input time).status=.running)
    (base : (run code input time).naturals 8=metaBase) (high : 9 ≤ metaBase) :
    let s := run code input time
    let z := run code input (time+3)
    z.pc=entry+(10+3*(k+1)) ∧ z.status=.running ∧ z.fields=s.fields ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace ∧
      z.naturals (k+2)=s.naturals (metaBase+k) ∧
      (∀ i, i ≠ k+2 → i ≠ 7 → z.naturals i=s.naturals i) := by
  obtain ⟨n1,n2,n3⟩ := slot_fetch entry k h
  have f1 : code[entry+(10+3*k)]?=some (.natConst 7 k) := (fetch _ (by omega)).trans n1
  have f2 : code[entry+(10+3*k+1)]?=some (.natAdd 7 8 7) := (fetch _ (by omega)).trans n2
  have f3 : code[entry+(10+3*k+2)]?=some (.natLoad (k+2) 7) := (fetch _ (by omega)).trans n3
  have f2' : code[entry+(10+(3*k+1))]?=some (.natAdd 7 8 7) := by
    simpa only [Nat.add_assoc] using f2
  have f3' : code[entry+(10+(3*k+2))]?=some (.natLoad (k+2) 7) := by
    simpa only [Nat.add_assoc] using f3
  simp only [run]
  simp [step,pc,live,f1,f2',f3',nextNat,Nat.add_assoc,base,
    Function.update_of_ne (show metaBase+k ≠ 7 by omega)]
  refine ⟨by omega,?_⟩
  intro i hi hj
  simp [Function.update_of_ne hi,Function.update_of_ne hj]

private structure FirstFive {F : Type*} (s z : State F) (entry metaBase k : ℕ) : Prop where
  pc : z.pc=entry+(10+3*k)
  live : z.status=.running
  fields : z.fields=s.fields
  ops : z.fieldOps=s.fieldOps
  space : z.fieldSpace=s.fieldSpace
  zeroReg : z.naturals 0=s.naturals 0
  oneReg : z.naturals 1=s.naturals 1
  base : z.naturals 8=metaBase
  bank : ∀ i, 9 ≤ i → z.naturals i=s.naturals i
  done : ∀ i<k, z.naturals (i+2)=s.naturals (metaBase+i)

private theorem firstFive
    (fetch : ∀ j<32, code[entry+j]?=(serializationTape entry)[j]?)
    (pc : (run code input time).pc=entry+10) (live : (run code input time).status=.running)
    (base : (run code input time).naturals 8=metaBase) (high : 9 ≤ metaBase)
    (k : ℕ) (bound : k ≤ 5) :
    FirstFive (run code input time) (run code input (time+3*k)) entry metaBase k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact ⟨pc,live,rfl,rfl,rfl,rfl,rfl,base,fun _ _ ↦ rfl,
      fun i hi ↦ False.elim (by omega)⟩
  | succ k ih =>
    let t := time+3*k
    have old := ih (by omega)
    obtain ⟨next,active,fields,ops,space,value,frame⟩ :=
      serial_slot (time:=t) fetch k (by omega) old.pc old.live old.base high
    rw [show time+3*(k+1)=t+3 by dsimp [t];omega]
    refine ⟨next,active,fields.trans old.fields,ops.trans old.ops,space.trans old.space,
      (frame _ (by omega) (by omega)).trans old.zeroReg,
      (frame _ (by omega) (by omega)).trans old.oneReg,
      (frame _ (by omega) (by omega)).trans old.base,
      fun i hi ↦ (frame i (by omega) (by omega)).trans (old.bank i hi),?_⟩
    intro i hi
    by_cases eq : i=k
    · subst i
      exact value.trans (old.bank _ (by omega))
    · exact (frame _ (by omega) (by omega)).trans (old.done _ (by omega))

set_option maxHeartbeats 1300000 in
private theorem lastSlots
    (fetch : ∀ j<32, code[entry+j]?=(serializationTape entry)[j]?)
    (pc : (run code input time).pc=entry+25) (live : (run code input time).status=.running)
    (base : (run code input time).naturals 8=metaBase) (high : 9 ≤ metaBase)
    (length : (run code input time).naturals 1=fieldLen) :
    let s := run code input time
    let z := run code input (time+7)
    z.status=.done ∧ z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace=max s.fieldSpace fieldLen ∧
      z.naturals 7=s.naturals (metaBase+5) ∧
      z.naturals 8=s.naturals (metaBase+6) ∧
      (∀ i, i ≠ 7 → i ≠ 8 → z.naturals i=s.naturals i) := by
  have f25 : code[entry+25]?=some (.natConst 7 6) := fetch 25 (by decide)
  have f26 : code[entry+26]?=some (.natAdd 8 8 7) := fetch 26 (by decide)
  have f27 : code[entry+27]?=some (.natConst 7 1) := fetch 27 (by decide)
  have f28 : code[entry+28]?=some (.natSub 7 8 7) := fetch 28 (by decide)
  have f29 : code[entry+29]?=some (.natLoad 7 7) := fetch 29 (by decide)
  have f30 : code[entry+30]?=some (.natLoad 8 8) := fetch 30 (by decide)
  have f31 : code[entry+31]?=some (.halt) := fetch 31 (by decide)
  simp only [run]
  simp [step,pc,live,base,length,f25,f26,f27,f28,f29,f30,f31,nextNat,Nat.add_assoc,
    show metaBase+6-1=metaBase+5 by omega,
    Function.update_of_ne (show metaBase+5 ≠ 7 by omega),Function.update_of_ne (show metaBase+5 ≠ 8 by omega),
    Function.update_of_ne (show metaBase+6 ≠ 7 by omega),Function.update_of_ne (show metaBase+6 ≠ 8 by omega)]
  intro i h7 h8
  simp [Function.update_of_ne h7,Function.update_of_ne h8]

private theorem serial_attach {F : Type*} {s b u z : State F}
    {entry count fieldLen metaBase : ℕ}
    (ec : b.naturals 0=count) (ef : b.naturals 1=fieldLen)
    (copied : ∀ i, 7 ≤ i → i<count → b.naturals (i+2)=s.naturals (metaBase+i))
    (saved : ∀ i, metaBase ≤ i → b.naturals i=s.naturals i)
    (pf : b.fields=s.fields) (po : b.fieldOps=s.fieldOps) (ps : b.fieldSpace=s.fieldSpace)
    (five : FirstFive b u entry metaBase 5)
    (done : z.status=.done) (fields : z.fields=u.fields) (ops : z.fieldOps=u.fieldOps)
    (space : z.fieldSpace=max u.fieldSpace fieldLen)
    (seven : z.naturals 7=u.naturals (metaBase+5)) (eight : z.naturals 8=u.naturals (metaBase+6))
    (frame : ∀ i, i ≠ 7 → i ≠ 8 → z.naturals i=u.naturals i) (high : 9 ≤ metaBase) :
    z.status=.done ∧ z.naturals 0=count ∧ z.naturals 1=fieldLen ∧
      (∀ i<count, z.naturals (i+2)=s.naturals (metaBase+i)) ∧
      z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=max s.fieldSpace fieldLen := by
  refine ⟨done,(frame 0 (by decide) (by decide)).trans (five.zeroReg.trans ec),
    (frame 1 (by decide) (by decide)).trans (five.oneReg.trans ef),?_,
    fields.trans (five.fields.trans pf),ops.trans (five.ops.trans po),
    space.trans (congrArg (fun n : ℕ ↦ max n fieldLen) (five.space.trans ps))⟩
  intro i hi
  by_cases under : i<5
  · exact (frame _ (by omega) (by omega)).trans
      ((five.done _ under).trans (saved _ (by omega)))
  by_cases j : i=5
  · subst i
    exact seven.trans ((five.bank _ (by omega)).trans (saved _ (by omega)))
  by_cases j : i=6
  · subst i
    exact eight.trans ((five.bank _ (by omega)).trans (saved _ (by omega)))
  · exact (frame _ (by omega) (by omega)).trans
      ((five.bank _ (by omega)).trans (copied _ (by omega) hi))

section
attribute [local irreducible] ANTLocal.Computation.FieldRAM.run

set_option maxHeartbeats 850000 in
/-- Serialize an arbitrary natural metadata word into the machine's output
registers and halt. The entire field word stays in place. -/
theorem serialization_correct
    (fetch : ∀ j<32, code[entry+j]?=(serializationTape entry)[j]?)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (c : (run code input time).naturals 0=count) (f : (run code input time).naturals 1=fieldLen)
    (m : (run code input time).naturals 8=metaBase) (sep : count+2 ≤ metaBase) (high : 9 ≤ metaBase) :
    let s := run code input time
    let z := run code input (time+serializationFuel count)
    z.status=.done ∧ z.naturals 0=count ∧ z.naturals 1=fieldLen ∧
      (∀ i<count, z.naturals (i+2)=s.naturals (metaBase+i)) ∧
      z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=max s.fieldSpace fieldLen := by
  let b := time+(4+7*(count-7))
  obtain ⟨ep,el,ec,ef,em,copied,saved,pf,po,ps⟩ := serialization_bulk_correct fetch pc live c f m sep high
  have five := firstFive (time:=b) fetch ep el em high 5 le_rfl
  have fp := five.pc
  change (run code input (b+15)).pc=entry+25 at fp
  have length : (run code input (b+15)).naturals 1=fieldLen := five.oneReg.trans ef
  obtain ⟨done,fields,ops,space,seven,eight,frame⟩ :=
    lastSlots (time:=b+15) fetch fp five.live five.base high length
  have full := serial_attach ec ef copied saved pf po ps five done fields ops space seven eight frame high
  have clock : time+serializationFuel count=b+15+7 := by simp [serializationFuel,b];omega
  dsimp only
  exact clock.symm ▸ full

end

end ANTLocal.Ch20.DdfMachine
end


@[expose] public section
namespace ANTLocal.Ch20.DdfMachine

open Polynomial ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.FrobeniusMachine.IPTInput

section
attribute [local irreducible] ANTLocal.Computation.FieldRAM.run

/-- Read the two retained streams into the standard output record and halt.
Copying and publishing the headers use no charged field operations. -/
theorem StoredFactors.serialize_correct {F : Type*} [Field F]
    (code : Program) (input : Input F) (time entry resume N : ℕ)
    (L : List (F[X] × ℕ))
    (stored : StoredFactors (run code input time) N L)
    (fieldFits : (factorFields L).length ≤ factorFieldBase N)
    (metadataFits : (factorNaturals L).length+2 ≤ factorNatBase N)
    (getHead : ∀ j<6, code[entry+j]?=outputFieldHead[j]?)
    (getCopy : ∀ j<8, code[entry+6+j]?=(copyBankCode (entry+6))[j]?)
    (getHeaders : ∀ j<7, code[entry+14+j]?=(outputFieldHeaders resume)[j]?)
    (getNatural : ∀ j<32, code[resume+j]?=(serializationTape resume)[j]?)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (r60 : (run code input time).naturals 60=N)
    (r62 : (run code input time).naturals 62=0) :
    let s := run code input time
    let fLen := (factorFields L).length
    let nLen := (factorNaturals L).length
    let z := run code input (time+16+6*fLen+serializationFuel nLen)
    z.status=.done ∧ factorizationOutput (readOutput z) L ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace≤max s.fieldSpace (factorFieldBase N+fLen) := by
  let fLen := (factorFields L).length
  let nLen := (factorNaturals L).length
  let midTime := time+16+6*fLen
  let s := run code input time
  let mid := run code input midTime
  let z := run code input (midTime+serializationFuel nLen)
  obtain ⟨p,h,n,f,b,metadata,coefficients,charge,room⟩ :=
    outputField_correct code input time entry resume N fLen nLen fieldFits
      getHead getCopy getHeaders pc live r60 r62 stored.fieldCount stored.naturalCount
  have high : 100 ≤ factorNatBase N := by unfold factorNatBase; omega
  obtain ⟨finished,nHeader,fHeader,nCopied,fSame,zCharge,zRoom⟩ :=
    serialization_correct (code := code) (input := input) (time := midTime) (entry := resume)
      (count := nLen) (fieldLen := fLen) (metaBase := factorNatBase N)
      getNatural p h n f b metadataFits (by omega)
  have nValues (i : ℕ) (hi : i<nLen) : z.naturals (i+2)=s.naturals (factorNatBase N+i) := by
    exact (nCopied i hi).trans (metadata (factorNatBase N+i) (by omega))
  have fValues (i : ℕ) (hi : i<fLen) : z.fields i=s.fields (factorFieldBase N+i) :=
    (congrFun fSame i).trans (coefficients i hi)
  have finalRoom : z.fieldSpace ≤ max s.fieldSpace (factorFieldBase N+fLen) := by
    change z.fieldSpace=max mid.fieldSpace fLen at zRoom
    rw [zRoom]
    exact max_le room ((Nat.le_add_left _ _).trans (le_max_right _ _))
  exact ⟨finished,stored.readout nHeader fHeader nValues fValues,zCharge.trans charge,finalRoom⟩

end
end ANTLocal.Ch20.DdfMachine
end


@[expose] public section
namespace ANTLocal.Ch20.DdfMachine

open Polynomial EdFComplexity ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.FrobeniusMachine.IPTInput ANTLocal.Ch20.DistinctDegree

/-- Skip the append for a unit residual. Otherwise the low bank holds
one final factor, whose degree determines its width and output tag. -/
def finishFactorHead (entry appendEntry serializeEntry : ℕ) : Program :=
  [.branchNatEq 61 62 serializeEntry (entry+1),
   .natAdd 76 61 63,.natAdd 77 61 62,.jump appendEntry]

private def finishHeadFuel (degree : ℕ) : ℕ := if degree=0 then 1 else 4

private theorem finish_factor_head {F : Type*} [Ring F] (code : Program) (input : Input F)
    (time entry appendEntry serializeEntry degree : ℕ)
    (get : ∀ j<4, code[entry+j]?=(finishFactorHead entry appendEntry serializeEntry)[j]?)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (r61 : (run code input time).naturals 61=degree)
    (r62 : (run code input time).naturals 62=0) (r63 : (run code input time).naturals 63=1) :
    let s := run code input time
    let z := run code input (time+finishHeadFuel degree)
    z.pc=(if degree=0 then serializeEntry else appendEntry) ∧ z.status=.running ∧
      z.fields=s.fields ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace ∧
      (∀ j, j≠76 → j≠77 → z.naturals j=s.naturals j) ∧
      (degree ≠ 0 → z.naturals 76=degree+1 ∧ z.naturals 77=degree) := by
  have a : code[entry]?=some (.branchNatEq 61 62 serializeEntry (entry+1)) := by
    simpa [finishFactorHead] using get 0 (by decide)
  have b : code[entry+1]?=some (.natAdd 76 61 63) := get 1 (by decide)
  have c : code[entry+2]?=some (.natAdd 77 61 62) := get 2 (by decide)
  have d : code[entry+3]?=some (.jump appendEntry) := get 3 (by decide)
  by_cases hz : degree=0
  · simp [finishHeadFuel,hz,run,step,pc,live,a,r61,r62]
  · simp [finishHeadFuel,hz,run,step,pc,live,a,b,c,d,nextNat,r61,r62,r63,Nat.add_assoc]
    intro j h76 h77
    simp only [Function.update_of_ne h76,Function.update_of_ne h77]

private theorem factor_natural_length {F : Type*} [Semiring F] (L : List (F[X] × ℕ)) :
    (factorNaturals L).length=2*L.length := by
  induction L with
  | nil => rfl
  | cons a xs ih =>
    simp only [factorNaturals,List.map_cons,List.flatten_cons,List.length_append,
      List.length_cons,List.length_nil]
    change 2+(factorNaturals xs).length=2*(xs.length+1)
    rw [ih]
    omega

private theorem monic_eq_one_at_zero {F : Type*} [Field F] {f : F[X]} (hm : f.Monic)
    (degree : f.natDegree=0) : f=1 := by
  have lead : f.coeff 0=1 := by
    change f.coeff f.natDegree=1 at hm
    simpa only [degree] using hm
  rw [eq_C_of_natDegree_eq_zero degree,lead,C_1]

section
attribute [local irreducible] ANTLocal.Computation.FieldRAM.run

/-- On the source stop criterion, append the residual only if it is nonunit,
publish both physical output streams, and halt without additional charged
field operations. -/
theorem StoredFactors.finish_sweep {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (code : Program) (input : Input F) (time entry appendEntry serializeEntry naturalEntry : ℕ)
    (f : F[X]) (nonzero : f≠0) (S : DdfState F) (valid : SweepLaw f S)
    (stop : ¬ sweepGuard S)
    (stored : StoredFactors (run code input time) f.natDegree S.L)
    (getHead : ∀ j<4, code[entry+j]?=(finishFactorHead entry appendEntry serializeEntry)[j]?)
    (getAppend : ∀ j<27, code[appendEntry+j]?=(appendFactorCode appendEntry serializeEntry)[j]?)
    (getFieldHead : ∀ j<6, code[serializeEntry+j]?=outputFieldHead[j]?)
    (getFieldCopy : ∀ j<8, code[serializeEntry+6+j]?=(copyBankCode (serializeEntry+6))[j]?)
    (getFieldHeaders : ∀ j<7, code[serializeEntry+14+j]?=(outputFieldHeaders naturalEntry)[j]?)
    (getNatural : ∀ j<32, code[naturalEntry+j]?=(serializationTape naturalEntry)[j]?)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (r60 : (run code input time).naturals 60=f.natDegree)
    (r61 : (run code input time).naturals 61=S.f.natDegree)
    (r62 : (run code input time).naturals 62=0) (r63 : (run code input time).naturals 63=1)
    (low : ∀ j≤S.f.natDegree, (run code input time).fields j=S.f.coeff j) :
    ∃ fuel,
      let s := run code input time
      let z := run code input (time+fuel)
      z.status=.done ∧ factorizationOutput (readOutput z) (sweepOutput S) ∧
        z.fieldOps=s.fieldOps ∧
        z.fieldSpace≤max s.fieldSpace (factorFieldBase f.natDegree+2*f.natDegree) := by
  let N := f.natDegree
  let d := S.f.natDegree
  let L := sweepOutput S
  let fLen := (factorFields L).length
  let nLen := (factorNaturals L).length
  let cap := factorFieldBase N+2*N
  let outFuel := 16+6*fLen+serializationFuel nLen
  let headTime := time+finishHeadFuel d
  let b := run code input headTime
  let s := run code input time
  have complete : distinctDegreeDecomposition f L := (sweep_finish valid stop).2.1
  obtain ⟨lenBound,fieldsBound⟩ := decomposition_buffer_bound complete
  have fBound : fLen ≤ 2*N := fieldsBound
  have ffits : fLen ≤ factorFieldBase N := by unfold factorFieldBase; omega
  have nfits : nLen+2 ≤ factorNatBase N := by
    have h : nLen=2*L.length := factor_natural_length L
    change L.length≤N at lenBound
    unfold factorNatBase
    omega
  have endRoom : factorFieldBase N+fLen≤cap := Nat.add_le_add_left fBound _
  have emit (t : ℕ) (r : StoredFactors (run code input t) N L)
      (p : (run code input t).pc=serializeEntry) (h : (run code input t).status=.running)
      (degree : (run code input t).naturals 60=N) (zero : (run code input t).naturals 62=0) :
      let z := run code input (t+outFuel)
      z.status=.done ∧ factorizationOutput (readOutput z) L ∧
        z.fieldOps=(run code input t).fieldOps ∧
        z.fieldSpace≤max (run code input t).fieldSpace (factorFieldBase N+fLen) := by
    have clock : t+outFuel=t+16+6*fLen+serializationFuel nLen := by dsimp only [outFuel]; omega
    dsimp only
    rw [clock]
    exact r.serialize_correct code input t serializeEntry naturalEntry N L ffits nfits
      getFieldHead getFieldCopy getFieldHeaders getNatural p h degree zero
  obtain ⟨bp,bl,bf,bo,bs,bn,bt⟩ := finish_factor_head code input time entry appendEntry serializeEntry d
    getHead pc live r61 r62 r63
  have b60 : b.naturals 60=N := (bn 60 (by decide) (by decide)).trans r60
  have b62 : b.naturals 62=0 := (bn 62 (by decide) (by decide)).trans r62
  have b63 : b.naturals 63=1 := (bn 63 (by decide) (by decide)).trans r63
  have bStored : StoredFactors b N S.L := by
    apply stored.transport (bn 74 (by decide) (by decide)) (bn 75 (by decide) (by decide))
    · intro j _
      exact congrFun bf j
    · intro j hj
      change factorNatBase N≤j at hj
      have high : 100≤factorNatBase N := by unfold factorNatBase; omega
      exact bn j (by omega) (by omega)
  by_cases h0 : d=0
  · have one : S.f=1 := monic_eq_one_at_zero valid.monic h0
    have st : StoredFactors b N L := by simpa only [L,sweepOutput,if_pos one] using bStored
    have target : b.pc=serializeEntry := by simpa only [if_pos h0] using bp
    obtain ⟨done,encode,charge,room⟩ := emit headTime st target bl b60 b62
    refine ⟨finishHeadFuel d+outFuel,?_⟩
    have clock : time+(finishHeadFuel d+outFuel)=headTime+outFuel := by dsimp only [headTime]; omega
    rw [clock]
    refine ⟨done,encode,charge.trans bo,room.trans (max_le ?_ ?_)⟩
    · rw [show b.fieldSpace=s.fieldSpace from bs]
      exact le_max_left _ _
    · exact endRoom.trans (le_max_right _ _)
  · have notOne : S.f≠1 := by
      intro one
      exact h0 (by simp only [d,one,natDegree_one])
    obtain ⟨b76,b77⟩ := bt h0
    have dest : b.pc=appendEntry := by simpa only [if_neg h0] using bp
    have w : d+1≤N+1 := Nat.succ_le_succ (valid.residual_degree_le nonzero)
    let oldF := (factorFields S.L).length
    let oldN := (factorNaturals S.L).length
    let nextTime := headTime+22+6*(d+1)
    let next := run code input nextTime
    have a : AppendFactorResult b next serializeEntry N oldF oldN (d+1) d :=
      appendFactor_correct code input headTime appendEntry serializeEntry N oldF oldN (d+1) d
        w getAppend dest bl b60 b62 b63 bStored.fieldCount bStored.naturalCount b76 b77
    have nextStored : StoredFactors next N L := by
      have kept : ∀ j<d+1, b.fields j=S.f.coeff j := by
        intro j hj
        exact (congrFun bf j).trans (low j (by omega))
      simpa only [L,sweepOutput,if_neg notOne,d] using a.stores bStored kept
    have a60 : next.naturals 60=N := (a.outerRegisters 60 (by decide) (by decide)).trans b60
    have a62 : next.naturals 62=0 := (a.outerRegisters 62 (by decide) (by decide)).trans b62
    have length : fLen=oldF+(d+1) := by
      simp [fLen,L,sweepOutput,notOne,d,oldF,factorFields,List.map_append,List.flatten_append,
        polynomialCoefficients]
    have boundA : next.fieldSpace≤max s.fieldSpace cap := by
      apply a.space.trans
      refine max_le ?_ ?_
      · rw [show b.fieldSpace=s.fieldSpace from bs]
        exact le_max_left _ _
      · rw [Nat.add_assoc,← length]
        exact endRoom.trans (le_max_right _ _)
    obtain ⟨done,encode,charge,room⟩ := emit nextTime nextStored a.pc a.live a60 a62
    refine ⟨finishHeadFuel d+22+6*(d+1)+outFuel,?_⟩
    have clock : time+(finishHeadFuel d+22+6*(d+1)+outFuel)=nextTime+outFuel := by
      dsimp only [nextTime,headTime]
      omega
    rw [clock]
    exact ⟨done,encode,charge.trans (a.charge.trans bo),
      room.trans (max_le boundA (endRoom.trans (le_max_right _ _)))⟩

end
end ANTLocal.Ch20.DdfMachine
end


@[expose] public section
namespace ANTLocal.Ch20.DistinctDegree

open Polynomial ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.DdfMachine ANTLocal.Ch20.Proposal.RIP

/-- Lay out exact division without modifying the normalized factor, saved
modulus, or the caller's degree and loop registers. -/
def exactQuotientSetup : List Assignment :=
  [.const 13 1, .sub 8 0 13,
   .const 9 3, .const 12 11, .mul 12 12 61, .add 12 12 9,
   .const 9 2, .const 10 10, .mul 10 10 61, .add 10 10 9,
   .add 11 61 13, .const 9 0]

def exactQuotientTape (entry ret : ℕ) : Program :=
  controlTape exactQuotientSetup ++ Quotient.quotientCode (entry+12) ret

def exactQuotientFuel (d e : ℕ) : ℕ :=
  12+Quotient.quotientFuel e (d+1)

private def naturalEffect (m : ℕ → ℕ) : Assignment → ℕ → ℕ
  | .const d n => Function.update m d n
  | .add d a b => Function.update m d (m a + m b)
  | .sub d a b => Function.update m d (m a - m b)
  | .mul d a b => Function.update m d (m a * m b)

private theorem controls_naturals {F : Type*} (s : State F) (xs : List Assignment) :
    (afterControls s xs).naturals = xs.foldl naturalEffect s.naturals := by
  induction xs generalizing s with
  | nil => rfl
  | cons a rest ih =>
    change (afterControls (Assignment.apply s a) rest).naturals =
      rest.foldl naturalEffect (naturalEffect s.naturals a)
    rw [ih]
    cases a <;> rfl

set_option maxHeartbeats 1000000 in
private theorem exactSetup_layout {F : Type*} (s : State F) (d e : ℕ)
    (degree : s.naturals 61=d) (width : s.naturals 0=e+1) :
    let z := afterControls s exactQuotientSetup
    Quotient.Registers z e 0 (10*d+2) (d+1) (11*d+3) ∧
      ∀ j, 14 ≤ j → z.naturals j=s.naturals j := by
  dsimp only
  constructor
  · constructor <;> simp [controls_naturals,exactQuotientSetup,naturalEffect,degree,width]
  · intro i hi
    simp [controls_naturals,exactQuotientSetup,naturalEffect,
      Function.update_of_ne (show i≠8 by omega),Function.update_of_ne (show i≠9 by omega),
      Function.update_of_ne (show i≠10 by omega),Function.update_of_ne (show i≠11 by omega),
      Function.update_of_ne (show i≠12 by omega),Function.update_of_ne (show i≠13 by omega)]

private theorem exactTape_setup_get {code : Program} {entry ret : ℕ}
    (fetch : ∀ j<30, code[entry+j]?=(exactQuotientTape entry ret)[j]?) :
    ∀ i<exactQuotientSetup.length, code[entry+i]?=(controlTape exactQuotientSetup)[i]? := by
  intro i hi
  have setupLen : exactQuotientSetup.length=12 := rfl
  have leftLen : (controlTape exactQuotientSetup).length=12 := rfl
  rw [setupLen] at hi
  exact (fetch i (by omega)).trans (List.getElem?_append_left (by omega))

private theorem exactTape_div_get {code : Program} {entry ret : ℕ}
    (fetch : ∀ j<30, code[entry+j]?=(exactQuotientTape entry ret)[j]?) :
    ∀ i<18, code[(entry+12)+i]?=(Quotient.quotientCode (entry+12) ret)[i]? := by
  intro i hi
  have leftLen : (controlTape exactQuotientSetup).length=12 := rfl
  have atI := fetch (12+i) (by omega)
  rw [exactQuotientTape,List.getElem?_append_right (by omega),leftLen,Nat.add_sub_cancel_left] at atI
  simpa only [Nat.add_assoc] using atI

private structure ExactSetupState {F : Type*} (s z : State F) (entry d e : ℕ) : Prop where
  pc : z.pc=entry+12
  live : z.status=.running
  regs : Quotient.Registers z e 0 (10*d+2) (d+1) (11*d+3)
  naturals : ∀ j, 14 ≤ j → z.naturals j=s.naturals j
  fields : z.fields=s.fields
  ops : z.fieldOps=s.fieldOps
  space : z.fieldSpace=s.fieldSpace

private theorem exactSetup_on_run {F : Type*} [Field F] [Fintype F]
    (code : Program) (input : Input F) (time entry ret d e : ℕ)
    (fetch : ∀ j<30, code[entry+j]?=(exactQuotientTape entry ret)[j]?)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (degree : (run code input time).naturals 61=d) (width : (run code input time).naturals 0=e+1) :
    ExactSetupState (run code input time) (run code input (time+12)) entry d e := by
  have setupLen : exactQuotientSetup.length=12 := rfl
  have ran : run code input (time+12)=afterControls (run code input time) exactQuotientSetup := by
    simpa only [setupLen] using controls_on_run code input time entry exactQuotientSetup
      (exactTape_setup_get fetch) pc live
  rw [ran]
  obtain ⟨hp,hr,hf,ho,hs⟩ := afterControls_frame (run code input time) exactQuotientSetup
  obtain ⟨regs,nats⟩ := exactSetup_layout (run code input time) d e degree width
  exact ⟨by rw [hp,setupLen,pc],hr.trans live,regs,nats,hf,ho,hs⟩

/-- The actual quotient of the saved modulus lies immediately above its
zero remainder. The normalized factor stays in the first bank and the old
Frobenius residue is untouched wherever it was available. -/
structure DividedDdfOutcome {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (s z r t : State F) (ret d : ℕ) (g v : F[X]) : Prop where
  pc : t.pc=ret
  running : t.status=.running
  degree : t.naturals 8=(gcd g (v-X)).natDegree
  scratch : t.naturals 12=11*d+3
  factor : ∀ i<d+1, t.fields i=(gcd g (v-X)).coeff i
  quotient : ∀ i<d+1-(gcd g (v-X)).natDegree,
    t.fields (10*d+2+((gcd g (v-X)).natDegree+i))=(g /ₘ gcd g (v-X)).coeff i
  zero : ∀ i<(gcd g (v-X)).natDegree, t.fields (10*d+2+i)=0
  residue : 3≤d → ∀ i<d, t.fields (3*d+1+i)=v.coeff i
  fields : ∀ i, i≠11*d+3 → (i<10*d+2 ∨ 11*d+3 ≤ i) → t.fields i=r.fields i
  naturals : ∀ j, 14 ≤ j → t.naturals j=r.naturals j
  highRegisters : ∀ j, 60 ≤ j → t.naturals j=s.naturals j
  fieldOps : let e := (gcd g (v-X)).natDegree
    t.fieldOps=z.fieldOps+z.naturals 0+2*e*(d+1-e)
  fieldSpace : t.fieldSpace ≤ max s.fieldSpace (11*d+4)

private theorem attach_exactQuotient
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {s z r u t : State F} {entry ret d : ℕ} {g v : F[X]}
    (outcome : NormalizedDdfOutcome s z r entry d g v)
    (setup : ExactSetupState r u (entry+248) d (gcd g (v-X)).natDegree)
    (result : Quotient.Outcome u t ret (gcd g (v-X)).natDegree 0 (10*d+2) (d+1) (11*d+3)
      (max s.fieldSpace (11*d+4)) g (gcd g (v-X))) :
    DividedDdfOutcome s z r t ret d g v := by
  have range : 10*d+2+(d+1)=11*d+3 := by omega
  have frame (x : ℕ) (away : x≠11*d+3) (outside : x<10*d+2 ∨ 11*d+3 ≤ x) :
      t.fields x=r.fields x :=
    (result.fields x away (by rwa [range])).trans (congrFun setup.fields x)
  have natFrame (j : ℕ) (hi : 14 ≤ j) : t.naturals j=r.naturals j :=
    (result.naturals j (by omega)).trans (setup.naturals j hi)
  refine ⟨result.pc,result.live,(result.naturals 8 le_rfl).trans setup.regs.degree,
    (result.naturals 12 (by decide)).trans setup.regs.scratch,?_,result.quotient,
    result.exact_remainder outcome.factorMonic (gcd_dvd_left _ _),?_,frame,natFrame,
    fun j hi ↦ (natFrame j (by omega)).trans (outcome.highRegisters j hi),?_,result.fieldSpace⟩
  · intro i hi
    exact (frame i (by omega) (Or.inl (by omega))).trans (outcome.coefficients i hi)
  · intro hd i hi
    exact (frame _ (by omega) (Or.inl (by omega))).trans (outcome.residue hd i hi)
  · let charge := 2*(gcd g (v-X)).natDegree*(d+1-(gcd g (v-X)).natDegree)
    change t.fieldOps=z.fieldOps+z.naturals 0+charge
    exact result.fieldOps.trans ((congrArg (fun n : ℕ ↦ n+charge) setup.ops).trans
      (congrArg (fun n : ℕ ↦ n+charge) outcome.fieldOps))

section
attribute [local irreducible] ANTLocal.Computation.FieldRAM.run

set_option maxHeartbeats 520000 in
/-- Execute the register setup and exact packed monic division on the same
tape and memory as the preceding normalized DDF gcd. -/
theorem NormalizedDdfOutcome.exactQuotient_correct
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (code : Program) (input : Input F)
    {s z : State F} {time entry ret d : ℕ} {g v : F[X]}
    (outcome : NormalizedDdfOutcome s z (run code input time) entry d g v)
    (hg : g.Monic) (dg : g.natDegree=d)
    (degreeReg : (run code input time).naturals 61=d)
    (fetch : ∀ j<30, code[(entry+248)+j]?=(exactQuotientTape (entry+248) ret)[j]?) :
    let e := (gcd g (v-X)).natDegree
    DividedDdfOutcome s z (run code input time)
      (run code input (time+exactQuotientFuel d e)) ret d g v := by
  let h := gcd g (v-X)
  let e := h.natDegree
  let cap := max s.fieldSpace (11*d+4)
  let r := run code input time
  let u := run code input (time+12)
  have div : h∣g := gcd_dvd_left _ _
  have ed : e≤d := (natDegree_le_of_dvd div hg.ne_zero).trans_eq dg
  have setup := exactSetup_on_run code input time (entry+248) ret d e fetch
    outcome.pc outcome.running degreeReg outcome.width
  have room : u.fieldSpace≤cap :=
    setup.space.le.trans (outcome.room.trans (max_le_max (le_refl _) (by omega)))
  have range : 10*d+2+(d+1)=11*d+3 := by omega
  have limits : Quotient.Limits e 0 (10*d+2) (d+1) (11*d+3) cap :=
    ⟨by omega,range.le.trans ((by omega : 11*d+3≤11*d+4).trans (le_max_right _ _)),
      by simpa [cap, Nat.add_assoc] using (le_max_right s.fieldSpace (11*d+4)),
      Or.inr (by omega),Or.inr range.le⟩
  have fit : g.degree < ((d+1 : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hg.ne_zero,dg]
    exact Nat.cast_lt.mpr (Nat.lt_succ_self d)
  have flat : u.fields=r.fields := setup.fields
  have aMem (i : ℕ) (hi : i<d+1) : u.fields (10*d+2+i)=g.coeff i := by
    have keep : u.fields (10*d+2+i)=r.fields (10*d+2+i) := congrFun flat (10*d+2+i)
    exact keep.trans (outcome.modulus i hi)
  have bMem (i : ℕ) (hi : i<e) : u.fields (0+i)=h.coeff i := by
    have keep : u.fields i=r.fields i := congrFun flat i
    simpa only [Nat.zero_add] using keep.trans (outcome.coefficients i
      (hi.trans_le (ed.trans (Nat.le_succ d))))
  have result := Quotient.division_correct (time:=time+12) g h outcome.factorMonic rfl fit
    (ed.trans (Nat.le_succ d)) (exactTape_div_get fetch) setup.regs limits setup.pc setup.live room aMem bMem
  have full := attach_exactQuotient outcome setup result
  simpa only [exactQuotientFuel,Nat.add_assoc] using full

end

end ANTLocal.Ch20.DistinctDegree
end


@[expose] public section
namespace ANTLocal.Ch20.DdfMachine

open Polynomial ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.FrobeniusMachine ANTLocal.Ch20.DistinctDegree.Quotient
open ANTLocal.Ch20.Proposal.RIP

def quotientCopyControls : List Assignment :=
  [.const 67 0, .add 68 66 62, .add 69 65 63]

def residueDivideControls : List Assignment :=
  [.add 8 65 62,.const 9 0,.add 10 70 62,.add 11 61 62]

def residueCopyControls : List Assignment :=
  [.add 67 65 63,.add 68 70 62,.add 69 65 62]

/-- Move the new modulus into the multiplier bank, reduce the last Frobenius
residue in its original bank, and set the binary core up to run again. -/
def rebaseMovesCode (entry : ℕ) : Program :=
  controlTape quotientCopyControls ++ bufferTape (entry+3) true ++
  controlTape residueDivideControls ++ quotientCode (entry+13) (entry+31) ++
  controlTape residueCopyControls ++ bufferTape (entry+34) true

def rebaseMovesFuel (d t : ℕ) : ℕ :=
  3+(6*(t+1)+1)+4+quotientFuel t d+3+(6*t+1)

theorem rebaseMovesCode_length (entry : ℕ) : (rebaseMovesCode entry).length = 40 := rfl

structure RebaseInput {F : Type*} [Field F] (s : State F) (entry d t q Q : ℕ)
    (r v : F[X]) : Prop where
  pc : s.pc=entry
  live : s.status=.running
  zero : s.naturals 62=0
  one : s.naturals 63=1
  card : s.naturals 64=q
  oldWidth : s.naturals 61=d
  newWidth : s.naturals 65=t
  quotBase : s.naturals 66=Q
  residueBase : s.naturals 70=3*d+1
  scratch : s.naturals 12=11*d+3
  start : 10*d+2 ≤ Q
  ending : Q+t+1 ≤ 11*d+3
  quotient : ∀ i < t+1, s.fields (Q+i)=r.coeff i
  residue : ∀ i < d, s.fields (3*d+1+i)=v.coeff i

structure RebaseMovesResult {F : Type*} [Field F] (s z : State F) (entry d t q : ℕ)
    (r v : F[X]) : Prop where
  pc : z.pc=entry+40
  live : z.status=.running
  modulus : ∀ i<t+1, z.fields i = r.coeff i
  base : ∀ i<t, z.fields (t+1+i) = (v %ₘ r).coeff i
  residueDegree : (v %ₘ r).natDegree < t
  ops : z.fieldOps=s.fieldOps+2*t*(d-t)
  space : z.fieldSpace ≤ max s.fieldSpace (11*d+4)
  highFields : ∀ i, 11*d+4 ≤ i → z.fields i=s.fields i
  highRegs : ∀ i, 60 ≤ i → i ≠ 67 → i ≠ 68 → i ≠ 69 → z.naturals i=s.naturals i

private theorem dz {F : Type*} [Field F] (v : F[X]) (d : ℕ) (hd : v.natDegree < d) :
    v.degree < (d : WithBot ℕ) := by
  by_cases hz : v=0
  · simp [hz]
  · rw [degree_eq_natDegree hz]
    exact_mod_cast hd

-- The physical runs are kept at symbolic clocks so the interpreter is never
-- unfolded across either variable-width buffer or division block.
attribute [local irreducible] run

set_option maxHeartbeats 850000 in
theorem rebaseMoves_correct {F : Type*} [Field F] [Fintype F] (code : Program) (input : Input F)
    (time entry d t q Q : ℕ) (r v : F[X]) (ht : 0 < t) (le : t ≤ d) (hq : 0 < q)
    (mr : r.Monic) (dr : r.natDegree=t) (dv : v.natDegree < d)
    (fetch : ∀ i < 40, code[entry+i]?=(rebaseMovesCode entry)[i]?)
    (ready : RebaseInput (run code input time) entry d t q Q r v) :
    RebaseMovesResult (run code input time) (run code input (time+rebaseMovesFuel d t)) entry d t q r v := by
  let s := run code input time
  let A := controlTape quotientCopyControls
  let B := bufferTape (entry+3) true
  let C := controlTape residueDivideControls
  let D := quotientCode (entry+13) (entry+31)
  let E := controlTape residueCopyControls
  let H := bufferTape (entry+34) true
  have all : ∀ i < (A++B++C++D++E++H).length,
      code[entry+i]?=(A++B++C++D++E++H)[i]? := by
    have shape : A++B++C++D++E++H=rebaseMovesCode entry := rfl
    simpa only [shape,rebaseMovesCode_length] using fetch
  let c := time+3
  let m := c+(6*(t+1)+1)
  let b := m+4
  let x := b+quotientFuel t d
  let y := x+3
  let p := y+(6*t+1)
  let cap := max s.fieldSpace (11*d+4)
  have ca : ∀ i < quotientCopyControls.length, code[entry+i]?=(controlTape quotientCopyControls)[i]? := by
    intro i hi
    have h := ddf_fetch code [] A (B++C++D++E++H) entry
      (by simpa only [List.nil_append,List.append_assoc] using all) i hi
    simpa only [List.length_nil,Nat.add_zero,A] using h
  have c₀ : (run code input c) = afterControls s quotientCopyControls := by
    simpa only [show quotientCopyControls.length=3 from rfl] using
      controls_on_run code input time entry quotientCopyControls ca ready.pc ready.live
  obtain ⟨cpc,clive,cf,co,cs⟩ := afterControls_frame s quotientCopyControls
  have ck (i : ℕ) (h₀ : i ≠ 67) (h₁ : i ≠ 68) (h₂ : i ≠ 69) : (run code input c).naturals i=s.naturals i := by
    simp [c₀,afterControls,quotientCopyControls,Assignment.apply,nextNat,
      Function.update_of_ne h₀,Function.update_of_ne h₁,Function.update_of_ne h₂]
  have cr : BufferEntry (run code input c) (entry+3) 0 Q (t+1) := by
    refine ⟨c₀ ▸ cpc.trans (by rw [show s.pc=entry from ready.pc];rfl), c₀ ▸ clive.trans ready.live,
      ?_,?_,?_, (ck 62 (by decide) (by decide) (by decide)).trans ready.zero,
      (ck 63 (by decide) (by decide) (by decide)).trans ready.one⟩ <;>
      simp [c₀,s,afterControls,quotientCopyControls,Assignment.apply,nextNat,ready.zero,ready.one,
        ready.quotBase,ready.newWidth]
  have cb : ∀ i < 6, code[(entry+3)+i]?=(bufferTape (entry+3) true)[i]? := fun i hi =>
    ddf_fetch code A B (C++D++E++H) entry (by simpa only [List.append_assoc] using all) i hi
  have bm : BufferResult (run code input c) (run code input m) (entry+3) 0 Q (t+1) true :=
    buffer_on_run code input c (entry+3) 0 Q (t+1) true cb cr
      (fun _ => Or.inl (by have := ready.start; omega))
  have mpc : (run code input m).pc=entry+9 := by simpa [Nat.add_assoc] using bm.pc
  have ms : (run code input m).fieldSpace ≤ cap := by
    apply bm.room.trans
    rw [c₀,cs,if_pos rfl,Nat.zero_add]
    refine max_le (le_max_left _ _) (max_le ?_ ?_) <;>
      apply le_trans _ (le_max_right s.fieldSpace (11*d+4)) <;>
      have := ready.ending <;> omega
  have mk (i : ℕ) (h₀ : i ≠ 67) (h₁ : i ≠ 68) (h₂ : i ≠ 69) : (run code input m).naturals i=s.naturals i :=
    (bm.registers i h₀ h₁ h₂).trans (ck i h₀ h₁ h₂)
  have mmod (i : ℕ) (hi : i < t+1) : (run code input m).fields i=r.coeff i := by
    have eq : (run code input m).fields i = (run code input c).fields (Q+i) := by
      simpa using bm.output i hi
    exact eq.trans ((congrFun ((congrArg State.fields c₀).trans cf) (Q+i)).trans (ready.quotient i hi))
  have mfr (i : ℕ) (hi : t+1 ≤ i) : (run code input m).fields i=s.fields i := by
    rw [bm.frame i (Or.inr (by omega)),c₀,cf]
  have cc : ∀ i < residueDivideControls.length, code[(entry+9)+i]?=(controlTape residueDivideControls)[i]? := fun i hi =>
    ddf_fetch code (A++B) C (D++E++H) entry (by simpa only [List.append_assoc] using all) i hi
  let u := run code input m
  have b₀ : (run code input b) = afterControls u residueDivideControls := by
    simpa only [show residueDivideControls.length=4 from rfl] using
      controls_on_run code input m (entry+9) residueDivideControls cc mpc bm.live
  obtain ⟨bpc,blive,bf,bo,bs⟩ := afterControls_frame u residueDivideControls
  have bp : (run code input b).pc=entry+13 := by rw [b₀,bpc,show u.pc=entry+9 from mpc];rfl
  have bR : (run code input b).status=.running := by rw [b₀,blive]; exact bm.live
  have bK (i : ℕ) (lo : 13 ≤ i) (h₀ : i ≠ 67) (h₁ : i ≠ 68) (h₂ : i ≠ 69) : (run code input b).naturals i=s.naturals i := by
    rw [b₀]
    have fact : u.naturals i=s.naturals i := mk i h₀ h₁ h₂
    simpa [afterControls,residueDivideControls,Assignment.apply,nextNat,
      Function.update_of_ne (by omega : i ≠ 8),Function.update_of_ne (by omega : i ≠ 9),
      Function.update_of_ne (by omega : i ≠ 10),Function.update_of_ne (by omega : i ≠ 11)]
      using fact
  have bRegs : Registers (run code input b) t 0 (3*d+1) d (11*d+3) := by
    have n62 : u.naturals 62=0 := (mk 62 (by decide) (by decide) (by decide)).trans ready.zero
    have n65 : u.naturals 65=t := (mk 65 (by decide) (by decide) (by decide)).trans ready.newWidth
    have n70 : u.naturals 70=3*d+1 := (mk 70 (by decide) (by decide) (by decide)).trans ready.residueBase
    have n61 : u.naturals 61=d := (mk 61 (by decide) (by decide) (by decide)).trans ready.oldWidth
    have n12 : u.naturals 12=11*d+3 := (mk 12 (by decide) (by decide) (by decide)).trans ready.scratch
    constructor <;> simp [b₀,afterControls,residueDivideControls,Assignment.apply,nextNat,n62,n65,n70,n61,n12]
  have lim : Limits t 0 (3*d+1) d (11*d+3) cap := by
    refine ⟨by omega,?_,le_max_right _ _,Or.inr (by omega),Or.inr (by omega)⟩
    exact (show (3*d+1)+d ≤ 11*d+4 by omega).trans (le_max_right _ _)
  have cd : ∀ i < 18, code[(entry+13)+i]?=(quotientCode (entry+13) (entry+31))[i]? := fun i hi =>
    ddf_fetch code (A++B++C) D (E++H) entry (by simpa only [List.append_assoc] using all) i hi
  have divi : Outcome (run code input b) (run code input x) (entry+31) t 0 (3*d+1) d (11*d+3) cap v r := by
    apply division_correct v r mr dr (dz v d dv) le cd bRegs lim bp bR
    · rw [b₀,bs]
      exact ms
    · intro i hi
      rw [b₀,bf,mfr _ (by omega)]
      exact ready.residue i hi
    · intro i hi
      rw [b₀,bf,Nat.zero_add]
      exact mmod i (by omega)
  have xk (i : ℕ) (lo : 13 ≤ i) (h₀ : i ≠ 67) (h₁ : i ≠ 68) (h₂ : i ≠ 69) : (run code input x).naturals i=s.naturals i :=
    (divi.naturals i (by omega)).trans (bK i lo h₀ h₁ h₂)
  let xS := run code input x
  have n62 : xS.naturals 62=0 := (xk 62 (by decide) (by decide) (by decide) (by decide)).trans ready.zero
  have n63 : xS.naturals 63=1 := (xk 63 (by decide) (by decide) (by decide) (by decide)).trans ready.one
  have n65 : xS.naturals 65=t := (xk 65 (by decide) (by decide) (by decide) (by decide)).trans ready.newWidth
  have n70 : xS.naturals 70=3*d+1 := (xk 70 (by decide) (by decide) (by decide) (by decide)).trans ready.residueBase
  have ce : ∀ i < residueCopyControls.length, code[(entry+31)+i]?=(controlTape residueCopyControls)[i]? := fun i hi =>
    ddf_fetch code (A++B++C++D) E (H) entry (by simpa only [List.append_assoc] using all) i hi
  have y₀ : (run code input y) = afterControls xS residueCopyControls := by
    simpa only [show residueCopyControls.length=3 from rfl] using
      controls_on_run code input x (entry+31) residueCopyControls ce divi.pc divi.live
  obtain ⟨ypc,ylive,yf,yo,ys⟩ := afterControls_frame xS residueCopyControls
  have yk (i : ℕ) (h₀ : i ≠ 67) (h₁ : i ≠ 68) (h₂ : i ≠ 69) : (run code input y).naturals i=xS.naturals i := by
    simp [y₀,afterControls,residueCopyControls,Assignment.apply,nextNat,
      Function.update_of_ne h₀,Function.update_of_ne h₁,Function.update_of_ne h₂]
  have yr : BufferEntry (run code input y) (entry+34) (t+1) (3*d+1) t := by
    refine ⟨y₀ ▸ ypc.trans (by rw [show xS.pc=entry+31 from divi.pc];rfl),y₀ ▸ ylive.trans divi.live,
      ?_,?_,?_,(yk 62 (by decide) (by decide) (by decide)).trans n62,
      (yk 63 (by decide) (by decide) (by decide)).trans n63⟩ <;>
      simp [y₀,afterControls,residueCopyControls,Assignment.apply,nextNat,n62,n63,n65,n70]
  have ch : ∀ i < 6, code[(entry+34)+i]?=(bufferTape (entry+34) true)[i]? := fun i hi =>
    ddf_fetch code (A++B++C++D++E) H [] entry (by simpa only [List.append_nil] using all) i hi
  have copy : BufferResult (run code input y) (run code input p) (entry+34) (t+1) (3*d+1) t true :=
    buffer_on_run code input y (entry+34) (t+1) (3*d+1) t true ch yr (fun _ => Or.inl (by omega))
  have pSpace : (run code input p).fieldSpace ≤ cap := by
    apply copy.room.trans
    rw [y₀,ys,if_pos rfl]
    refine max_le divi.fieldSpace (max_le ?_ ?_) <;>
      exact (show _ ≤ 11*d+4 by omega).trans (le_max_right _ _)
  have pk (i : ℕ) (lo : 13 ≤ i) (h₀ : i ≠ 67) (h₁ : i ≠ 68) (h₂ : i ≠ 69) : (run code input p).naturals i=s.naturals i :=
    (copy.registers i h₀ h₁ h₂).trans ((yk i h₀ h₁ h₂).trans (xk i lo h₀ h₁ h₂))
  have pp : (run code input p).pc=entry+40 := by simpa [Nat.add_assoc] using copy.pc
  have pm (i : ℕ) (hi : i < t+1) : (run code input p).fields i=r.coeff i := by
    rw [copy.frame i (Or.inl hi),y₀,yf,divi.fields i (by omega) (Or.inl (by omega)),b₀,bf]
    exact mmod i hi
  have pb (i : ℕ) (hi : i < t) : (run code input p).fields (t+1+i)=(v %ₘ r).coeff i := by
    rw [copy.output i hi,if_pos rfl,y₀,yf]
    exact divi.remainder i hi
  have timeEq : time+rebaseMovesFuel d t=p := by
    simp only [rebaseMovesFuel,p,y,x,b,m,c,Nat.add_assoc]
  rw [timeEq]
  have small : (v %ₘ r).natDegree < t := by
    rw [← dr]
    apply natDegree_modByMonic_lt _ mr
    intro eq
    rw [eq,natDegree_one] at dr
    omega
  refine ⟨pp,copy.live,pm,pb,small,?_,pSpace,?_,?_⟩
  · have cOps : (run code input c).fieldOps=s.fieldOps := (congrArg State.fieldOps c₀).trans co
    have bOps : (run code input b).fieldOps=(run code input m).fieldOps := (congrArg State.fieldOps b₀).trans bo
    have yOps : (run code input y).fieldOps=(run code input x).fieldOps := (congrArg State.fieldOps y₀).trans yo
    have xOps : (run code input x).fieldOps=(run code input b).fieldOps+2*t*(d-t) := divi.fieldOps
    exact copy.charge.trans (yOps.trans (xOps.trans (congrArg (·+2*t*(d-t)) (bOps.trans (bm.charge.trans cOps)))))
  · intro i hi
    rw [copy.frame i (Or.inr (by omega)),y₀,yf,
      divi.fields i (by omega) (Or.inr (by omega)),b₀,bf]
    exact mfr i (by omega)
  · intro i hi a b c
    exact pk i (by omega) a b c

/-- The rewritten residue represents the same Frobenius power in the
quotient even though the physical modulus and the memory layout changed. -/
theorem rebase_congruence {F : Type*} [Field F] (q k : ℕ) (g r v : F[X])
    (divides : r ∣ g) (power : AdjoinRoot.mk g v = AdjoinRoot.mk g (X ^ (q^k))) :
    AdjoinRoot.mk r (v %ₘ r) = AdjoinRoot.mk r (X ^ (q^k)) :=
  (AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub v r)).trans
    (AdjoinRoot.mk_eq_mk.mpr (divides.trans (AdjoinRoot.mk_eq_mk.mp power)))

end ANTLocal.Ch20.DdfMachine
end



@[expose] public section
namespace ANTLocal.Ch20.DdfMachine

open Polynomial ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.FrobeniusMachine ANTLocal.Ch20.FrobeniusMachine.PowerControl
open ANTLocal.Ch20.Proposal.RIP

def clearPowerControls : List Assignment :=
  [.add 67 65 65, .add 67 67 63, .const 68 0, .const 69 7, .mul 69 69 65]

def powerGeometry : List Assignment :=
  [.add 14 64 62, .add 17 65 62, .add 21 17 63, .add 22 21 17,
   .add 18 22 17, .add 23 18 17, .add 19 23 17, .add 20 17 17,
   .add 24 19 20, .add 20 24 20]

def powerIdentity : Program := [.fieldConst 22 1, .fieldConst 18 1]

/-- Re-establish the working banks and binary exponent on the new degree.
The quotient and its reduced Frobenius base already occupy the two low banks. -/
def resetPowerCode (entry : ℕ) : Program :=
  controlTape clearPowerControls ++ bufferTape (entry+5) false ++ controlTape powerGeometry ++
  powerIdentity ++ highestMaskCode (entry+23)

def resetPowerFuel (d q : ℕ) : ℕ := 5+(6*(7*d)+1)+10+2+(4+4*(Nat.size q-1)+1)

theorem resetPowerCode_length (entry : ℕ) : (resetPowerCode entry).length = 31 := rfl

/-- The exact scratch and control arrangement for re-entering binary powering. -/
structure ResetFrame {F : Type*} [Field F] (s z : State F) (entry d q : ℕ) (g u : F[X]) : Prop where
  pc : z.pc = entry+31
  live : z.status = .running
  regs : PowerRegs z d q (powerMask (Nat.size q))
  banks : PowerBanks z d g u 1
  ops : z.fieldOps = s.fieldOps
  space : z.fieldSpace ≤ max s.fieldSpace (9*d+1)
  highFields : ∀ i, 9*d+1 ≤ i → z.fields i = s.fields i
  highRegs : ∀ i, 60 ≤ i → i ≠ 67 → i ≠ 68 → i ≠ 69 → z.naturals i = s.naturals i

private theorem mask_value (q : ℕ) (hq : 0 < q) : powerMask (Nat.size q) = 2^(Nat.size q-1) := by
  cases h : Nat.size q with
  | zero => have p := Nat.size_pos.mpr hq; omega
  | succ n => simp [powerMask]

private theorem identity_run {F : Type*} [Field F] (code : Program) (input : Input F)
    (time entry d : ℕ) (hd : 0 < d)
    (fetch : ∀ i < 2, code[entry+i]?=powerIdentity[i]?)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (r22 : (run code input time).naturals 22=2*d+1)
    (r18 : (run code input time).naturals 18=3*d+1) :
    let s := run code input time
    let z := run code input (time+2)
    z.pc=entry+2 ∧ z.status=.running ∧ z.naturals=s.naturals ∧ z.fieldOps=s.fieldOps ∧
      z.fieldSpace ≤ max s.fieldSpace (9*d+1) ∧ z.fields =
        Function.update (Function.update s.fields (2*d+1) 1) (3*d+1) 1 := by
  have f0 : code[entry]?=some (.fieldConst 22 1) := by simpa [powerIdentity] using fetch 0 (by decide)
  have f1 : code[entry+1]?=some (.fieldConst 18 1) := fetch 1 (by decide)
  dsimp only
  simp only [run]
  simp [step,pc,live,f0,f1,r22,r18,nextField,touch,Nat.add_assoc,max_le_iff] <;> omega


attribute [local irreducible] run

private structure ClearFrame {F : Type*} [Field F] (s z : State F) (entry d : ℕ) : Prop where
  pc : z.pc = entry + 11
  live : z.status = .running
  ops : z.fieldOps = s.fieldOps
  space : z.fieldSpace ≤ max s.fieldSpace (9*d+1)
  outside : ∀ i, (i < 2*d+1 ∨ 9*d+1 ≤ i) → z.fields i = s.fields i
  cleared : ∀ i, 2*d+1 ≤ i → i < 9*d+1 → z.fields i = 0
  registers : ∀ i, i ≠ 67 → i ≠ 68 → i ≠ 69 → z.naturals i = s.naturals i

private theorem clear_power {F : Type*} [Field F] [Fintype F] (code : Program) (input : Input F)
    (time entry d : ℕ)
    (getC : ∀ i < clearPowerControls.length, code[entry+i]?=(controlTape clearPowerControls)[i]?)
    (getB : ∀ i < 6, code[(entry+5)+i]?=(bufferTape (entry+5) false)[i]?)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (r62 : (run code input time).naturals 62=0) (r63 : (run code input time).naturals 63=1)
    (r65 : (run code input time).naturals 65=d) :
    ClearFrame (run code input time) (run code input (time+5+(6*(7*d)+1))) entry d := by
  let s := run code input time
  let c := time+5
  have clear : run code input c = afterControls s clearPowerControls := by
    simpa only [show clearPowerControls.length=5 from rfl] using
      controls_on_run code input time entry clearPowerControls getC pc live
  have clearRegs (i : ℕ) (a : i ≠ 67) (b : i ≠ 68) (c' : i ≠ 69) : (run code input c).naturals i = s.naturals i := by
    simp [clear,afterControls,clearPowerControls,Assignment.apply,nextNat,
      Function.update_of_ne a,Function.update_of_ne b,Function.update_of_ne c']
  obtain ⟨pcC,liveC,fieldsC,opsC,spaceC⟩ := afterControls_frame s clearPowerControls
  have ready : BufferEntry (run code input c) (entry+5) (2*d+1) 0 (7*d) := by
    refine ⟨clear ▸ pcC.trans (by rw [show s.pc=entry from pc];rfl),clear ▸ liveC.trans live,
      ?_,?_,?_,(clearRegs 62 (by decide) (by decide) (by decide)).trans r62,
      (clearRegs 63 (by decide) (by decide) (by decide)).trans r63⟩ <;>
      simp [clear,s,afterControls,clearPowerControls,Assignment.apply,nextNat,r63,r65] <;> omega
  have b := buffer_on_run code input c (entry+5) (2*d+1) 0 (7*d) false getB ready
    (fun e => Bool.noConfusion e)
  refine ⟨b.pc,b.live,b.charge.trans (clear ▸ opsC),?_,?_,?_,?_⟩
  · have cause := b.room
    simpa only [clear,spaceC,if_neg Bool.false_ne_true,show 2*d+1+7*d=9*d+1 by omega] using cause
  · intro i lo
    rw [b.frame i (by omega),clear,fieldsC]
  · intro i lo hi
    have eq := b.output (i-(2*d+1)) (by omega)
    simpa only [show 2*d+1+(i-(2*d+1))=i by omega,if_neg Bool.false_ne_true] using eq
  · intro i a b' c'
    exact (b.registers i a b' c').trans (clearRegs i a b' c')

-- Separate straight-line geometry and the high-mask loop from the variable-length clearing.
set_option maxHeartbeats 550000 in
private theorem setup_power_after_clear {F : Type*} [Field F] [Fintype F] (code : Program) (input : Input F)
    (time entry d q : ℕ) (g u : F[X]) (hd : 0 < d) (hq : 0 < q)
    (getG : ∀ i < powerGeometry.length, code[entry+i]?=(controlTape powerGeometry)[i]?)
    (getI : ∀ i < 2, code[(entry+10)+i]?=powerIdentity[i]?)
    (getM : ∀ i < 8, code[(entry+12)+i]?=(highestMaskCode (entry+12))[i]?)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (r62 : (run code input time).naturals 62=0) (r63 : (run code input time).naturals 63=1)
    (r64 : (run code input time).naturals 64=q) (r65 : (run code input time).naturals 65=d)
    (modulus : ∀ i < d+1, (run code input time).fields i=g.coeff i)
    (base : ∀ i < d, (run code input time).fields (d+1+i)=u.coeff i)
    (blank : ∀ i, 2*d+1 ≤ i → i < 9*d+1 → (run code input time).fields i=0) :
    let s := run code input time
    let z := run code input (time+10+2+(4+4*(Nat.size q-1)+1))
    z.pc=entry+20 ∧ z.status=.running ∧ PowerRegs z d q (powerMask (Nat.size q)) ∧
      PowerBanks z d g u 1 ∧ z.fieldOps=s.fieldOps ∧ z.fieldSpace ≤ max s.fieldSpace (9*d+1) ∧
      (∀ i, 9*d+1 ≤ i → z.fields i=s.fields i) ∧ (∀ i, 60 ≤ i → z.naturals i=s.naturals i) := by
  let source := run code input time
  let t := time+10
  let u₀ := t+2
  have geom : run code input t = afterControls source powerGeometry := by
    simpa only [show powerGeometry.length=10 from rfl] using
      controls_on_run code input time entry powerGeometry getG pc live
  let a := run code input t
  have sr62 : source.naturals 62=0 := r62
  have sr63 : source.naturals 63=1 := r63
  have sr64 : source.naturals 64=q := r64
  have sr65 : source.naturals 65=d := r65
  have rr : a.naturals 14=q ∧ a.naturals 17=d ∧ a.naturals 18=3*d+1 ∧
      a.naturals 19=5*d+1 ∧ a.naturals 20=9*d+1 ∧ a.naturals 21=d+1 ∧
      a.naturals 22=2*d+1 ∧ a.naturals 23=4*d+1 ∧ a.naturals 24=7*d+1 := by
    rw [show a=afterControls source powerGeometry from geom]
    simp [afterControls,powerGeometry,Assignment.apply,nextNat,sr62,sr63,sr64,sr65] <;> omega
  obtain ⟨gpc,glive,gfields,gops,gspace⟩ := afterControls_frame source powerGeometry
  have gpc' : a.pc=entry+10 := by rw [show a=afterControls source powerGeometry from geom,gpc,show source.pc=entry from pc]; rfl
  have glive' : a.status=.running := by rw [show a=afterControls source powerGeometry from geom,glive]; exact live
  obtain ⟨ip,ir,inats,io,isp,ifields⟩ := identity_run code input t (entry+10) d hd getI gpc' glive'
    rr.2.2.2.2.2.2.1 rr.2.2.1
  have iexp : (run code input u₀).naturals 14=q := (congrFun inats 14).trans rr.1
  obtain ⟨mp,mm,mf⟩ := highestMask_correct (code := code) (input := input) getM q u₀ hq ip ir iexp
  let z := run code input (u₀+4+4*(Nat.size q-1)+1)
  have clock : time+10+2+(4+4*(Nat.size q-1)+1) = u₀+4+4*(Nat.size q-1)+1 := by
    simp only [u₀,t,Nat.add_assoc]
  dsimp only
  rw [clock]
  have n (i : ℕ) (a₀ : i ≠ 15) (a₁ : i ≠ 40) (a₂ : i ≠ 42) (a₃ : i ≠ 43) : z.naturals i = a.naturals i :=
    (mf.2.2.2.2 _ a₀ a₁ a₂ a₃).trans (congrFun inats i)
  have af : a.fields=source.fields := (congrArg State.fields geom).trans gfields
  have wfields : (run code input u₀).fields =
      Function.update (Function.update a.fields (2*d+1) 1) (3*d+1) 1 := ifields
  have f : z.fields = Function.update (Function.update source.fields (2*d+1) 1) (3*d+1) 1 := by
    exact mf.2.1.trans (wfields.trans (congrArg
      (fun f => Function.update (Function.update f (2*d+1) 1) (3*d+1) 1) af))
  have ao : a.fieldOps=source.fieldOps := (congrArg State.fieldOps geom).trans gops
  have wo : (run code input u₀).fieldOps=a.fieldOps := io
  have cost : z.fieldOps = source.fieldOps := mf.2.2.1.trans (wo.trans ao)
  have asp : a.fieldSpace=source.fieldSpace := (congrArg State.fieldSpace geom).trans gspace
  have wsp : (run code input u₀).fieldSpace ≤ max a.fieldSpace (9*d+1) := isp
  have space : z.fieldSpace ≤ max source.fieldSpace (9*d+1) :=
    mf.2.2.2.1.le.trans (wsp.trans (max_le_max asp.le le_rfl))
  refine ⟨by simpa [Nat.add_assoc] using mp,mf.1.trans ir,?_,?_,cost,space,?_,?_⟩
  · exact ⟨(n 14 (by decide) (by decide) (by decide) (by decide)).trans rr.1,
      mm.trans (mask_value q hq).symm,
      (n 17 (by decide) (by decide) (by decide) (by decide)).trans rr.2.1,
      (n 18 (by decide) (by decide) (by decide) (by decide)).trans rr.2.2.1,
      (n 19 (by decide) (by decide) (by decide) (by decide)).trans rr.2.2.2.1,
      (n 20 (by decide) (by decide) (by decide) (by decide)).trans rr.2.2.2.2.1,
      (n 21 (by decide) (by decide) (by decide) (by decide)).trans rr.2.2.2.2.2.1,
      (n 22 (by decide) (by decide) (by decide) (by decide)).trans rr.2.2.2.2.2.2.1,
      (n 23 (by decide) (by decide) (by decide) (by decide)).trans rr.2.2.2.2.2.2.2.1,
      (n 24 (by decide) (by decide) (by decide) (by decide)).trans rr.2.2.2.2.2.2.2.2⟩
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro i hi
      rw [f,Function.update_of_ne (by omega : i ≠ 3*d+1),Function.update_of_ne (by omega : i ≠ 2*d+1)]
      exact modulus i hi
    · intro i hi
      rw [f,Function.update_of_ne (by omega : d+1+i ≠ 3*d+1),Function.update_of_ne (by omega : d+1+i ≠ 2*d+1)]
      exact base i hi
    · intro i hi
      rw [f,Function.update_of_ne (by omega : 2*d+1+i ≠ 3*d+1)]
      by_cases zero : i=0
      · subst i; simp
      · rw [Function.update_of_ne (by omega : 2*d+1+i ≠ 2*d+1),blank _ (by omega) (by omega),coeff_one]
        simp [zero]
    · intro i hi
      rw [f]
      by_cases zero : i=0
      · subst i; simp
      · rw [Function.update_of_ne (by omega : 3*d+1+i ≠ 3*d+1),Function.update_of_ne (by omega : 3*d+1+i ≠ 2*d+1),
          blank _ (by omega) (by omega),coeff_one]
        simp [zero]
    · intro i hi
      rw [f,Function.update_of_ne (by omega : 5*d+1+i ≠ 3*d+1),Function.update_of_ne (by omega : 5*d+1+i ≠ 2*d+1),
        blank _ (by omega) (by omega)]
    · intro i hi
      rw [f,Function.update_of_ne (by omega : 7*d+1+i ≠ 3*d+1),Function.update_of_ne (by omega : 7*d+1+i ≠ 2*d+1),
        blank _ (by omega) (by omega)]
  · intro i hi
    rw [f,Function.update_of_ne (by omega : i ≠ 3*d+1),Function.update_of_ne (by omega : i ≠ 2*d+1)]
  · intro i hi
    rw [n i (by omega) (by omega) (by omega) (by omega),show a=afterControls source powerGeometry from geom]
    simp [afterControls,powerGeometry,Assignment.apply,nextNat, Function.update_of_ne (by omega : i ≠ 14),
      Function.update_of_ne (by omega : i ≠ 17),Function.update_of_ne (by omega : i ≠ 21),
      Function.update_of_ne (by omega : i ≠ 22),Function.update_of_ne (by omega : i ≠ 18),
      Function.update_of_ne (by omega : i ≠ 23),Function.update_of_ne (by omega : i ≠ 19),
      Function.update_of_ne (by omega : i ≠ 20),Function.update_of_ne (by omega : i ≠ 24)]
    rfl

-- Compose the cleared frame and the geometry proof without unfolding either loop.
set_option maxHeartbeats 550000 in
theorem resetPower_correct {F : Type*} [Field F] [Fintype F] (code : Program) (input : Input F)
    (time entry d q : ℕ) (g u : F[X]) (hd : 0 < d) (hq : 0 < q)
    (fetch : ∀ i < 31, code[entry+i]?=(resetPowerCode entry)[i]?)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (r62 : (run code input time).naturals 62=0) (r63 : (run code input time).naturals 63=1)
    (r64 : (run code input time).naturals 64=q) (r65 : (run code input time).naturals 65=d)
    (modulus : ∀ i < d+1, (run code input time).fields i=g.coeff i)
    (base : ∀ i < d, (run code input time).fields (d+1+i)=u.coeff i) :
    ResetFrame (run code input time) (run code input (time+resetPowerFuel d q)) entry d q g u := by
  let A := controlTape clearPowerControls
  let B := bufferTape (entry+5) false
  let C := controlTape powerGeometry
  let D := powerIdentity
  let E := highestMaskCode (entry+23)
  have all : ∀ i < (A++B++C++D++E).length, code[entry+i]?=(A++B++C++D++E)[i]? := by
    have shape : A++B++C++D++E=resetPowerCode entry := rfl
    simpa only [shape,resetPowerCode_length] using fetch
  have getC : ∀ i < clearPowerControls.length, code[entry+i]?=(controlTape clearPowerControls)[i]? := by
    intro i hi
    have v := ddf_fetch code [] A (B++C++D++E) entry
      (by simpa only [List.nil_append,List.append_assoc] using all) i hi
    simpa only [List.length_nil,Nat.add_zero,A] using v
  have getB : ∀ i < 6, code[(entry+5)+i]?=(bufferTape (entry+5) false)[i]? := fun i hi =>
    ddf_fetch code A B (C++D++E) entry (by simpa only [List.append_assoc] using all) i hi
  have clear := clear_power code input time entry d getC getB pc live r62 r63 r65
  let h := time+5+(6*(7*d)+1)
  have getG : ∀ i < powerGeometry.length, code[(entry+11)+i]?=(controlTape powerGeometry)[i]? := fun i hi =>
    ddf_fetch code (A++B) C (D++E) entry (by simpa only [List.append_assoc] using all) i hi
  have getI : ∀ i < 2, code[((entry+11)+10)+i]?=powerIdentity[i]? := fun i hi =>
    ddf_fetch code (A++B++C) D E entry (by simpa only [List.append_assoc] using all) i hi
  have getM : ∀ i < 8, code[((entry+11)+12)+i]?=(highestMaskCode ((entry+11)+12))[i]? := fun i hi =>
    ddf_fetch code (A++B++C++D) E [] entry
      (by simpa only [List.append_nil,List.append_assoc] using all) i hi
  have startMod (i : ℕ) (hi : i < d+1) : (run code input h).fields i=g.coeff i := by
    rw [clear.outside i (Or.inl (by omega))]
    exact modulus i hi
  have startBase (i : ℕ) (hi : i < d) : (run code input h).fields (d+1+i)=u.coeff i := by
    rw [clear.outside _ (Or.inl (by omega))]
    exact base i hi
  obtain ⟨p,l,r,b,o,sp,ff,nn⟩ := setup_power_after_clear code input h (entry+11) d q g u hd hq
    getG getI getM clear.pc clear.live
    ((clear.registers 62 (by decide) (by decide) (by decide)).trans r62)
    ((clear.registers 63 (by decide) (by decide) (by decide)).trans r63)
    ((clear.registers 64 (by decide) (by decide) (by decide)).trans r64)
    ((clear.registers 65 (by decide) (by decide) (by decide)).trans r65)
    startMod startBase clear.cleared
  have clock : time+resetPowerFuel d q = h+10+2+(4+4*(Nat.size q-1)+1) := by
    simp only [resetPowerFuel,h,Nat.add_assoc]
  rw [clock]
  exact ⟨p,l,r,b,o.trans clear.ops,sp.trans (max_le clear.space (le_max_right _ _)),
    fun i h => (ff i h).trans (clear.outside i (Or.inr h)),
    fun i hi a b c => (nn i hi).trans (clear.registers i a b c)⟩

end ANTLocal.Ch20.DdfMachine
end



@[expose] public section
namespace ANTLocal.Ch20.DdfMachine

open Polynomial ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.FrobeniusMachine

def rebaseCode (entry : ℕ) : Program :=
  rebaseMovesCode entry ++ resetPowerCode (entry+40)

def rebaseFuel (d t q : ℕ) : ℕ := rebaseMovesFuel d t + resetPowerFuel t q

theorem rebaseCode_length (entry : ℕ) : (rebaseCode entry).length = 71 := by
  simp [rebaseCode,rebaseMovesCode_length,resetPowerCode_length]

structure RebaseResult {F : Type*} [Field F] (s z : State F) (entry d t q : ℕ)
    (r v : F[X]) : Prop where
  pc : z.pc=entry+71
  live : z.status=.running
  regs : PowerRegs z t q (powerMask (Nat.size q))
  banks : PowerBanks z t r (v %ₘ r) 1
  residueDegree : (v %ₘ r).natDegree < t
  ops : z.fieldOps=s.fieldOps+2*t*(d-t)
  space : z.fieldSpace ≤ max s.fieldSpace (11*d+4)
  highFields : ∀ i, 11*d+4 ≤ i → z.fields i=s.fields i
  highRegs : ∀ i, 60 ≤ i → i ≠ 67 → i ≠ 68 → i ≠ 69 → z.naturals i=s.naturals i

/-- After exact monic division, rebuild the actual layout and exponent mask
for the next pass, using the newly reduced Frobenius value as the base. -/
theorem rebaseCode_correct {F : Type*} [Field F] [Fintype F] (code : Program) (input : Input F)
    (time entry d t q Q : ℕ) (r v : F[X]) (ht : 0 < t) (le : t ≤ d) (hq : 0 < q)
    (mr : r.Monic) (dr : r.natDegree=t) (dv : v.natDegree < d)
    (fetch : ∀ i < 71, code[entry+i]?=(rebaseCode entry)[i]?)
    (ready : RebaseInput (run code input time) entry d t q Q r v) :
    RebaseResult (run code input time) (run code input (time+rebaseFuel d t q)) entry d t q r v := by
  have getMove : ∀ i < 40, code[entry+i]?=(rebaseMovesCode entry)[i]? := by
    intro i hi
    rw [fetch i (by omega), rebaseCode, List.getElem?_append_left (by rwa [rebaseMovesCode_length])]
  have getReset : ∀ i < 31, code[(entry+40)+i]?=(resetPowerCode (entry+40))[i]? := by
    intro i hi
    rw [Nat.add_assoc, fetch (40+i) (by omega), rebaseCode,
      List.getElem?_append_right (by rw [rebaseMovesCode_length]; omega), rebaseMovesCode_length,
      Nat.add_sub_cancel_left]
  let clock := time+rebaseMovesFuel d t
  have moved := rebaseMoves_correct code input time entry d t q Q r v ht le hq mr dr dv getMove ready
  have reset := resetPower_correct code input clock (entry+40) t q r (v %ₘ r) ht hq getReset moved.pc moved.live
    ((moved.highRegs 62 (by decide) (by decide) (by decide) (by decide)).trans ready.zero)
    ((moved.highRegs 63 (by decide) (by decide) (by decide) (by decide)).trans ready.one)
    ((moved.highRegs 64 (by decide) (by decide) (by decide) (by decide)).trans ready.card)
    ((moved.highRegs 65 (by decide) (by decide) (by decide) (by decide)).trans ready.newWidth)
    moved.modulus moved.base
  have eq : time+rebaseFuel d t q=clock+resetPowerFuel t q := by simp only [rebaseFuel,clock,Nat.add_assoc]
  rw [eq]
  refine ⟨by simpa [Nat.add_assoc] using reset.pc,reset.live,reset.regs,reset.banks,moved.residueDegree,
    reset.ops.trans moved.ops,?_,?_,?_⟩
  · exact reset.space.trans (max_le moved.space ((show 9*t+1≤11*d+4 by omega).trans (le_max_right _ _)))
  · intro i hi
    exact (reset.highFields i (by omega)).trans (moved.highFields i hi)
  · intro i hi a b c
    exact (reset.highRegs i hi a b c).trans (moved.highRegs i hi a b c)

end ANTLocal.Ch20.DdfMachine
end



@[expose] public section
namespace ANTLocal.Ch20.DdfMachine

open Polynomial ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.DistinctDegree ANTLocal.Ch20.FrobeniusMachine
open ANTLocal.Ch20.FrobeniusMachine.IPTInput ANTLocal.Ch20.FrobeniusMachine.IPTOuter
open ANTLocal.Ch20.FrobeniusTestMachine ANTLocal.Ch17.LongRemainder

/-- One concrete DDF body through extraction of the monic factor and exact
quotient. The caller supplies the next continuation for recording the factor. -/
def ddfDivisionBody (entry resume : ℕ) : Program :=
  modularPowerCode entry ++ comparePackingCode (entry+147) ++ subtractPackedX ++
    compareGcdCode (entry+191) ++ normalizePackedCode (entry+239) ++ exactQuotientTape (entry+248) resume

private theorem ddfGcdTape_length (entry : ℕ) : (compareGcdCode entry).length=48 := by
  rw [compareGcdCode,List.length_map]
  rfl

theorem ddfDivisionBody_length (entry resume : ℕ) : (ddfDivisionBody entry resume).length = 278 := by
  rw [ddfDivisionBody]
  simp only [List.length_append,modularPowerCode_length,ddfGcdTape_length]
  rfl

attribute [local irreducible] run

-- Compose the three actual executions at symbolic boundary times.
set_option maxHeartbeats 1800000 in
theorem ddfDivisionBody_framed_measured {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (code : Program) (input : Input F) (time entry resume d k : ℕ) (g u : F[X])
    (fetch : ∀ j < 278, code[entry+j]?=(ddfDivisionBody entry resume)[j]?)
    (hd : 2≤d) (hg : g.Monic) (dg : g.natDegree=d) (du : u.natDegree<d) (hs : Squarefree g)
    (past : ∀ a : F[X], Irreducible a → a ∣ g → k < a.natDegree)
    (hu : AdjoinRoot.mk g u = AdjoinRoot.mk g (X ^ (Fintype.card F ^ k)))
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (degree : (run code input time).naturals 61=d)
    (regs : PowerRegs (run code input time) d (Fintype.card F) (powerMask (Nat.size (Fintype.card F))))
    (banks : PowerBanks (run code input time) d g u 1) :
    let v := advancePower (Fintype.card F) g u
    ∃ endTime packedTime normalizedTime,
      (run code input time).fieldOps+Nat.size (Fintype.card F)*(8*d*d)≤(run code input endTime).fieldOps ∧
      time ≤ endTime ∧
      DividedDdfOutcome (run code input time) (run code input packedTime) (run code input normalizedTime)
        (run code input endTime) resume d g v ∧
      (∀ i, 11*d+4 ≤ i → (run code input endTime).fields i = (run code input time).fields i) ∧
      ∀ t ≤ d, (run code input endTime).fieldOps + 2*t*(d-t) ≤
        (run code input time).fieldOps + 56*d^2*Nat.size (Fintype.card F) := by
  let A := modularPowerCode entry
  let B := comparePackingCode (entry+147)
  let C := subtractPackedX
  let D := compareGcdCode (entry+191)
  let E := normalizePackedCode (entry+239)
  let J := exactQuotientTape (entry+248) resume
  have la : A.length=147 := modularPowerCode_length _
  have lb : B.length=40 := rfl
  have lc : C.length=4 := rfl
  have ld : D.length=48 := ddfGcdTape_length _
  have le : E.length=9 := rfl
  have all : ∀ j < (A++B++C++D++E++J).length, code[entry+j]?=(A++B++C++D++E++J)[j]? := by
    have shape : A++B++C++D++E++J=ddfDivisionBody entry resume := rfl
    simpa only [shape,ddfDivisionBody_length] using fetch
  have pwr : ∀ i < 147, code[entry+i]?=A[i]? := by
    intro i hi
    have eq := ddf_fetch code [] A (B++C++D++E++J) entry
      (by simpa only [List.append_assoc,List.nil_append] using all) i hi
    simpa only [List.length_nil,Nat.add_zero] using eq
  have pkg : ∀ i < 40, code[(entry+147)+i]?=B[i]? := fun i hi =>
    ddf_fetch code A B (C++D++E++J) entry (by simpa only [List.append_assoc] using all) i hi
  have sub : ∀ i < 4, code[((entry+147)+40)+i]?=C[i]? := fun i hi =>
    ddf_fetch code (A++B) C (D++E++J) entry (by simpa only [List.append_assoc] using all) i hi
  have gcdFetch : ∀ i < 48, code[((entry+147)+44)+i]?=
      (denseGcdUnitProgram[i]?).map (comparisonRelocate ((entry+147)+44) (((entry+147)+44)+48)) := by
    intro i hi
    have eq := ddf_fetch code (A++B++C) D (E++J) entry (by simpa only [List.append_assoc] using all) i hi
    simpa only [List.length_append,la,lb,lc,D, compareGcdCode,List.getElem?_map,List.getElem?_take,if_pos hi,
      show (entry+147)+44=entry+191 by omega] using eq
  have normFetch : ∀ i < 9, code[(entry+239)+i]?=E[i]? := by
    intro i hi
    have h := ddf_fetch code (A++B++C++D) E J entry (by simpa only [List.append_assoc] using all) i (by rwa [le])
    simpa only [List.length_append,la,lb,lc,ld] using h
  have divisionFetch : ∀ i < 30, code[(entry+248)+i]?=J[i]? := by
    intro i hi
    have lj : J.length=30 := rfl
    have h := ddf_fetch code (A++B++C++D++E) J [] entry (by simpa only [List.append_nil] using all) i (by rwa [lj])
    simpa only [List.length_append,la,lb,lc,ld,le] using h
  obtain ⟨f, floor, packed, _⟩ := advanceFrobenius_packedFactor_measured code input time entry d k g u
    pwr pkg sub gcdFetch hd hg dg du hs past hu pc live regs banks
  let zTime := time+f
  let z := run code input zTime
  let nf := normalizePackedFuel (z.naturals 0)
  let normTime := zTime+nf
  have normal := packed.normalize_correct code input normFetch
  have n61 : (run code input normTime).naturals 61=d := (normal.highRegisters 61 (by decide)).trans degree
  have final := normal.exactQuotient_correct code input hg dg n61 divisionFetch
  let v := advancePower (Fintype.card F) g u
  let e := (gcd g (v-X)).natDegree
  let endTime := normTime+exactQuotientFuel d e
  have floor' : (run code input time).fieldOps+Nat.size (Fintype.card F)*(8*d*d) ≤ (run code input endTime).fieldOps :=
    floor.trans (run_charge_mono code input (show time+f≤endTime by dsimp only [endTime,normTime,zTime];omega))
  refine ⟨endTime,zTime,normTime,floor',by dsimp [endTime,normTime,zTime];omega,final,?_,?_⟩
  · intro i hi
    have eq := final.fields i (by omega) (Or.inr (by omega))
    exact eq.trans ((normal.fields i (by omega)).trans (packed.highFields i (by omega)))
  intro t ht
  have bounded : z.naturals 0≤d+1 := packed.gcdWidth ▸ packed.gcdFits
  have eD : e≤d := (natDegree_le_of_dvd (gcd_dvd_left _ _) hg.ne_zero).trans_eq dg
  have src : z.fieldOps ≤ (run code input time).fieldOps+Nat.size (Fintype.card F)*(8*d*d)+1+IPTCost.denseGcdCount (d+1) := packed.fieldOps
  have cost := final.fieldOps
  change (run code input endTime).fieldOps=z.fieldOps+z.naturals 0+2*e*(d+1-e) at cost
  rw [cost]
  have fin := ddf_round_budget d (Fintype.card F) e t (z.naturals 0)
    (by omega) Fintype.card_pos eD ht bounded
  omega

theorem ddfDivisionBody_framed {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (code : Program) (input : Input F) (time entry resume d k : ℕ) (g u : F[X])
    (fetch : ∀ j < 278, code[entry+j]?=(ddfDivisionBody entry resume)[j]?)
    (hd : 2≤d) (hg : g.Monic) (dg : g.natDegree=d) (du : u.natDegree<d) (hs : Squarefree g)
    (past : ∀ a : F[X], Irreducible a → a ∣ g → k < a.natDegree)
    (hu : AdjoinRoot.mk g u = AdjoinRoot.mk g (X ^ (Fintype.card F ^ k)))
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (degree : (run code input time).naturals 61=d)
    (regs : PowerRegs (run code input time) d (Fintype.card F) (powerMask (Nat.size (Fintype.card F))))
    (banks : PowerBanks (run code input time) d g u 1) :
    let v := advancePower (Fintype.card F) g u
    ∃ endTime packedTime normalizedTime,
      time ≤ endTime ∧
      DividedDdfOutcome (run code input time) (run code input packedTime) (run code input normalizedTime)
        (run code input endTime) resume d g v ∧
      (∀ i, 11*d+4 ≤ i → (run code input endTime).fields i = (run code input time).fields i) ∧
      ∀ t ≤ d, (run code input endTime).fieldOps + 2*t*(d-t) ≤
        (run code input time).fieldOps + 56*d^2*Nat.size (Fintype.card F) := by
  obtain ⟨a,b,c,_,val⟩:=ddfDivisionBody_framed_measured code input time entry resume d k g u fetch hd hg dg du hs past hu
    pc live degree regs banks
  exact ⟨a,b,c,val⟩

set_option maxHeartbeats 1800000 in
theorem ddfDivisionBody_correct {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (code : Program) (input : Input F) (time entry resume d k : ℕ) (g u : F[X])
    (fetch : ∀ j < 278, code[entry+j]?=(ddfDivisionBody entry resume)[j]?)
    (hd : 2≤d) (hg : g.Monic) (dg : g.natDegree=d) (du : u.natDegree<d) (hs : Squarefree g)
    (past : ∀ a : F[X], Irreducible a → a ∣ g → k < a.natDegree)
    (hu : AdjoinRoot.mk g u = AdjoinRoot.mk g (X ^ (Fintype.card F ^ k)))
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (degree : (run code input time).naturals 61=d)
    (regs : PowerRegs (run code input time) d (Fintype.card F) (powerMask (Nat.size (Fintype.card F))))
    (banks : PowerBanks (run code input time) d g u 1) :
    let v := advancePower (Fintype.card F) g u
    ∃ endTime packedTime normalizedTime,
      time ≤ endTime ∧
      DividedDdfOutcome (run code input time) (run code input packedTime) (run code input normalizedTime)
        (run code input endTime) resume d g v ∧
      (run code input endTime).fieldOps ≤ (run code input time).fieldOps + 56*d^2*Nat.size (Fintype.card F) := by
  obtain ⟨finish, packed, normalized, timeLe, result, _, charge⟩ :=
    ddfDivisionBody_framed code input time entry resume d k g u fetch hd hg dg du hs past hu
      pc live degree regs banks
  refine ⟨finish,packed,normalized,timeLe,result,?_⟩
  simpa only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero] using charge 0 (Nat.zero_le d)

end ANTLocal.Ch20.DdfMachine
end



@[expose] public section
namespace ANTLocal.Ch20.DdfMachine

open Polynomial ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.DistinctDegree ANTLocal.Ch20.FrobeniusMachine
open ANTLocal.Ch20.Proposal.RIP

def prepareRebase : List Assignment :=
  [.sub 65 61 8, .const 66 10, .mul 66 66 61, .add 66 66 63,
   .add 66 66 63, .add 66 66 8, .add 70 61 61, .add 70 70 61,
   .add 70 70 63, .add 73 77 62]

def resumeSweep (loop : ℕ) : Program := [.natAdd 61 65 62,.jump loop]

def rebaseAfterDivisionCode (entry loop : ℕ) : Program :=
  controlTape prepareRebase ++ rebaseCode (entry+10) ++ resumeSweep loop

def reenterFuel (d t q : ℕ) : ℕ := 10+rebaseFuel d t q+2

private theorem resume_sweep_correct {F : Type*} [Field F] (code : Program) (input : Input F)
    (time entry loop t : ℕ)
    (fetch : ∀ j < 2, code[entry+j]?=(resumeSweep loop)[j]?)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (d : (run code input time).naturals 65=t) (zero : (run code input time).naturals 62=0) :
    let s := run code input time
    let z := run code input (time+2)
    z.pc=loop ∧ z.status=.running ∧ z.naturals 61=t ∧ z.fields=s.fields ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace ∧
      ∀ i, i ≠ 61 → z.naturals i=s.naturals i := by
  have i0 : code[entry]?=some (.natAdd 61 65 62) := by simpa [resumeSweep] using fetch 0 (by decide)
  have i1 : code[entry+1]?=some (.jump loop) := fetch 1 (by decide)
  dsimp only
  simp only [run]
  simp [step,i0,i1,live,pc,d,zero,nextNat]
  intro i hi
  exact Function.update_of_ne hi _ _

/-- The machine is ready for the guard and subsequent Frobenius sweep with
its current degree and processed index updated. -/
structure Reentered {F : Type*} [Field F] (s z : State F) (loop d t q k : ℕ)
    (r v : F[X]) : Prop where
  pc : z.pc=loop
  live : z.status=.running
  oldBound : z.naturals 60=s.naturals 60
  degree : z.naturals 61=t
  zero : z.naturals 62=0
  one : z.naturals 63=1
  card : z.naturals 64=q
  iteration : z.naturals 73=k+1
  fieldCount : z.naturals 74=s.naturals 74
  naturalCount : z.naturals 75=s.naturals 75
  regs : PowerRegs z t q (powerMask (Nat.size q))
  banks : PowerBanks z t r (v %ₘ r) 1
  residueDegree : (v %ₘ r).natDegree < t
  charge : z.fieldOps=s.fieldOps+2*t*(d-t)
  room : z.fieldSpace ≤ max s.fieldSpace (11*d+4)
  higher : ∀ i, 11*d+4 ≤ i → z.fields i=s.fields i
  nextWidth : z.naturals 65=t
  higherNaturals : ∀ i, 74 ≤ i → z.naturals i=s.naturals i

attribute [local irreducible] run

-- The caller may keep its previously accumulated output at higher addresses.
set_option maxHeartbeats 2000000 in
theorem reenterFromBanks_correct {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (code : Program) (input : Input F)
    (time entry loop d t q k e : ℕ) (r v : F[X])
    (head : (run code input time).pc = entry)
    (live : (run code input time).status = .running)
    (positive : 0 < t) (hq : 0 < q) (dv : v.natDegree < d)
    (mr : r.Monic) (dr : r.natDegree = t) (size : t+e = d)
    (divisorDegree : (run code input time).naturals 8 = e)
    (scratch : (run code input time).naturals 12 = 11*d+3)
    (qBank : ∀ i < t+1, (run code input time).fields (10*d+2+e+i) = r.coeff i)
    (vBank : ∀ i < d, (run code input time).fields (3*d+1+i) = v.coeff i)
    (r61 : (run code input time).naturals 61=d)
    (r62 : (run code input time).naturals 62=0)
    (r63 : (run code input time).naturals 63=1)
    (r64 : (run code input time).naturals 64=q)
    (r77 : (run code input time).naturals 77=k+1)
    (fetch : ∀ j < 83, code[entry+j]?=(rebaseAfterDivisionCode entry loop)[j]?) :
    Reentered (run code input time) (run code input (time+reenterFuel d t q)) loop d t q k
      r v := by
  let Q := 10*d+2+e
  let s₀ := run code input time
  let atSetup := time+10
  let u := run code input atSetup
  let A := controlTape prepareRebase
  let B := rebaseCode (entry+10)
  let C := resumeSweep loop
  have all : ∀ j < (A++B++C).length, code[entry+j]?=(A++B++C)[j]? := by
    have shape : A++B++C=rebaseAfterDivisionCode entry loop := rfl
    have len : (rebaseAfterDivisionCode entry loop).length=83 := rfl
    simpa only [shape,len] using fetch
  have fst : ∀ i < prepareRebase.length, code[entry+i]?=A[i]? := by
    intro i hi
    have each := ddf_fetch code [] A (B++C) entry
      (by simpa only [List.nil_append,List.append_assoc] using all) i hi
    simpa using each
  have arranged : u=afterControls s₀ prepareRebase := by
    simpa only [show prepareRebase.length=10 from rfl] using
      controls_on_run code input time entry prepareRebase fst head live
  obtain ⟨up,ul,um,uc,us⟩ := afterControls_frame s₀ prepareRebase
  have deg : s₀.naturals 8=e := divisorDegree
  have layout : u.naturals 65=t ∧ u.naturals 66=Q ∧ u.naturals 70=3*d+1 ∧ u.naturals 73=k+1 := by
    have td : d-e=t := by omega
    have a61 : s₀.naturals 61 = d := r61
    have a62 : s₀.naturals 62 = 0 := r62
    have a63 : s₀.naturals 63 = 1 := r63
    have a77 : s₀.naturals 77 = k+1 := r77
    simp [arranged,afterControls,prepareRebase,Assignment.apply,nextNat,a61,a62,a63,a77,deg,td,Q] <;> omega
  have unchanged' (i : ℕ) (a : i ≠ 65) (b : i ≠ 66) (c : i ≠ 70) (n : i ≠ 73) : u.naturals i=s₀.naturals i := by
    simp [arranged,afterControls,prepareRebase,Assignment.apply,nextNat,Function.update_of_ne a,
      Function.update_of_ne b,Function.update_of_ne c,Function.update_of_ne n]
  have after : RebaseInput u (entry+10) d t q Q r v := by
    refine ⟨arranged ▸ up.trans (by rw [show s₀.pc=entry from head];rfl),arranged ▸ ul.trans live,
      (unchanged' 62 (by decide) (by decide) (by decide) (by decide)).trans r62,
      (unchanged' 63 (by decide) (by decide) (by decide) (by decide)).trans r63,
      (unchanged' 64 (by decide) (by decide) (by decide) (by decide)).trans r64,
      (unchanged' 61 (by decide) (by decide) (by decide) (by decide)).trans r61,
      layout.1,layout.2.1,layout.2.2.1,
      (unchanged' 12 (by decide) (by decide) (by decide) (by decide)).trans scratch,
      by dsimp [Q];omega,by dsimp [Q];omega,?_,?_⟩
    · intro i hi
      rw [arranged,um]
      exact qBank i hi
    · intro i hi
      rw [arranged,um]
      exact vBank i hi
  have bLen : B.length=71 := rebaseCode_length _
  have aLen : A.length=10 := rfl
  have snd : ∀ i < 71, code[(entry+10)+i]?=B[i]? := fun i hi =>
    by
      have h := ddf_fetch code A B C entry all i (by rwa [bLen])
      simpa only [aLen] using h
  have recovered := rebaseCode_correct code input atSetup (entry+10) d t q Q r v
    positive (by omega) hq mr dr dv snd after
  let atReturn := atSetup+rebaseFuel d t q
  let z := run code input atReturn
  have endFetched : ∀ i < 2, code[(entry+81)+i]?=C[i]? := by
    intro i hi
    have cLen : C.length=2 := rfl
    have h := ddf_fetch code (A++B) C [] entry
      (by simpa only [List.append_nil] using all) i (by rwa [cLen])
    simpa only [List.length_append,aLen,bLen] using h
  have zkeep (i : ℕ) (hi : 60 ≤ i) (a : i ≠ 67) (b : i ≠ 68) (c : i ≠ 69) : z.naturals i=u.naturals i :=
    recovered.highRegs i hi a b c
  obtain ⟨rp,rl,rd,rf,ro,rs,rn⟩ := resume_sweep_correct code input atReturn (entry+81) loop t
    endFetched (by simpa [Nat.add_assoc] using recovered.pc) recovered.live
    ((zkeep 65 (by decide) (by decide) (by decide) (by decide)).trans layout.1)
    ((zkeep 62 (by decide) (by decide) (by decide) (by decide)).trans after.zero)
  let h := run code input (atReturn+2)
  have clock : time+reenterFuel d t q=atReturn+2 := by simp only [reenterFuel,atReturn,atSetup,Nat.add_assoc]
  rw [clock]
  have keep (i : ℕ) (hi : 60 ≤ i) (same : i ≠ 61) (a : i ≠ 67) (b : i ≠ 68) (c : i ≠ 69) : h.naturals i=u.naturals i :=
    (rn i same).trans (zkeep i hi a b c)
  have old (i : ℕ) (hi : 60 ≤ i) (same : i ≠ 61) (a : i ≠ 67) (b : i ≠ 68) (c : i ≠ 69)
      (w : i ≠ 65) (x : i ≠ 66) (y : i ≠ 70) (j : i ≠ 73) : h.naturals i=s₀.naturals i :=
    (keep i hi same a b c).trans (unchanged' i w x y j)
  refine ⟨rp,rl,old 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    rd,?_,?_,?_,?_,?_,?_,?_,?_,recovered.residueDegree,?_,?_,?_,?_,?_⟩
  · exact (keep 62 (by decide) (by decide) (by decide) (by decide) (by decide)).trans after.zero
  · exact (keep 63 (by decide) (by decide) (by decide) (by decide) (by decide)).trans after.one
  · exact (keep 64 (by decide) (by decide) (by decide) (by decide) (by decide)).trans after.card
  · exact (keep 73 (by decide) (by decide) (by decide) (by decide) (by decide)).trans layout.2.2.2
  · exact old 74 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact old 75 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · let rr := recovered.regs
    exact ⟨(rn 14 (by decide)).trans rr.exp,(rn 15 (by decide)).trans rr.mask,
      (rn 17 (by decide)).trans rr.width,(rn 18 (by decide)).trans rr.acc,
      (rn 19 (by decide)).trans rr.work,(rn 20 (by decide)).trans rr.scratch,
      (rn 21 (by decide)).trans rr.base,(rn 22 (by decide)).trans rr.one,
      (rn 23 (by decide)).trans rr.pick,(rn 24 (by decide)).trans rr.out⟩
  · let bb := recovered.banks
    exact ⟨fun i hi => (congrFun rf i).trans (bb.modulus i hi),
      fun i hi => (congrFun rf _).trans (bb.base i hi),fun i hi => (congrFun rf _).trans (bb.unit i hi),
      fun i hi => (congrFun rf _).trans (bb.acc i hi),fun i hi => (congrFun rf _).trans (bb.workZero i hi),
      fun i hi => (congrFun rf _).trans (bb.outZero i hi)⟩
  · have ops : u.fieldOps = s₀.fieldOps := arranged ▸ uc
    rw [ro,recovered.ops]
    exact congrArg (fun x => x + 2*t*(d-t)) ops
  · rw [rs]
    have keepSpace : u.fieldSpace = s₀.fieldSpace := arranged ▸ us
    change (run code input atSetup).fieldSpace = s₀.fieldSpace at keepSpace
    have bound : z.fieldSpace ≤ max (run code input atSetup).fieldSpace (11*d+4) := recovered.space
    rwa [keepSpace] at bound
  · intro i hi
    rw [rf,recovered.highFields i hi]
    have keepFields : u.fields = s₀.fields := arranged ▸ um
    exact congrFun keepFields i
  · exact (keep 65 (by decide) (by decide) (by decide) (by decide) (by decide)).trans layout.1
  · intro i hi
    exact old i (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)

theorem DividedDdfOutcome.reenter_correct {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (code : Program) (input : Input F) {s a b : State F}
    (time entry loop d t q k : ℕ) (g v : F[X])
    (divided : DividedDdfOutcome s a b (run code input time) entry d g v)
    (wide : 3 ≤ d) (positive : 0 < t) (hq : 0 < q) (dv : v.natDegree < d)
    (mr : (g /ₘ gcd g (v-X)).Monic) (dr : (g /ₘ gcd g (v-X)).natDegree=t)
    (size : t+(gcd g (v-X)).natDegree=d)
    (r61 : (run code input time).naturals 61=d)
    (r62 : (run code input time).naturals 62=0)
    (r63 : (run code input time).naturals 63=1)
    (r64 : (run code input time).naturals 64=q)
    (r77 : (run code input time).naturals 77=k+1)
    (fetch : ∀ j < 83, code[entry+j]?=(rebaseAfterDivisionCode entry loop)[j]?) :
    Reentered (run code input time) (run code input (time+reenterFuel d t q)) loop d t q k
      (g /ₘ gcd g (v-X)) v := by
  let e := (gcd g (v-X)).natDegree
  exact reenterFromBanks_correct code input time entry loop d t q k e (g /ₘ gcd g (v-X)) v
    divided.pc divided.running positive hq dv mr dr size divided.degree divided.scratch
    (fun i hi => by
      have bound : i < d+1-e := by omega
      simpa only [e,Nat.add_assoc] using divided.quotient i bound)
    (divided.residue wide) r61 r62 r63 r64 r77 fetch

end ANTLocal.Ch20.DdfMachine
end




@[expose] public section
namespace ANTLocal.Ch20.DdfMachine

open Polynomial EdFComplexity ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.FrobeniusMachine.IPTInput ANTLocal.Ch20.DistinctDegree

section
attribute [local irreducible] ANTLocal.Computation.FieldRAM.run

/-- The source stop criterion takes the physical finish branch from the loop
header. The guard preserves both output banks and the residual coefficients;
the finish branch writes the exact factorization and halts. -/
theorem StoredFactors.guard_finish {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (code : Program) (input : Input F)
    (time entry runBody finishEntry appendEntry serializeEntry naturalEntry : ℕ)
    (f : F[X]) (nonzero : f≠0) (S : DdfState F) (valid : SweepLaw f S)
    (stop : ¬ sweepGuard S)
    (stored : StoredFactors (run code input time) f.natDegree S.L)
    (getGuard : ∀ j<3, code[entry+j]?=(sweepGuardCode entry runBody finishEntry)[j]?)
    (getHead : ∀ j<4, code[finishEntry+j]?=(finishFactorHead finishEntry appendEntry serializeEntry)[j]?)
    (getAppend : ∀ j<27, code[appendEntry+j]?=(appendFactorCode appendEntry serializeEntry)[j]?)
    (getFieldHead : ∀ j<6, code[serializeEntry+j]?=outputFieldHead[j]?)
    (getFieldCopy : ∀ j<8, code[serializeEntry+6+j]?=(copyBankCode (serializeEntry+6))[j]?)
    (getFieldHeaders : ∀ j<7, code[serializeEntry+14+j]?=(outputFieldHeaders naturalEntry)[j]?)
    (getNatural : ∀ j<32, code[naturalEntry+j]?=(serializationTape naturalEntry)[j]?)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (r60 : (run code input time).naturals 60=f.natDegree)
    (r61 : (run code input time).naturals 61=S.f.natDegree)
    (r62 : (run code input time).naturals 62=0) (r63 : (run code input time).naturals 63=1)
    (r73 : (run code input time).naturals 73=S.k)
    (low : ∀ j≤S.f.natDegree, (run code input time).fields j=S.f.coeff j) :
    ∃ fuel,
      let s := run code input time
      let z := run code input (time+fuel)
      z.status=.done ∧ factorizationOutput (readOutput z) (sweepOutput S) ∧
        z.fieldOps=s.fieldOps ∧
        z.fieldSpace≤max s.fieldSpace (factorFieldBase f.natDegree+2*f.natDegree) := by
  let s := run code input time
  let middle := run code input (time+3)
  obtain ⟨gp,gl,_,gf,go,gs,gn⟩ :=
    sweepGuard_correct code input time entry runBody finishEntry S.f.natDegree S.k
      getGuard pc live r61 r73 r63
  have stopped : ¬ 2*(S.k+1) ≤ S.f.natDegree := stop
  have arrive : middle.pc=finishEntry := by simpa only [if_neg stopped] using gp
  have held : StoredFactors middle f.natDegree S.L := by
    apply stored.transport (gn 74 (by decide) (by decide)) (gn 75 (by decide) (by decide))
    · intro j _
      exact congrFun gf j
    · intro j hj
      have high : 100≤factorNatBase f.natDegree := by unfold factorNatBase; omega
      exact gn j (by omega) (by omega)
  have mid60 : middle.naturals 60=f.natDegree := (gn 60 (by decide) (by decide)).trans r60
  have mid61 : middle.naturals 61=S.f.natDegree := (gn 61 (by decide) (by decide)).trans r61
  have mid62 : middle.naturals 62=0 := (gn 62 (by decide) (by decide)).trans r62
  have mid63 : middle.naturals 63=1 := (gn 63 (by decide) (by decide)).trans r63
  have coeff (j : ℕ) (hj : j≤S.f.natDegree) : middle.fields j=S.f.coeff j :=
    (congrFun gf j).trans (low j hj)
  obtain ⟨fuel,done,encode,ops,space⟩ :=
    held.finish_sweep code input (time+3) finishEntry appendEntry serializeEntry naturalEntry
      f nonzero S valid stop getHead getAppend getFieldHead getFieldCopy getFieldHeaders getNatural
      arrive gl mid60 mid61 mid62 mid63 coeff
  refine ⟨3+fuel,?_⟩
  dsimp only
  rw [←Nat.add_assoc]
  exact ⟨done,encode,ops.trans go,space.trans (by rw [show middle.fieldSpace=s.fieldSpace from gs])⟩

end
end ANTLocal.Ch20.DdfMachine
end


@[expose] public section
namespace ANTLocal.Ch20.DdfMachine

open Polynomial ANTLocal.Computation.FieldRAM

/-- A second live sweep after a completed round always has enough degree
to keep its old Frobenius residue in the independent coefficient bank. -/
theorem wide_of_reenter_guard {d t k : ℕ} (shrink : t≤d)
    (next : 2*(k+2)≤t) : 4≤d := by omega

/-- A degree-two dividend cannot leave a positive degree-one quotient:
the stage has already extracted every linear irreducible. -/
theorem degreeTwo_positive_quotient_is_no_factor {F : Type*} [Field F]
    {g h r : F[X]} (hg : g.natDegree=2)
    (mh : h.Monic) (mr : r.Monic) (product : h*r=g) (positive : 0<r.natDegree)
    (past : ∀ a : F[X], Irreducible a → a∣r → 1<a.natDegree) :
    h=1 ∧ r=g := by
  have degrees : h.natDegree+r.natDegree=2 := by
    rw [←natDegree_mul mh.ne_zero mr.ne_zero,product,hg]
  have noLinear : r.natDegree≠1 := by
    intro degree
    have linear : r.degree=1 := by rw [degree_eq_natDegree mr.ne_zero,degree];rfl
    have bad := past r (irreducible_of_degree_eq_one linear) dvd_rfl
    omega
  have noFactor : h=1 := mh.natDegree_eq_zero.mp (by omega)
  refine ⟨noFactor,?_⟩
  simpa only [noFactor,one_mul] using product

/-- After a sweep of a degree-two dividend, the physical next guard always
takes the finish branch, independently of the contents of the Frobenius bank. -/
theorem degreeTwo_next_guard_finishes {F : Type*} [Field F]
    (code : Program) (input : Input F) (time entry runBody finish t k : ℕ)
    (size : t≤2)
    (fetch : ∀ i < 3, code[entry+i]? = (sweepGuardCode entry runBody finish)[i]?)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (degree : (run code input time).naturals 61=t)
    (iteration : (run code input time).naturals 73=k+1)
    (one : (run code input time).naturals 63=1) :
    let s := run code input time
    let z := run code input (time+3)
    z.pc=finish ∧ z.status=.running ∧ z.fields=s.fields ∧
      z.fieldOps=s.fieldOps ∧ z.fieldSpace=s.fieldSpace := by
  have stop : ¬ 2*(k+1+1)≤t := by omega
  obtain ⟨jump,live',_,fields,ops,space,_⟩ :=
    sweepGuard_correct code input time entry runBody finish t (k+1) fetch pc live degree iteration one
  exact ⟨(jump.trans (if_neg stop)),live',fields,ops,space⟩

/-- The two cells in a quadratic's residue bank always encode some
polynomial of lower degree, even when the terminal guard will ignore it. -/
noncomputable def quadraticSeed {F : Type*} [Field F] (s : State F) : F[X] :=
  C (s.fields 7) + monomial 1 (s.fields 8)

theorem quadraticSeed_fits {F : Type*} [Field F] (s : State F) :
    (quadraticSeed s).natDegree<2 ∧ ∀ i<2, s.fields (3*2+1+i)=(quadraticSeed s).coeff i := by
  constructor
  · unfold quadraticSeed
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    simp only [natDegree_C,zero_le,max_eq_right]
    exact (natDegree_monomial_le (m:=1) (s.fields 8)).trans_lt (by decide)
  · intro i hi
    interval_cases i <;> simp [quadraticSeed,coeff_add,coeff_C,coeff_monomial]

end ANTLocal.Ch20.DdfMachine
end

@[expose] public section
namespace ANTLocal.Ch20.DdfMachine

open Polynomial ANTLocal.Computation FieldRAM
open ANTLocal.Ch20.DistinctDegree

/-- Test the exact divisor's degree before deciding whether to emit a factor. -/
def factorDispatchCode (entry appendEntry resume : ℕ) : Program :=
  [.branchNatEq 8 62 resume (entry+1), .natAdd 76 8 63, .jump appendEntry]

def factorDispatchFuel (degree : ℕ) : ℕ :=
  if degree = 0 then 1 else 25+6*(degree+1)

private theorem factor_dispatch_head {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time entry appendEntry resume e : ℕ)
    (fetch : ∀ j < 3, code[entry+j]? = (factorDispatchCode entry appendEntry resume)[j]?)
    (pc : (run code input time).pc = entry)
    (live : (run code input time).status = .running)
    (r8 : (run code input time).naturals 8 = e)
    (r62 : (run code input time).naturals 62 = 0)
    (r63 : (run code input time).naturals 63 = 1) :
    let s := run code input time
    let z := run code input (time+(if e=0 then 1 else 3))
    z.pc = (if e=0 then resume else appendEntry) ∧ z.status = .running ∧
      z.fields = s.fields ∧ z.fieldOps = s.fieldOps ∧ z.fieldSpace = s.fieldSpace ∧
      (∀ j, j ≠ 76 → z.naturals j = s.naturals j) ∧
      (e ≠ 0 → z.naturals 76 = e+1) := by
  have op₀ : code[entry]? = some (.branchNatEq 8 62 resume (entry+1)) := by
    simpa [factorDispatchCode] using fetch 0 (by decide)
  have op₁ : code[entry+1]? = some (.natAdd 76 8 63) := fetch 1 (by decide)
  have op₂ : code[entry+2]? = some (.jump appendEntry) := fetch 2 (by decide)
  by_cases he : e = 0
  · simp [he,run,step,pc,live,op₀,r8,r62]
  · simp [he,run,step,pc,live,op₀,op₁,op₂,r8,r62,r63,nextNat,Nat.add_assoc]
    intro j no
    exact Function.update_of_ne no _ _

/-- The factors already emitted by a DDF sweep gain a new group precisely
when the divisor has positive degree. The append never writes to the
lower coefficient banks, even when the divisor is also the entire modulus. -/
structure FactorDispatchResult {F : Type*} [Field F] (s z : State F)
    (resume N : ℕ) (L : List (F[X] × ℕ)) : Prop where
  pc : z.pc = resume
  live : z.status = .running
  stored : StoredFactors z N L
  charge : z.fieldOps = s.fieldOps
  space : z.fieldSpace ≤ max s.fieldSpace (factorFieldBase N+(factorFields L).length)
  fieldFrame : ∀ i < factorFieldBase N, z.fields i = s.fields i
  fixedNats : ∀ i < 78, i ≠ 49 → i ≠ 50 → i ≠ 51 → i ≠ 54 → i ≠ 55 →
    i ≠ 74 → i ≠ 75 → i ≠ 76 → z.naturals i = s.naturals i

section
attribute [local irreducible] run

set_option maxHeartbeats 1300000 in
/-- Physically skip a unit factor or extend the two output streams by one
factor, while retaining the exact quotient and Frobenius banks. -/
theorem factorDispatch_correct {F : Type*} [Field F] [DecidableEq F]
    (code : Program) (input : Input F) (time entry appendEntry resume N e tag : ℕ)
    (p : F[X]) (L : List (F[X] × ℕ)) (monic : p.Monic)
    (degree : p.natDegree = e) (le : e ≤ N)
    (fetch : ∀ j < 3, code[entry+j]? = (factorDispatchCode entry appendEntry resume)[j]?)
    (getAppend : ∀ j < 27, code[appendEntry+j]? = (appendFactorCode appendEntry resume)[j]?)
    (pc : (run code input time).pc = entry)
    (live : (run code input time).status = .running)
    (stored : StoredFactors (run code input time) N L)
    (r8 : (run code input time).naturals 8 = e)
    (r60 : (run code input time).naturals 60 = N)
    (r62 : (run code input time).naturals 62 = 0)
    (r63 : (run code input time).naturals 63 = 1)
    (r77 : (run code input time).naturals 77 = tag)
    (factor : ∀ i < e+1, (run code input time).fields i = p.coeff i) :
    FactorDispatchResult (run code input time)
      (run code input (time+factorDispatchFuel e)) resume N
      (L ++ if p=1 then [] else [(p,tag)]) := by
  let s := run code input time
  have roomN : 100 ≤ factorNatBase N+(factorNaturals L).length := by
    unfold factorNatBase
    omega
  obtain ⟨hp,hl,hf,ho,hs,hn,hw⟩ :=
    factor_dispatch_head code input time entry appendEntry resume e fetch pc live r8 r62 r63
  by_cases he : e = 0
  · have pu : p = 1 := monic.natDegree_eq_zero.mp (degree.trans he)
    simp only [pu,if_true,List.append_nil,factorDispatchFuel,he] at *
    refine ⟨hp,hl,stored.transport (hn 74 (by decide)) (hn 75 (by decide))
      (fun i _ => congrFun hf i)
      (fun i hi => hn i (by unfold factorNatBase at hi; omega)),
      ho,hs.le.trans (le_max_left _ _),fun i _ => congrFun hf i,?_⟩
    intro i _ _ _ _ _ _ _ _ h76
    exact hn i h76
  · have pu : p ≠ 1 := fun equal => he (by simpa only [equal,natDegree_one] using degree.symm)
    rw [if_neg he] at hp hl hf ho hs hn hw
    let a := run code input (time+3)
    let z := run code input (time+3+22+6*(e+1))
    have headStored : StoredFactors a N L :=
      stored.transport (hn 74 (by decide)) (hn 75 (by decide)) (fun i _ => congrFun hf i)
        (fun i hi => hn i (by unfold factorNatBase at hi; omega))
    have append : AppendFactorResult a z resume N (factorFields L).length (factorNaturals L).length (e+1) tag :=
      appendFactor_correct code input (time+3) appendEntry resume N
        (factorFields L).length (factorNaturals L).length (e+1) tag (by omega) getAppend (hp.trans (if_neg he)) hl
        ((hn 60 (by decide)).trans r60) ((hn 62 (by decide)).trans r62)
        ((hn 63 (by decide)).trans r63) headStored.fieldCount headStored.naturalCount
        (hw he) ((hn 77 (by decide)).trans r77)
    have addStored : StoredFactors z N (L++[(p,tag)]) := by
      apply AppendFactorResult.stores headStored
      · rwa [degree]
      · intro i hi
        exact (congrFun hf i).trans (factor i (by rwa [←degree]))
    have sz : (factorFields (L++[(p,tag)])).length = (factorFields L).length+(e+1) := by
      simp [factorFields, polynomialCoefficients,degree]
    have elapsed : time+factorDispatchFuel e = time+3+22+6*(e+1) := by
      rw [factorDispatchFuel,if_neg he]
      omega
    rw [elapsed,if_neg pu]
    refine ⟨append.pc,append.live,addStored,append.charge.trans ho,?_,?_,?_⟩
    · rw [sz,← Nat.add_assoc]
      change z.fieldSpace ≤ max s.fieldSpace (factorFieldBase N+(factorFields L).length+(e+1))
      have same : a.fieldSpace = s.fieldSpace := hs
      rw [←same]
      exact append.space
    · intro i hi
      have h : i < factorFieldBase N+(factorFields L).length := by omega
      exact (append.fieldFrame i (Or.inl h)).trans (congrFun hf i)
    · intro i hi h49 h50 h51 h54 h55 h74 h75 h76
      exact (append.naturalFrame i h49 h50 h51 h54 h55 h74 h75 (by omega) (by omega)
        (by omega) (by omega)).trans (hn i h76)

end
end ANTLocal.Ch20.DdfMachine
end


@[expose] public section
namespace ANTLocal.Ch20.DdfMachine

open Polynomial ANTLocal.Computation FieldRAM
open ANTLocal.Ch20.DistinctDegree

section
attribute [local irreducible] run

/-- Read the normalised physical GCD bank and use its degree to emit, or
skip, the factor for the degree just tested. -/
theorem DividedDdfOutcome.dispatch_correct {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (code : Program) (input : Input F) {s a b : State F}
    (time entry appendEntry resume N d k : ℕ) (g v : F[X]) (L : List (F[X] × ℕ))
    (divided : DividedDdfOutcome s a b (run code input time) entry d g v)
    (md : g.Monic) (degree : g.natDegree = d) (fit : d ≤ N)
    (hMonic : (gcd g (v-X)).Monic)
    (get : ∀ j < 3, code[entry+j]? = (factorDispatchCode entry appendEntry resume)[j]?)
    (getAppend : ∀ j < 27, code[appendEntry+j]? = (appendFactorCode appendEntry resume)[j]?)
    (stored : StoredFactors (run code input time) N L)
    (r60 : (run code input time).naturals 60 = N)
    (r62 : (run code input time).naturals 62 = 0)
    (r63 : (run code input time).naturals 63 = 1)
    (r77 : (run code input time).naturals 77 = k+1) :
    let h := gcd g (v-X)
    FactorDispatchResult (run code input time)
      (run code input (time+factorDispatchFuel h.natDegree)) resume N
      (L ++ if h=1 then [] else [(h,k+1)]) := by
  let h := gcd g (v-X)
  have hdeg : h.natDegree ≤ d :=
    (natDegree_le_of_dvd (gcd_dvd_left g (v-X)) md.ne_zero).trans_eq degree
  exact factorDispatch_correct code input time entry appendEntry resume N h.natDegree (k+1)
    h L hMonic rfl (hdeg.trans fit) get getAppend divided.pc divided.running stored
    divided.degree r60 r62 r63 r77 (fun i hi => divided.factor i (by omega))

set_option maxHeartbeats 1300000 in
/-- The post-factor append preserves both banks consumed by the rebase.
Continue the actual run with a positive quotient and retain the accumulated
factor data all the way back to the guard. -/
theorem FactorDispatchResult.reenter_correct {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (code : Program) (input : Input F) (before time entry loop N d t q k e : ℕ)
    (r v : F[X]) (L : List (F[X] × ℕ))
    (dispatch : FactorDispatchResult (run code input before) (run code input time) entry N L)
    (fit : d ≤ N) (positive : 0 < t) (hq : 0 < q) (dv : v.natDegree < d)
    (mr : r.Monic) (dr : r.natDegree = t) (size : t+e = d)
    (divisorDegree : (run code input before).naturals 8 = e)
    (scratch : (run code input before).naturals 12 = 11*d+3)
    (qBank : ∀ i < t+1, (run code input before).fields (10*d+2+e+i) = r.coeff i)
    (vBank : ∀ i < d, (run code input before).fields (3*d+1+i) = v.coeff i)
    (r61 : (run code input before).naturals 61 = d)
    (r62 : (run code input before).naturals 62 = 0)
    (r63 : (run code input before).naturals 63 = 1)
    (r64 : (run code input before).naturals 64 = q)
    (r77 : (run code input before).naturals 77 = k+1)
    (fetch : ∀ j < 83, code[entry+j]? = (rebaseAfterDivisionCode entry loop)[j]?) :
    let u := run code input time
    let z := run code input (time+reenterFuel d t q)
    Reentered u z loop d t q k r v ∧ StoredFactors z N L ∧
      z.fieldOps = (run code input before).fieldOps+2*t*(d-t) ∧
      z.fieldSpace ≤ max (run code input before).fieldSpace (factorFieldBase N+(factorFields L).length) := by
  let u := run code input time
  let z := run code input (time+reenterFuel d t q)
  have preserved (i : ℕ) (hi : i < 49 ∨ 60 ≤ i ∧ i ≤ 73 ∨ i=77) :
      u.naturals i = (run code input before).naturals i :=
    dispatch.fixedNats i (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have hQ (i : ℕ) (hi : i < t+1) : u.fields (10*d+2+e+i) = r.coeff i :=
    (dispatch.fieldFrame _ (by unfold factorFieldBase; omega)).trans (qBank i hi)
  have hV (i : ℕ) (hi : i < d) : u.fields (3*d+1+i) = v.coeff i :=
    (dispatch.fieldFrame _ (by unfold factorFieldBase; omega)).trans (vBank i hi)
  have ready : Reentered u z loop d t q k r v :=
    reenterFromBanks_correct code input time entry loop d t q k e r v
      dispatch.pc dispatch.live positive hq dv mr dr size
      ((preserved 8 (by decide)).trans divisorDegree) ((preserved 12 (by decide)).trans scratch) hQ hV
      ((preserved 61 (by decide)).trans r61) ((preserved 62 (by decide)).trans r62)
      ((preserved 63 (by decide)).trans r63) ((preserved 64 (by decide)).trans r64)
      ((preserved 77 (by decide)).trans r77) fetch
  refine ⟨ready,dispatch.stored.transport ready.fieldCount ready.naturalCount
    (fun i hi => ready.higher i (by unfold factorFieldBase at hi; omega))
    (fun i hi => ready.higherNaturals i (by unfold factorNatBase at hi; omega)),
    ready.charge.trans (congrArg (fun n => n+2*t*(d-t)) dispatch.charge),?_⟩
  exact ready.room.trans (max_le dispatch.space
    ((by unfold factorFieldBase; omega : 11*d+4 ≤ factorFieldBase N+(factorFields L).length).trans
      (le_max_right _ _)))

/-- Copy the physical residue whenever another powered sweep can consume it.
At the quadratic boundary choose the degree-one-or-less polynomial encoded
by the two physical cells, since the next guard will stop at either value. -/
noncomputable def ddfFollowSeed {F : Type*} [Field F] (s : State F) (d : ℕ) (v : F[X]) : F[X] :=
  if 3 ≤ d then v else quadraticSeed s

theorem DividedDdfOutcome.followSeed {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {s a b z : State F} {entry d : ℕ} {g v : F[X]}
    (divided : DividedDdfOutcome s a b z entry d g v) (hd : 2 ≤ d) (dv : v.natDegree < d) :
    let seed := ddfFollowSeed z d v
    seed.natDegree < d ∧ ∀ i < d, z.fields (3*d+1+i) = seed.coeff i := by
  by_cases h : 3 ≤ d
  · simpa only [ddfFollowSeed,if_pos h] using And.intro dv (divided.residue h)
  · have dtwo : d = 2 := by omega
    have eq : ddfFollowSeed z d v = quadraticSeed z := if_neg h
    dsimp only
    rw [eq,dtwo]
    exact quadraticSeed_fits z

theorem followSeed_eq_of_live_guard {F : Type*} [Field F]
    (s : State F) (d t k : ℕ) (v : F[X]) (shrink : t ≤ d)
    (live : 2*(k+2) ≤ t) : ddfFollowSeed s d v = v :=
  if_pos (by have h := wide_of_reenter_guard shrink live; omega)

end
end ANTLocal.Ch20.DdfMachine
end


@[expose] public section
namespace ANTLocal.Ch20.DdfMachine

open Polynomial ANTLocal.Computation FieldRAM

/-- A quotient has degree zero exactly when the monic GCD consumed the full
current degree. The branch does not perform field or memory operations. -/
def quotientDispatchCode (unitEntry reenterEntry : ℕ) : Program :=
  [.branchNatEq 8 61 unitEntry reenterEntry]

theorem quotientDispatch_correct {F : Type*} [Ring F]
    (code : Program) (input : Input F) (time entry unitEntry reenterEntry d e t : ℕ)
    (fetch : code[entry]? = (quotientDispatchCode unitEntry reenterEntry)[0]?)
    (pc : (run code input time).pc = entry) (live : (run code input time).status = .running)
    (divisor : (run code input time).naturals 8 = e)
    (modulus : (run code input time).naturals 61 = d) (size : t+e=d) :
    let s := run code input time
    let z := run code input (time+1)
    z.pc = (if t=0 then unitEntry else reenterEntry) ∧ z.status = .running ∧
      z.naturals = s.naturals ∧ z.fields = s.fields ∧
      z.fieldOps = s.fieldOps ∧ z.fieldSpace = s.fieldSpace := by
  have ins : code[entry]? = some (.branchNatEq 8 61 unitEntry reenterEntry) := fetch
  have h : e=d ↔ t=0 := by omega
  simp [run,step,pc,live,ins,divisor,modulus,h]

section
attribute [local irreducible] run

/-- Join the executable degree test to the preceding real append without
changing the exact coefficient banks or the accumulated factor list. -/
theorem FactorDispatchResult.route_correct {F : Type*} [Field F]
    (code : Program) (input : Input F) (before time entry unitEntry reenterEntry N d e t : ℕ)
    (L : List (F[X] × ℕ))
    (dispatch : FactorDispatchResult (run code input before) (run code input time) entry N L)
    (get : code[entry]? = (quotientDispatchCode unitEntry reenterEntry)[0]?)
    (divisor : (run code input before).naturals 8 = e)
    (modulus : (run code input before).naturals 61 = d)
    (size : t+e=d) :
    FactorDispatchResult (run code input before) (run code input (time+1))
      (if t=0 then unitEntry else reenterEntry) N L := by
  have d8 := (dispatch.fixedNats 8 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans divisor
  have d61 := (dispatch.fixedNats 61 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans modulus
  obtain ⟨pc,live,ns,fs,ops,room⟩ :=
    quotientDispatch_correct code input time entry unitEntry reenterEntry d e t
      get dispatch.pc dispatch.live d8 d61 size
  exact ⟨pc,live,dispatch.stored.transport (congrFun ns 74) (congrFun ns 75)
      (fun i _ => congrFun fs i) (fun i _ => congrFun ns i),
    ops.trans dispatch.charge,room.le.trans dispatch.space,
    fun i hi => (congrFun fs i).trans (dispatch.fieldFrame i hi),
    fun i hi h49 h50 h51 h54 h55 h74 h75 h76 =>
      (congrFun ns i).trans (dispatch.fixedNats i hi h49 h50 h51 h54 h55 h74 h75 h76)⟩

end
end ANTLocal.Ch20.DdfMachine
end


@[expose] public section
namespace ANTLocal.Ch20.DdfMachine

open Polynomial ANTLocal.Computation.FieldRAM

/-- The exact quotient is the unit. Update the loop's degree and count
and return to its guard, without copying any coefficient or residue. -/
def returnUnitCode (loop : ℕ) : Program :=
  [.natConst 61 0, .natAdd 73 77 62, .jump loop]

theorem returnUnitCode_length (loop : ℕ) : (returnUnitCode loop).length = 3 := rfl

/-- The dispatcher may enter the shared guard with either the unit or a
positive-degree quotient. The unit handoff preserves both output streams. -/
theorem returnUnit_correct {F : Type*} [Ring F] (code : Program) (input : Input F)
    (time entry loop k : ℕ)
    (fetch : ∀ j < 3, code[entry + j]? = (returnUnitCode loop)[j]?)
    (pc : (run code input time).pc = entry)
    (live : (run code input time).status = .running)
    (r62 : (run code input time).naturals 62 = 0)
    (r77 : (run code input time).naturals 77 = k+1) :
    let s := run code input time
    let z := run code input (time+3)
    z.pc = loop ∧ z.status = .running ∧ z.naturals 61 = 0 ∧ z.naturals 73 = k+1 ∧
      z.fields = s.fields ∧ z.fieldOps = s.fieldOps ∧ z.fieldSpace = s.fieldSpace ∧
      ∀ i, i ≠ 61 → i ≠ 73 → z.naturals i = s.naturals i := by
  have i0 : code[entry]? = some (.natConst 61 0) := by
    simpa [returnUnitCode] using fetch 0 (by decide)
  have i1 : code[entry+1]? = some (.natAdd 73 77 62) := fetch 1 (by decide)
  have i2 : code[entry+2]? = some (.jump loop) := fetch 2 (by decide)
  dsimp only
  simp only [run]
  simp [step,i0,i1,i2,pc,live,nextNat,r62,r77,Nat.add_assoc]
  intro i h61 h73
  rw [Function.update_of_ne h73,Function.update_of_ne h61]

end ANTLocal.Ch20.DdfMachine
end



@[expose] public section
namespace ANTLocal.Ch20.DdfMachine

open Polynomial EdFComplexity ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.FrobeniusMachine.IPTInput ANTLocal.Ch20.DistinctDegree

private theorem unit_finish_branch {F : Type*} [Ring F] (code : Program) (input : Input F)
    (time entry serialEntry : ℕ)
    (fetch : code[entry]? = some (.branchNatEq 61 62 serialEntry (entry+1)))
    (pc : (run code input time).pc = entry) (live : (run code input time).status = .running)
    (r61 : (run code input time).naturals 61 = 0)
    (r62 : (run code input time).naturals 62 = 0) :
    run code input (time+1) = { run code input time with pc := serialEntry } := by
  rw [run]
  simp [step,pc,live,fetch,r61,r62]

section
attribute [local irreducible] ANTLocal.Computation.FieldRAM.run

/-- A unit residual takes the first finish instruction directly to the
serializer. The low coefficient bank is unused on this execution path. -/
theorem StoredFactors.finish_unit {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (code : Program) (input : Input F)
    (time entry serializeEntry naturalEntry : ℕ)
    (f : F[X]) (S : DdfState F) (valid : SweepLaw f S) (unit : S.f = 1)
    (stored : StoredFactors (run code input time) f.natDegree S.L)
    (getHead : code[entry]? = some (.branchNatEq 61 62 serializeEntry (entry+1)))
    (getFieldHead : ∀ j < 6, code[serializeEntry+j]? = outputFieldHead[j]?)
    (getFieldCopy : ∀ j < 8, code[serializeEntry+6+j]? = (copyBankCode (serializeEntry+6))[j]?)
    (getFieldHeaders : ∀ j < 7, code[serializeEntry+14+j]? = (outputFieldHeaders naturalEntry)[j]?)
    (getNatural : ∀ j < 32, code[naturalEntry+j]? = (serializationTape naturalEntry)[j]?)
    (pc : (run code input time).pc = entry) (live : (run code input time).status = .running)
    (r60 : (run code input time).naturals 60 = f.natDegree)
    (r61 : (run code input time).naturals 61 = 0)
    (r62 : (run code input time).naturals 62 = 0) :
    ∃ fuel,
      let s := run code input time
      let z := run code input (time+fuel)
      z.status = .done ∧ factorizationOutput (readOutput z) (sweepOutput S) ∧
        z.fieldOps = s.fieldOps ∧
        z.fieldSpace ≤ max s.fieldSpace (factorFieldBase f.natDegree+2*f.natDegree) := by
  let N := f.natDegree
  let fLen := (factorFields S.L).length
  let nLen := (factorNaturals S.L).length
  let outFuel := 16+6*fLen+serializationFuel nLen
  let h := run code input (time+1)
  let s := run code input time
  have stop : ¬ sweepGuard S := by simp [sweepGuard,unit]
  have complete : distinctDegreeDecomposition f S.L := by
    simpa only [sweepOutput,if_pos unit] using (sweep_finish valid stop).2.1
  obtain ⟨lenBound,rawFieldBound⟩ := decomposition_buffer_bound complete
  have fieldsBound : fLen ≤ 2*N := rawFieldBound
  have count (L : List (F[X] × ℕ)) : (factorNaturals L).length = 2*L.length := by
    induction L with
    | nil => rfl
    | cons a xs ih =>
      simp only [factorNaturals,List.map_cons,List.flatten_cons,List.length_append,
        List.length_cons,List.length_nil]
      change 2+(factorNaturals xs).length = 2*(xs.length+1)
      rw [ih]
      omega
  have naturalBound : nLen+2 ≤ factorNatBase N := by
    change S.L.length ≤ N at lenBound
    rw [show nLen = 2*S.L.length from count S.L]
    unfold factorNatBase
    omega
  have fFits : fLen ≤ factorFieldBase N := by unfold factorFieldBase; omega
  have hopped : h = { s with pc := serializeEntry } :=
    unit_finish_branch code input time entry serializeEntry getHead pc live r61 r62
  have hNats : h.naturals = s.naturals := by rw [hopped]
  have hFields : h.fields = s.fields := by rw [hopped]
  have charge : h.fieldOps = s.fieldOps := by rw [hopped]
  have carried : StoredFactors h N S.L :=
    stored.transport (congrFun hNats 74) (congrFun hNats 75)
      (fun j _ => congrFun hFields j) (fun j _ => congrFun hNats j)
  have hpc : h.pc = serializeEntry := by rw [hopped]
  have hlive : h.status = .running := by rw [hopped]; exact live
  have h60 : h.naturals 60 = N := by rw [hopped]; exact r60
  have h62 : h.naturals 62 = 0 := by rw [hopped]; exact r62
  obtain ⟨done,encode,fee,room⟩ := carried.serialize_correct code input (time+1)
    serializeEntry naturalEntry N S.L fFits naturalBound
    getFieldHead getFieldCopy getFieldHeaders getNatural hpc hlive h60 h62
  refine ⟨1+outFuel,?_⟩
  have clock : time+(1+outFuel) = (time+1)+16+6*fLen+serializationFuel nLen := by
    dsimp only [outFuel]; omega
  rw [clock,show sweepOutput S = S.L by simp only [sweepOutput,if_pos unit]]
  exact ⟨done,encode,fee.trans charge,
    room.trans (by
      change max h.fieldSpace (factorFieldBase N+fLen) ≤ _
      rw [hopped]
      exact max_le_max le_rfl (Nat.add_le_add_left fieldsBound _))⟩

/-- When a completed sweep leaves a unit quotient, the common guard and its
finish branch serialize the recorded factors without reading a residue or
low modulus coefficient. -/
theorem StoredFactors.guard_finish_unit {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (code : Program) (input : Input F)
    (time entry runBody finishEntry serializeEntry naturalEntry : ℕ)
    (f : F[X]) (S : DdfState F) (valid : SweepLaw f S) (unit : S.f = 1)
    (stored : StoredFactors (run code input time) f.natDegree S.L)
    (getGuard : ∀ j < 3, code[entry+j]? = (sweepGuardCode entry runBody finishEntry)[j]?)
    (getHead : code[finishEntry]? = some (.branchNatEq 61 62 serializeEntry (finishEntry+1)))
    (getFieldHead : ∀ j < 6, code[serializeEntry+j]? = outputFieldHead[j]?)
    (getFieldCopy : ∀ j < 8, code[serializeEntry+6+j]? = (copyBankCode (serializeEntry+6))[j]?)
    (getFieldHeaders : ∀ j < 7, code[serializeEntry+14+j]? = (outputFieldHeaders naturalEntry)[j]?)
    (getNatural : ∀ j < 32, code[naturalEntry+j]? = (serializationTape naturalEntry)[j]?)
    (pc : (run code input time).pc = entry) (live : (run code input time).status = .running)
    (r60 : (run code input time).naturals 60 = f.natDegree)
    (r61 : (run code input time).naturals 61 = 0)
    (r62 : (run code input time).naturals 62 = 0)
    (r63 : (run code input time).naturals 63 = 1)
    (r73 : (run code input time).naturals 73 = S.k) :
    ∃ fuel,
      let s := run code input time
      let z := run code input (time+fuel)
      z.status = .done ∧ factorizationOutput (readOutput z) (sweepOutput S) ∧
        z.fieldOps = s.fieldOps ∧
        z.fieldSpace ≤ max s.fieldSpace (factorFieldBase f.natDegree+2*f.natDegree) := by
  let s := run code input time
  let b := run code input (time+3)
  obtain ⟨path,live',_,fields,ops,space,nats⟩ :=
    sweepGuard_correct code input time entry runBody finishEntry 0 S.k getGuard pc live r61 r73 r63
  have bpc : b.pc = finishEntry :=
    path.trans (if_neg (by omega : ¬ 2*(S.k+1) ≤ 0))
  have bStored : StoredFactors b f.natDegree S.L := by
    apply stored.transport (nats 74 (by decide) (by decide)) (nats 75 (by decide) (by decide))
    · intro j _
      exact congrFun fields j
    · intro j hj
      have high : 100 ≤ factorNatBase f.natDegree := by unfold factorNatBase; omega
      exact nats j (by omega) (by omega)
  have b60 : b.naturals 60 = f.natDegree := (nats 60 (by decide) (by decide)).trans r60
  have b61 : b.naturals 61 = 0 := (nats 61 (by decide) (by decide)).trans r61
  have b62 : b.naturals 62 = 0 := (nats 62 (by decide) (by decide)).trans r62
  obtain ⟨fuel,done,encoded,fee,room⟩ := bStored.finish_unit code input (time+3)
    finishEntry serializeEntry naturalEntry f S valid unit getHead getFieldHead getFieldCopy
    getFieldHeaders getNatural bpc live' b60 b61 b62
  refine ⟨3+fuel,?_⟩
  rw [← Nat.add_assoc]
  exact ⟨done,encoded,fee.trans ops,room.trans (by rw [show b.fieldSpace=s.fieldSpace from space])⟩

/-- The common stop route needs low coefficients only for a nonunit
residual. A unit state can carry no polynomial data at low addresses. -/
theorem StoredFactors.guard_finish_conditional {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (code : Program) (input : Input F)
    (time entry runBody finishEntry appendEntry serializeEntry naturalEntry : ℕ)
    (f : F[X]) (nonzero : f≠0) (S : DdfState F) (valid : SweepLaw f S)
    (stop : ¬ sweepGuard S)
    (stored : StoredFactors (run code input time) f.natDegree S.L)
    (getGuard : ∀ j<3, code[entry+j]?=(sweepGuardCode entry runBody finishEntry)[j]?)
    (getHead : ∀ j<4, code[finishEntry+j]?=(finishFactorHead finishEntry appendEntry serializeEntry)[j]?)
    (getAppend : ∀ j<27, code[appendEntry+j]?=(appendFactorCode appendEntry serializeEntry)[j]?)
    (getFieldHead : ∀ j<6, code[serializeEntry+j]?=outputFieldHead[j]?)
    (getFieldCopy : ∀ j<8, code[serializeEntry+6+j]?=(copyBankCode (serializeEntry+6))[j]?)
    (getFieldHeaders : ∀ j<7, code[serializeEntry+14+j]?=(outputFieldHeaders naturalEntry)[j]?)
    (getNatural : ∀ j<32, code[naturalEntry+j]?=(serializationTape naturalEntry)[j]?)
    (pc : (run code input time).pc=entry) (live : (run code input time).status=.running)
    (r60 : (run code input time).naturals 60=f.natDegree)
    (r61 : (run code input time).naturals 61=S.f.natDegree)
    (r62 : (run code input time).naturals 62=0) (r63 : (run code input time).naturals 63=1)
    (r73 : (run code input time).naturals 73=S.k)
    (low : S.f ≠ 1 → ∀ j≤S.f.natDegree, (run code input time).fields j=S.f.coeff j) :
    ∃ fuel,
      let s := run code input time
      let z := run code input (time+fuel)
      z.status=.done ∧ factorizationOutput (readOutput z) (sweepOutput S) ∧
        z.fieldOps=s.fieldOps ∧
        z.fieldSpace≤max s.fieldSpace (factorFieldBase f.natDegree+2*f.natDegree) := by
  by_cases unit : S.f = 1
  · have first : code[finishEntry]? = some (.branchNatEq 61 62 serializeEntry (finishEntry+1)) := by
      simpa [finishFactorHead] using getHead 0 (by decide)
    have degree : (run code input time).naturals 61 = 0 := by
      simpa only [unit,natDegree_one] using r61
    exact stored.guard_finish_unit code input time entry runBody finishEntry serializeEntry
      naturalEntry f S valid unit getGuard first getFieldHead getFieldCopy getFieldHeaders
      getNatural pc live r60 degree r62 r63 r73
  · exact stored.guard_finish code input time entry runBody finishEntry appendEntry serializeEntry
      naturalEntry f nonzero S valid stop getGuard getHead getAppend getFieldHead getFieldCopy
      getFieldHeaders getNatural pc live r60 r61 r62 r63 r73 (low unit)

end
end ANTLocal.Ch20.DdfMachine
end




@[expose] public section
namespace ANTLocal.Ch20.DdfMachine

open Polynomial EdFComplexity ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.DistinctDegree ANTLocal.Ch20.FrobeniusMachine ANTLocal.Ch20.FrobeniusMachine.IPTInput

/-- The fixed finish address follows the concrete post-division routing tape.
The initial guard and every later guard run from address 12. -/
def ddfFinishEntry (tail : Program) : ℕ := 324+tail.length

def ddfFixedCode (tail : Program) : Program :=
  let finish := ddfFinishEntry tail
  ddfInitialCode ++ sweepGuardCode 12 15 finish ++ resetPowerCode 15 ++
    ddfDivisionBody 46 324 ++ tail ++ finishFactorHead finish (finish+4) (finish+31) ++
    appendFactorCode (finish+4) (finish+31) ++ outputFieldCode (finish+31) (finish+52) ++
    serializationTape (finish+52)

structure DdfFixedFetch (tail : Program) : Prop where
  init : ∀ i < 12, (ddfFixedCode tail)[i]? = ddfInitialCode[i]?
  guard : ∀ i < 3,
    (ddfFixedCode tail)[12+i]? = (sweepGuardCode 12 15 (ddfFinishEntry tail))[i]?
  reset : ∀ i < 31, (ddfFixedCode tail)[15+i]? = (resetPowerCode 15)[i]?
  division : ∀ i < 278, (ddfFixedCode tail)[46+i]? = (ddfDivisionBody 46 324)[i]?
  dispatch : ∀ i < tail.length, (ddfFixedCode tail)[324+i]? = tail[i]?
  finishHead : ∀ i < 4, (ddfFixedCode tail)[(ddfFinishEntry tail)+i]? = (finishFactorHead (ddfFinishEntry tail) ((ddfFinishEntry tail)+4) ((ddfFinishEntry tail)+31))[i]?
  finishAppend : ∀ i < 27, (ddfFixedCode tail)[(ddfFinishEntry tail)+4+i]? = (appendFactorCode ((ddfFinishEntry tail)+4) ((ddfFinishEntry tail)+31))[i]?
  finishFieldsHead : ∀ i < 6, (ddfFixedCode tail)[(ddfFinishEntry tail)+31+i]? = outputFieldHead[i]?
  finishFieldsCopy : ∀ i < 8, (ddfFixedCode tail)[(ddfFinishEntry tail)+31+6+i]? = (copyBankCode ((ddfFinishEntry tail)+31+6))[i]?
  finishFieldsHeaders : ∀ i < 7, (ddfFixedCode tail)[(ddfFinishEntry tail)+31+14+i]? = (outputFieldHeaders ((ddfFinishEntry tail)+52))[i]?
  finishNaturals : ∀ i < 32, (ddfFixedCode tail)[(ddfFinishEntry tail)+52+i]? = (serializationTape ((ddfFinishEntry tail)+52))[i]?

private theorem fixed_block_fetch (left block right : Program) (addr width : ℕ)
    (offset : left.length = addr) (length : block.length = width) :
    ∀ i < width, (left++block++right)[addr+i]? = block[i]? := by
  intro i hi
  have h := ddf_fetch (left++block++right) left block right 0 (by simp) i (by rwa [length])
  simpa only [Nat.zero_add,offset] using h

/-- The complete fixed tape exposes each exact instruction block at the
addresses used by the separately verified physical routines. -/
theorem ddfFixedCode_fetch (tail : Program) : DdfFixedFetch tail := by
  let p := ddfFinishEntry tail
  let A := ddfInitialCode
  let B := sweepGuardCode 12 15 p
  let C := resetPowerCode 15
  let D := ddfDivisionBody 46 324
  let E := finishFactorHead p (p+4) (p+31)
  let H := appendFactorCode (p+4) (p+31)
  let I := outputFieldHead
  let J := copyBankCode (p+31+6)
  let K := outputFieldHeaders (p+52)
  let L := serializationTape (p+52)
  have shape : ddfFixedCode tail = A++B++C++D++tail++E++H++I++J++K++L := by
    unfold ddfFixedCode outputFieldCode
    simp only [A,B,C,D,E,H,I,J,K,L,p,List.append_assoc]
  have a : A.length = 12 := ddfInitialCode_length
  have b : B.length = 3 := rfl
  have c : C.length = 31 := resetPowerCode_length _
  have d : D.length = 278 := ddfDivisionBody_length _ _
  have e : E.length = 4 := rfl
  have h : H.length = 27 := appendFactorCode_length _ _
  have i : I.length = 6 := rfl
  have j : J.length = 8 := rfl
  have k : K.length = 7 := rfl
  have l : L.length = 32 := rfl
  constructor
  · intro x hx
    have fetch := fixed_block_fetch [] A (B++C++D++tail++E++H++I++J++K++L) 0 12 rfl a x hx
    simpa only [shape,Nat.zero_add,List.nil_append,List.append_assoc] using fetch
  · intro x hx
    have fetch := fixed_block_fetch A B (C++D++tail++E++H++I++J++K++L) 12 3 a b x hx
    simpa only [shape,List.append_assoc] using fetch
  · intro x hx
    have size : (A++B).length=15 := by rw [List.length_append,a,b]
    have fetch := fixed_block_fetch (A++B) C (D++tail++E++H++I++J++K++L) 15 31 size c x hx
    simpa only [shape,List.append_assoc] using fetch
  · intro x hx
    have size : (A++B++C).length=46 := by simp only [List.length_append,a,b,c]
    have fetch := fixed_block_fetch (A++B++C) D (tail++E++H++I++J++K++L) 46 278 size d x hx
    simpa only [shape,List.append_assoc] using fetch
  · intro x hx
    have size : (A++B++C++D).length=324 := by simp only [List.length_append,a,b,c,d]
    have fetch := fixed_block_fetch (A++B++C++D) tail (E++H++I++J++K++L) 324 tail.length size rfl x hx
    simpa only [shape,List.append_assoc] using fetch
  · intro x hx
    have size : (A++B++C++D++tail).length=p := by simp only [List.length_append,a,b,c,d,p,ddfFinishEntry]
    have fetch := fixed_block_fetch (A++B++C++D++tail) E (H++I++J++K++L) p 4 size e x hx
    simpa only [shape,List.append_assoc] using fetch
  · intro x hx
    have size : (A++B++C++D++tail++E).length=p+4 := by simp only [List.length_append,a,b,c,d,e,p,ddfFinishEntry]
    have fetch := fixed_block_fetch (A++B++C++D++tail++E) H (I++J++K++L) (p+4) 27 size h x hx
    simpa only [shape,List.append_assoc] using fetch
  · intro x hx
    have size : (A++B++C++D++tail++E++H).length=p+31 := by
      simp only [List.length_append,a,b,c,d,e,h,p,ddfFinishEntry]
    have fetch := fixed_block_fetch (A++B++C++D++tail++E++H) I (J++K++L) (p+31) 6 size i x hx
    simpa only [shape,List.append_assoc] using fetch
  · intro x hx
    have size : (A++B++C++D++tail++E++H++I).length=p+31+6 := by
      simp only [List.length_append,a,b,c,d,e,h,i,p,ddfFinishEntry]
    have fetch := fixed_block_fetch (A++B++C++D++tail++E++H++I) J (K++L) (p+31+6) 8 size j x hx
    simpa only [shape,List.append_assoc] using fetch
  · intro x hx
    have size : (A++B++C++D++tail++E++H++I++J).length=p+31+14 := by
      simp only [List.length_append,a,b,c,d,e,h,i,j,p,ddfFinishEntry]
    have fetch := fixed_block_fetch (A++B++C++D++tail++E++H++I++J) K L (p+31+14) 7 size k x hx
    simpa only [shape,List.append_assoc] using fetch
  · intro x hx
    have size : (A++B++C++D++tail++E++H++I++J++K).length=p+52 := by
      simp only [List.length_append,a,b,c,d,e,h,i,j,k,p,ddfFinishEntry]
    have fetch := fixed_block_fetch (A++B++C++D++tail++E++H++I++J++K) L [] (p+52) 32 size l x hx
    simpa only [shape,List.append_nil,List.append_assoc] using fetch

/-- Representation at the loop guard. Only a degree that will actually be
tested needs a live Frobenius input bank; the finish branch needs the
residual modulus only when that modulus is nonunit. -/
structure DdfReady {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (z : State F) (N : ℕ) (S : DdfState F) : Prop where
  pc : z.pc=12
  live : z.status=.running
  original : z.naturals 60=N
  degree : z.naturals 61=S.f.natDegree
  zero : z.naturals 62=0
  one : z.naturals 63=1
  card : z.naturals 64=Fintype.card F
  resetDegree : sweepGuard S → z.naturals 65=S.f.natDegree
  processed : z.naturals 73=S.k
  modulus : S.f ≠ 1 → ∀ i ≤ S.f.natDegree, z.fields i=S.f.coeff i
  base : sweepGuard S → ∀ i < S.f.natDegree, z.fields (S.f.natDegree+1+i)=S.h.coeff i
  reduced : sweepGuard S → S.h.natDegree < S.f.natDegree
  stored : StoredFactors z N S.L

section
attribute [local irreducible] run

/-- Canonical input enters the same loop invariant as every completed
physical sweep, with no accumulated factors or charged field operations. -/
theorem ddfFixedCode_initial {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (tail : Program) (D : DdfLoop F) :
    let s := run (ddfFixedCode tail) (polynomialInput [Fintype.card F] [D.f]) 12
    DdfReady s D.f.natDegree (ddfInit D) ∧ s.fieldOps=0 ∧ s.fieldSpace=D.f.natDegree+3 := by
  let s := run (ddfFixedCode tail) (polynomialInput [Fintype.card F] [D.f]) 12
  have initialized : DdfInitialFrame s D.f.natDegree (Fintype.card F) D.f :=
    ddfInitialCode_correct (ddfFixedCode tail) D.f (Fintype.card F) (ddfFixedCode_fetch tail).init
  refine ⟨⟨initialized.pc,initialized.live,initialized.r60,initialized.r61,initialized.r62,
    initialized.r63,initialized.r64,(fun _ => initialized.r65),initialized.r73,?_,?_,?_,?_⟩,
    initialized.ops,initialized.space⟩
  · intro _ i hi
    exact initialized.modulus i (Nat.lt_succ_of_le hi)
  · intro active i hi
    have wide : 2 ≤ D.f.natDegree := active
    exact initialized.base_reduced D.monic rfl wide i hi
  · intro _
    exact sweep_init_reduced D
  · exact StoredFactors.empty s D.f.natDegree initialized.r74 initialized.r75

end

end ANTLocal.Ch20.DdfMachine
end


@[expose] public section
namespace ANTLocal.Ch20.DdfMachine

open Polynomial EdFComplexity ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.DistinctDegree ANTLocal.Ch20.FrobeniusMachine

/-- Registers and buffered data at the post-division dispatch point. The
operation budget already allows for the exact next rebase charge. -/
structure DdfAtDispatch {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (before after : State F) (N : ℕ) (S : DdfState F) : Prop where
  original : after.naturals 60=N
  degree : after.naturals 61=S.f.natDegree
  zero : after.naturals 62=0
  one : after.naturals 63=1
  card : after.naturals 64=Fintype.card F
  resetDegree : after.naturals 65=S.f.natDegree
  processed : after.naturals 73=S.k
  tag : after.naturals 77=S.k+1
  stored : StoredFactors after N S.L
  charge : ∀ t ≤ S.f.natDegree,
    after.fieldOps + 2*t*(S.f.natDegree-t) ≤ before.fieldOps + 56*S.f.natDegree^2*Nat.size (Fintype.card F)
  space : after.fieldSpace ≤ max before.fieldSpace (11*S.f.natDegree+4)

section
attribute [local irreducible] run

set_option maxHeartbeats 1700000 in
/-- An active guard actually executes reset, binary modular power, polynomial
gcd, normalization and exact division. All previously saved factors are
still available for the following dispatch. -/
theorem ddfFixedCode_divide_measured {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (tail : Program) (input : Input F) (f : F[X]) (nonzero : f ≠ 0) (S : DdfState F) (time : ℕ)
    (ready : DdfReady (run (ddfFixedCode tail) input time) f.natDegree S)
    (valid : SweepLaw f S) (active : sweepGuard S) :
    let code := ddfFixedCode tail
    let v := advancePower (Fintype.card F) S.f S.h
    ∃ fuel powerTime packedTime normalizedTime,
      (run code input time).fieldOps+Nat.size (Fintype.card F)*(8*S.f.natDegree*S.f.natDegree)≤
        (run code input (time+fuel)).fieldOps ∧
      DividedDdfOutcome (run code input powerTime) (run code input packedTime)
        (run code input normalizedTime) (run code input (time+fuel)) 324 S.f.natDegree S.f v ∧
      DdfAtDispatch (run code input time) (run code input (time+fuel)) f.natDegree S := by
  let code := ddfFixedCode tail
  let p := ddfFinishEntry tail
  let d := S.f.natDegree
  let q := Fintype.card F
  let front := run code input time
  let mid := run code input (time+3)
  let powerTime := time+3+resetPowerFuel d q
  let power := run code input powerTime
  have loc := ddfFixedCode_fetch tail
  have enough : 2*(S.k+1) ≤ d := active
  have wide : 2 ≤ d := by omega
  have pos : 0 < d := by omega
  have qpos : 0 < q := Fintype.card_pos
  have gunit : S.f ≠ 1 := by
    intro e
    have z : d=0 := by rw [show d=S.f.natDegree from rfl,e,natDegree_one]
    omega
  have dLe : d ≤ f.natDegree := valid.residual_degree_le nonzero
  obtain ⟨gp,gl,gt,gf,go,gs,gn⟩ :=
    sweepGuard_correct code input time 12 15 p d S.k loc.guard
      ready.pc ready.live ready.degree ready.processed ready.one
  have pc15 : mid.pc=15 := gp.trans (if_pos enough)
  have mn (j : ℕ) (h77 : j ≠ 77) (h78 : j ≠ 78) : mid.naturals j=front.naturals j := gn j h77 h78
  have mfield : mid.fields=front.fields := gf
  have modBank (i : ℕ) (hi : i<d+1) : mid.fields i=S.f.coeff i :=
    (congrFun mfield i).trans (ready.modulus gunit i (Nat.lt_succ_iff.mp hi))
  have baseBank (i : ℕ) (hi : i<d) : mid.fields (d+1+i)=S.h.coeff i :=
    (congrFun mfield _).trans (ready.base active i hi)
  have reset : ResetFrame mid power 15 d q S.f S.h :=
    resetPower_correct code input (time+3) 15 d q S.f S.h pos qpos loc.reset pc15 gl
      ((mn 62 (by decide) (by decide)).trans ready.zero)
      ((mn 63 (by decide) (by decide)).trans ready.one)
      ((mn 64 (by decide) (by decide)).trans ready.card)
      ((mn 65 (by decide) (by decide)).trans (ready.resetDegree active))
      modBank baseBank
  have keepPower (i : ℕ) (hin : 60 ≤ i) (a : i ≠ 67) (b : i ≠ 68) (c : i ≠ 69)
      (x : i ≠ 77) (y : i ≠ 78) : power.naturals i=front.naturals i :=
    (reset.highRegs i hin a b c).trans (mn i x y)
  obtain ⟨finish,packedTime,normalizedTime,floor,finishLe,divided,fields,ops⟩ :=
    ddfDivisionBody_framed_measured code input powerTime 46 324 d S.k S.f S.h loc.division
      wide valid.monic rfl (ready.reduced active) valid.squarefree
      (fun a ia dvd => ((valid.residual_factors a ia).mp dvd).2) valid.power_law reset.pc reset.live
      ((keepPower 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ready.degree)
      reset.regs reset.banks
  let after := run code input finish
  have keep (i : ℕ) (hin : 60 ≤ i) (a : i ≠ 67) (b : i ≠ 68) (c : i ≠ 69)
      (x : i ≠ 77) (y : i ≠ 78) : after.naturals i=front.naturals i :=
    (divided.highRegisters i hin).trans (keepPower i hin a b c x y)
  have old60 := (keep 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ready.original
  have old61 := (keep 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ready.degree
  have old62 := (keep 62 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ready.zero
  have old63 := (keep 63 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ready.one
  have old64 := (keep 64 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ready.card
  have old65 := (keep 65 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (ready.resetDegree active)
  have old73 := (keep 73 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ready.processed
  have tag : after.naturals 77=S.k+1 :=
    (divided.highRegisters 77 (by decide)).trans
      ((reset.highRegs 77 (by decide) (by decide) (by decide) (by decide)).trans gt)
  have stored : StoredFactors after f.natDegree S.L := by
    apply ready.stored.transport
      (keep 74 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (keep 75 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    · intro i hi
      have k : 11*d+4 ≤ i := by unfold factorFieldBase at hi; omega
      exact (fields i k).trans ((reset.highFields i (by omega)).trans (congrFun mfield i))
    · intro i hi
      unfold factorNatBase at hi
      exact keep i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have powerOps : power.fieldOps=front.fieldOps := reset.ops.trans go
  have charge (t : ℕ) (ht : t ≤ d) :
      after.fieldOps+2*t*(d-t) ≤ front.fieldOps+56*d^2*Nat.size q := by
    have h : after.fieldOps+2*t*(d-t) ≤ power.fieldOps+56*d^2*Nat.size q := ops t ht
    rwa [powerOps] at h
  have powerSpace : power.fieldSpace ≤ max front.fieldSpace (11*d+4) := by
    apply reset.space.trans
    rw [show mid.fieldSpace=front.fieldSpace from gs]
    exact max_le_max_left _ (by omega)
  have space : after.fieldSpace ≤ max front.fieldSpace (11*d+4) :=
    divided.fieldSpace.trans (max_le powerSpace (le_max_right _ _))
  have readyAfter : DdfAtDispatch front after f.natDegree S :=
    ⟨old60,old61,old62,old63,old64,old65,old73,tag,stored,charge,space⟩
  have startLe : time ≤ finish := (by dsimp [powerTime]; omega : time ≤ powerTime).trans finishLe
  dsimp only
  refine ⟨finish-time,powerTime,packedTime,normalizedTime,?_⟩
  rw [Nat.add_sub_of_le startLe]
  change power.fieldOps+Nat.size q*(8*d*d) ≤ after.fieldOps at floor
  rw [powerOps] at floor
  exact ⟨floor,divided,readyAfter⟩

theorem ddfFixedCode_divide {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (tail : Program) (input : Input F) (f : F[X]) (nonzero : f ≠ 0) (S : DdfState F) (time : ℕ)
    (ready : DdfReady (run (ddfFixedCode tail) input time) f.natDegree S)
    (valid : SweepLaw f S) (active : sweepGuard S) :
    let code := ddfFixedCode tail
    let v := advancePower (Fintype.card F) S.f S.h
    ∃ fuel powerTime packedTime normalizedTime,
      DividedDdfOutcome (run code input powerTime) (run code input packedTime)
        (run code input normalizedTime) (run code input (time+fuel)) 324 S.f.natDegree S.f v ∧
      DdfAtDispatch (run code input time) (run code input (time+fuel)) f.natDegree S := by
  obtain ⟨k,a,b,c,_,val⟩:=ddfFixedCode_divide_measured tail input f nonzero S time ready valid active
  exact ⟨k,a,b,c,val⟩

end

end ANTLocal.Ch20.DdfMachine
end


@[expose] public section
namespace ANTLocal.Ch20.DdfMachine

open ANTLocal.Computation.FieldRAM

/-- Both quotient paths follow a single common factor-dispatch stage.
The middle instruction chooses between a positive quotient and a unit. -/
def ddfFixedTail (choice : Program) : Program :=
  factorDispatchCode 324 327 354 ++ appendFactorCode 327 354 ++ choice ++
    rebaseAfterDivisionCode 355 12 ++ returnUnitCode 12

structure DdfMiddleFetch (choice : Program) : Prop where
  factor : ∀ i < 3, (ddfFixedCode (ddfFixedTail choice))[324+i]? = (factorDispatchCode 324 327 354)[i]?
  append : ∀ i < 27, (ddfFixedCode (ddfFixedTail choice))[327+i]? = (appendFactorCode 327 354)[i]?
  decideQuotient : ∀ i < choice.length, (ddfFixedCode (ddfFixedTail choice))[354+i]? = choice[i]?
  positive : ∀ i < 83, (ddfFixedCode (ddfFixedTail choice))[355+i]? = (rebaseAfterDivisionCode 355 12)[i]?
  unit : ∀ i < 3, (ddfFixedCode (ddfFixedTail choice))[438+i]? = (returnUnitCode 12)[i]?

private theorem fixed_dispatch_fetch {tail : Program} (left block right : Program)
    (shape : tail = left++block++right) (pc width : ℕ)
    (addr : 324+left.length=pc) (length : block.length=width) :
    ∀ i < width, (ddfFixedCode tail)[pc+i]? = block[i]? := by
  intro i hi
  have fetch := ddfFixedCode_fetch tail
  have seen : ∀ j < (left++block++right).length,
      (ddfFixedCode tail)[324+j]?=(left++block++right)[j]? := by
    simpa only [← shape] using fetch.dispatch
  have data := ddf_fetch (ddfFixedCode tail) left block right 324 seen i (by rwa [length])
  simpa only [addr] using data

/-- Fetch the concrete middle-stage instructions from the fixed tape. -/
theorem ddfFixedCode_middle (choice : Program) (one : choice.length=1) : DdfMiddleFetch choice := by
  let A := factorDispatchCode 324 327 354
  let B := appendFactorCode 327 354
  let C := rebaseAfterDivisionCode 355 12
  let D := returnUnitCode 12
  let tail := ddfFixedTail choice
  have a : A.length=3 := rfl
  have b : B.length=27 := appendFactorCode_length _ _
  have c : C.length=83 := by
    simp only [C,rebaseAfterDivisionCode,List.length_append,rebaseCode_length]
    rfl
  have d : D.length=3 := returnUnitCode_length _
  constructor
  · exact fixed_dispatch_fetch [] A (B++choice++C++D)
      (by simp only [tail,ddfFixedTail,A,B,C,D,List.nil_append,List.append_assoc]) 324 3 rfl a
  · exact fixed_dispatch_fetch A B (choice++C++D)
      (by simp only [tail,ddfFixedTail,A,B,C,D,List.append_assoc]) 327 27 (by rw [a]) b
  · exact fixed_dispatch_fetch (A++B) choice (C++D)
      (by simp only [tail,ddfFixedTail,A,B,C,D,List.append_assoc]) 354 choice.length
      (by simp only [List.length_append,a,b]) rfl
  · exact fixed_dispatch_fetch (A++B++choice) C D
      (by simp only [tail,ddfFixedTail,A,B,C,D,List.append_assoc]) 355 83
      (by simp only [List.length_append,a,b,one]) c
  · exact fixed_dispatch_fetch (A++B++choice++C) D []
      (by simp only [tail,ddfFixedTail,A,B,C,D,List.append_nil,List.append_assoc]) 438 3
      (by simp only [List.length_append,a,b,c,one]) d

end ANTLocal.Ch20.DdfMachine
end


@[expose] public section
namespace ANTLocal.Ch20.DdfMachine

open Polynomial EdFComplexity ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.DistinctDegree

/-- The positive quotient comes back to the caller's live guard. An auxiliary
seed in the degree-two terminal path is immaterial because the guard does
not read it, while an active continuation must hold the exact source base. -/
theorem DdfReady.of_reentered {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {start finish : State F} {N d t k : ℕ} {g seed v : F[X]} {next : DdfState F}
    (reentered : Reentered start finish 12 d t (Fintype.card F) k g seed)
    (stored : StoredFactors finish N next.L)
    (inputDegree : start.naturals 60=N)
    (currentWidth : g.natDegree=t)
    (currentModulus : next.f=g) (processed : next.k=k+1)
    (currentBase : next.h=v %ₘ g)
    (seedExact : sweepGuard next → seed=v) :
    DdfReady finish N next := by
  have width : next.f.natDegree=t := (congrArg natDegree currentModulus).trans currentWidth
  refine ⟨reentered.pc,reentered.live,reentered.oldBound.trans inputDegree,
    reentered.degree.trans width.symm,reentered.zero,reentered.one,reentered.card,
    fun _ => reentered.nextWidth.trans width.symm,reentered.iteration.trans processed.symm,
    ?_,?_,?_,stored⟩
  · intro _ i hi
    rw [width] at hi
    rw [currentModulus]
    exact reentered.banks.modulus i (Nat.lt_succ_of_le hi)
  · intro active i hi
    rw [width] at hi ⊢
    rw [currentBase,←seedExact active]
    exact reentered.banks.base i hi
  · intro active
    rw [width,currentBase,←seedExact active]
    exact reentered.residueDegree

end ANTLocal.Ch20.DdfMachine
end


@[expose] public section
namespace ANTLocal.Ch20.DdfMachine

open Polynomial EdFComplexity ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.DistinctDegree

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The exact quotient and new Frobenius representative agree with the source
iteration, including the branch where no nonunit factor is extracted. -/
theorem division_sweep_data {f : F[X]} {s : DdfState F}
    (valid : SweepLaw f s) (active : sweepGuard s) :
    let q := Fintype.card F
    let v := advancePower q s.f s.h
    let h := gcd s.f (v-X)
    let r := s.f /ₘ h
    let n := ddfStep q s
    h.Monic ∧ r.Monic ∧ v.natDegree < s.f.natDegree ∧
      r.natDegree+h.natDegree=s.f.natDegree ∧ n.f=r ∧
      n.h=v %ₘ r ∧ n.k=s.k+1 ∧
      n.L=s.L++(if h=1 then [] else [(h,s.k+1)]) := by
  unfold sweepGuard at active
  let q := Fintype.card F
  let v := advancePower q s.f s.h
  let h := gcd s.f (v-X)
  let r := s.f /ₘ h
  let n := ddfStep q s
  have spec := advance_gcd_spec s.f s.h s.k valid.monic valid.squarefree
    (fun a ha dvd => ((valid.residual_factors a ha).mp dvd).2) valid.power_law
  change h.Monic ∧ r.Monic ∧ Squarefree h ∧ Squarefree r ∧ h*r=s.f ∧ _ at spec
  obtain ⟨hm,rm,_,_,prod,_⟩ := spec
  have nonunit : s.f≠1 := by
    intro eq
    rw [eq,natDegree_one] at active
    omega
  have dv : v.natDegree<s.f.natDegree := natDegree_modByMonic_lt _ valid.monic nonunit
  have sum : r.natDegree+h.natDegree=s.f.natDegree := by
    rw [Nat.add_comm,←natDegree_mul hm.ne_zero rm.ne_zero,prod]
  have data := sweep_step_data valid
  change n.f=r ∧ n.L=s.L++(if h=1 then [] else [(h,s.k+1)]) ∧
    n.h=(if h=1 then v else v %ₘ r) ∧ n.k=s.k+1 at data
  have base : n.h=v %ₘ r := by
    by_cases one : h=1
    · rw [data.2.2.1,if_pos one]
      have eq : r=s.f := by simp [r,one]
      rw [eq]
      symm
      rw [modByMonic_eq_self_iff valid.monic]
      by_cases hz : v=0
      · simp [hz, degree_eq_natDegree valid.monic.ne_zero]
      · rw [degree_eq_natDegree hz,degree_eq_natDegree valid.monic.ne_zero]
        exact WithBot.coe_lt_coe.mpr dv
    · rw [data.2.2.1,if_neg one]
  exact ⟨hm,rm,dv,sum,data.1,base,data.2.2.2,data.2.1⟩

/-- Resource bound in terms of the original input width for all transient and
stored coefficient cells. -/
def ddfWorkspace (d : ℕ) : ℕ := factorFieldBase d+2*d

theorem ddfWorkspace_bounds (d : ℕ) :
    d+3≤ddfWorkspace d ∧ 11*d+4≤ddfWorkspace d ∧
      ddfWorkspace d≤56*(d+1)^2 := by
  unfold ddfWorkspace factorFieldBase
  refine ⟨by omega,by omega,?_⟩
  have h : 0 ≤ d*d := Nat.zero_le _
  nlinarith

private theorem charge_scale {d n q : ℕ} (le : d≤n) :
    56*d^2*Nat.size q≤56*n^2*Nat.size q := by
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 2))

attribute [local irreducible] run

/-- Discharge the public workspace contract with the run of the supplied tape
once its two concrete guard branches are verified. -/
theorem certify_ddf (code : Program) (D : DdfLoop F)
    (Ready : State F → DdfState F → Prop)
    (init : Ready (run code (polynomialInput [Fintype.card F] [D.f]) 12) (ddfInit D))
    (initOps : (run code (polynomialInput [Fintype.card F] [D.f]) 12).fieldOps=0)
    (initSpace : (run code (polynomialInput [Fintype.card F] [D.f]) 12).fieldSpace=D.f.natDegree+3)
    (next : let input := polynomialInput [Fintype.card F] [D.f]
      ∀ time S, Ready (run code input time) S → SweepLaw D.f S → sweepGuard S →
      ∃ fuel, Ready (run code input (time+fuel)) (ddfStep (Fintype.card F) S) ∧
        (run code input (time+fuel)).fieldOps ≤ (run code input time).fieldOps+
          56*S.f.natDegree^2*Nat.size (Fintype.card F) ∧
        (run code input (time+fuel)).fieldSpace ≤ max (run code input time).fieldSpace
          (ddfWorkspace D.f.natDegree))
    (finish : let input := polynomialInput [Fintype.card F] [D.f]
      ∀ time S, Ready (run code input time) S → SweepLaw D.f S → ¬sweepGuard S →
      ∃ fuel, (run code input (time+fuel)).status=.done ∧
        factorizationOutput (readOutput (run code input (time+fuel))) (sweepOutput S) ∧
        (run code input (time+fuel)).fieldOps=(run code input time).fieldOps ∧
        (run code input (time+fuel)).fieldSpace ≤ max (run code input time).fieldSpace
          (ddfWorkspace D.f.natDegree)) :
    ∃ out factors, factorizationOutput out factors ∧ distinctDegreeDecomposition D.f factors ∧
      ComputesWithWorkspace code (polynomialInput [Fintype.card F] [D.f]) out
        (56*D.f.natDegree^3*Nat.size (Fintype.card F)) (56*(D.f.natDegree+1)^2) := by
  let q := Fintype.card F
  let n := D.f.natDegree
  let input := polynomialInput [q] [D.f]
  let B := 56*n^2*Nat.size q
  let room := ddfWorkspace n
  have step : ∀ time S, Ready (run code input time) S → SweepLaw D.f S → sweepGuard S →
      ∃ fuel, Ready (run code input (time+fuel)) (ddfStep q S) ∧
        (run code input (time+fuel)).fieldOps ≤ (run code input time).fieldOps+B ∧
        (run code input (time+fuel)).fieldSpace ≤ max (run code input time).fieldSpace room := by
    intro time S ready law active
    obtain ⟨fuel,h,ops,space⟩ := next time S ready law active
    exact ⟨fuel,h,ops.trans (Nat.add_le_add_left
      (charge_scale (law.residual_degree_le D.monic.ne_zero)) _),space⟩
  have stop : ∀ time S, Ready (run code input time) S → SweepLaw D.f S → ¬sweepGuard S →
      ∃ fuel, (run code input (time+fuel)).status=.done ∧
        factorizationOutput (readOutput (run code input (time+fuel))) (sweepOutput S) ∧
        (run code input (time+fuel)).fieldOps ≤ (run code input time).fieldOps+0 ∧
        (run code input (time+fuel)).fieldSpace ≤ max (run code input time).fieldSpace room := by
    intro time S ready law inactive
    obtain ⟨fuel,done,out,ops,space⟩ := finish time S ready law inactive
    exact ⟨fuel,done,out,by rw [ops,Nat.add_zero],space⟩
  have used : (ddfInit D).k≤n := Nat.zero_le _
  obtain ⟨time,factors,_,done,out,decomp,ops,space⟩ := sweep_machine code input D.f
    D.monic.ne_zero Ready B 0 room step stop 12 (ddfInit D) init (sweep_init D) used
  refine ⟨readOutput (run code input time),factors,out,decomp,computes_from_final done ?_ ?_⟩
  · have start : (run code input 12).fieldOps=0 := initOps
    rw [start,Nat.zero_add,Nat.add_zero,show (ddfInit D).k=0 from rfl,Nat.sub_zero] at ops
    exact ops.trans (by dsimp [B,n,q]; ring_nf; exact le_rfl)
  · have start : (run code input 12).fieldSpace=n+3 := initSpace
    have cap := ddfWorkspace_bounds n
    have bound : (run code input time).fieldSpace≤ddfWorkspace n := by
      simpa only [start,room,max_eq_right cap.1] using space
    exact bound.trans (cap.2.2.trans (Nat.le_add_left _ _))

end ANTLocal.Ch20.DdfMachine
end


@[expose] public section
namespace ANTLocal.Ch20.DdfMachine

set_option maxRecDepth 4096
open Polynomial EdFComplexity ANTLocal.Computation ANTLocal.Computation.FieldRAM
open ANTLocal.Ch20.DistinctDegree

def ddfTail : Program := ddfFixedTail (quotientDispatchCode 438 355)

/-- The same instruction list over every finite coefficient field. -/
def ddfProgram : Program := ddfFixedCode ddfTail

section
attribute [local irreducible] run

set_option maxHeartbeats 2200000 in
-- Combine the independently measured runs while keeping their clocks symbolic.
/-- The complete live round reaches the same guard, with the source quotient
and output array, including when division leaves a unit. -/
theorem ddfProgram_next_measured {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (input : Input F) (f : F[X]) (nonzero : f ≠ 0) (S : DdfState F) (time : ℕ)
    (ready : DdfReady (run ddfProgram input time) f.natDegree S)
    (valid : SweepLaw f S) (active : sweepGuard S) :
    ∃ fuel, (run ddfProgram input time).fieldOps+Nat.size (Fintype.card F)*(8*S.f.natDegree*S.f.natDegree)≤
      (run ddfProgram input (time+fuel)).fieldOps ∧ DdfReady (run ddfProgram input (time+fuel)) f.natDegree (ddfStep (Fintype.card F) S) ∧
      (run ddfProgram input (time+fuel)).fieldOps ≤ (run ddfProgram input time).fieldOps+
        56*S.f.natDegree^2*Nat.size (Fintype.card F) ∧
      (run ddfProgram input (time+fuel)).fieldSpace ≤
        max (run ddfProgram input time).fieldSpace (ddfWorkspace f.natDegree) := by
  let N := f.natDegree
  let q := Fintype.card F
  let d := S.f.natDegree
  let k := S.k
  let v := advancePower q S.f S.h
  let h := gcd S.f (v-X)
  let r := S.f /ₘ h
  let e := h.natDegree
  let t := r.natDegree
  let n := ddfStep q S
  let s := run ddfProgram input time
  have enough : 2*(k+1) ≤ d := active
  have hd : 2 ≤ d := by omega
  have fit : d ≤ N := valid.residual_degree_le nonzero
  have hq : 0 < q := Fintype.card_pos
  obtain ⟨hMonic,rMonic,vSmall,size,modulus,base,processed,listResult⟩ := division_sweep_data valid active
  have identityList : n.L=S.L++(if h=1 then [] else [(h,k+1)]) := listResult
  have size : t+e=d := size
  have nDegree : n.f.natDegree=t := congrArg natDegree modulus
  have tLe : t ≤ d := by omega
  have widthRoom : 11*d+4 ≤ ddfWorkspace N :=
    (by omega : 11*d+4 ≤ 11*N+4).trans (ddfWorkspace_bounds N).2.1
  have nLaw : SweepLaw f n := sweep_step valid
  have lengthBound : (factorFields n.L).length ≤ 2*(N-t) := by
    have b := nLaw.buffer_bound.2
    change (factorFields n.L).length ≤ 2*(N-n.f.natDegree) at b
    rwa [nDegree] at b
  have factorRoom : factorFieldBase N+(factorFields n.L).length ≤ ddfWorkspace N := by
    unfold ddfWorkspace
    omega
  have codeParts := ddfFixedCode_middle (quotientDispatchCode 438 355) rfl
  obtain ⟨divFuel,powerTime,packedTime,normTime,floor,divided,divReady⟩ :=
    ddfFixedCode_divide_measured ddfTail input f nonzero S time ready valid active
  let dividedTime := time+divFuel
  let dividedState := run ddfProgram input dividedTime
  have divided' : DividedDdfOutcome (run ddfProgram input powerTime) (run ddfProgram input packedTime)
      (run ddfProgram input normTime) dividedState 324 d S.f v := divided
  have divReady' : DdfAtDispatch s dividedState N S := divReady
  clear divided divReady
  have divisionSpace : dividedState.fieldSpace ≤ max s.fieldSpace (ddfWorkspace N) :=
    divReady'.space.trans (max_le_max_left _ widthRoom)
  let appendFuel := factorDispatchFuel e
  let afterAppend := dividedTime+appendFuel
  let routedTime := afterAppend+1
  have stored : FactorDispatchResult dividedState (run ddfProgram input afterAppend) 354 N n.L := by
    rw [identityList]
    exact DividedDdfOutcome.dispatch_correct ddfProgram input dividedTime 324 327 354 N d k S.f v S.L divided'
      valid.monic rfl fit hMonic codeParts.factor codeParts.append divReady'.stored
      divReady'.original divReady'.zero divReady'.one divReady'.tag
  have routeIns : ddfProgram[354]? = (quotientDispatchCode 438 355)[0]? := by
    simpa only [ddfProgram,ddfTail,Nat.add_zero] using codeParts.decideQuotient 0 (by decide)
  have dispatched : FactorDispatchResult dividedState (run ddfProgram input routedTime)
      (if t=0 then 438 else 355) N n.L :=
    stored.route_correct ddfProgram input dividedTime afterAppend 354 438 355 N d e t n.L routeIns
      divided'.degree divReady'.degree size
  by_cases unit : t=0
  · have route : FactorDispatchResult dividedState (run ddfProgram input routedTime) 438 N n.L := by
      simpa only [if_pos unit] using dispatched
    have reg (a : ℕ) (hi : a < 49 ∨ 60 ≤ a ∧ a ≤ 73 ∨ a=77) :
        (run ddfProgram input routedTime).naturals a=dividedState.naturals a :=
      route.fixedNats a (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
    obtain ⟨pc,live,zeroDegree,count,fields,ops,space,nats⟩ :=
      returnUnit_correct ddfProgram input routedTime 438 12 k codeParts.unit
        route.pc route.live ((reg 62 (by decide)).trans divReady'.zero)
        ((reg 77 (by decide)).trans divReady'.tag)
    let endTime := routedTime+3
    let z := run ddfProgram input endTime
    have newZero : n.f.natDegree=0 := nDegree.trans unit
    have newUnit : n.f=1 := nLaw.monic.natDegree_eq_zero.mp newZero
    have inactive : ¬sweepGuard n := by
      unfold sweepGuard
      rw [newZero]
      omega
    have endStored : StoredFactors z N n.L := route.stored.transport
      (nats 74 (by decide) (by decide)) (nats 75 (by decide) (by decide))
      (fun i _ => congrFun fields i)
      (fun i hi => by unfold factorNatBase at hi; exact nats i (by omega) (by omega))
    have remained (i : ℕ) (hi : i < 49 ∨ 60 ≤ i ∧ i ≤ 73 ∨ i=77) (w : i ≠ 61) (k' : i ≠ 73) :
        z.naturals i=dividedState.naturals i :=
      (nats i w k').trans (reg i hi)
    have nextReady : DdfReady z N n :=
      ⟨pc,live,(remained 60 (by decide) (by decide) (by decide)).trans divReady'.original,
        zeroDegree.trans newZero.symm,(remained 62 (by decide) (by decide) (by decide)).trans divReady'.zero,
        (remained 63 (by decide) (by decide) (by decide)).trans divReady'.one,
        (remained 64 (by decide) (by decide) (by decide)).trans divReady'.card,
        fun go => (inactive go).elim, count.trans processed.symm,
        fun notUnit => (notUnit newUnit).elim, fun go => (inactive go).elim,
        fun go => (inactive go).elim, endStored⟩
    have endOps : z.fieldOps ≤ s.fieldOps+56*d^2*Nat.size q := by
      have cost : dividedState.fieldOps + 2*0*(d-0) ≤ s.fieldOps+56*d^2*Nat.size q :=
        divReady'.charge 0 (Nat.zero_le _)
      rw [show z.fieldOps=dividedState.fieldOps from ops.trans route.charge]
      simpa only [Nat.mul_zero,Nat.zero_mul,Nat.add_zero] using cost
    have endSpace : z.fieldSpace ≤ max s.fieldSpace (ddfWorkspace N) :=
      space.le.trans (route.space.trans (max_le divisionSpace (factorRoom.trans (le_max_right _ _))))
    have tick : time+(divFuel+appendFuel+1+3)=endTime := by
      dsimp [endTime,routedTime,afterAppend,dividedTime]
      omega
    exact ⟨divFuel+appendFuel+1+3,by rw [tick]; exact ⟨floor.trans (run_charge_mono ddfProgram input (show time+divFuel≤endTime by dsimp only [endTime,routedTime,afterAppend,dividedTime];omega)),nextReady,endOps,endSpace⟩⟩
  · have route : FactorDispatchResult dividedState (run ddfProgram input routedTime) 355 N n.L := by
      simpa only [if_neg unit] using dispatched
    let seed := ddfFollowSeed dividedState d v
    have hseed : seed.natDegree < d ∧ ∀ i < d, dividedState.fields (3*d+1+i)=seed.coeff i :=
      DividedDdfOutcome.followSeed divided' hd vSmall
    have qBank (i : ℕ) (hi : i < t+1) : dividedState.fields (10*d+2+e+i)=r.coeff i := by
      have bound : i < d+1-e := by omega
      have bank : dividedState.fields (10*d+2+(e+i))=r.coeff i := divided'.quotient i bound
      simpa only [Nat.add_assoc] using bank
    obtain ⟨reentered,finalStored,ops,space⟩ :=
      route.reenter_correct ddfProgram input dividedTime routedTime 355 12 N d t q k e r seed n.L
        fit (Nat.pos_of_ne_zero unit) hq hseed.1 rMonic rfl size divided'.degree divided'.scratch
        qBank hseed.2 divReady'.degree divReady'.zero divReady'.one divReady'.card divReady'.tag codeParts.positive
    let fuel := reenterFuel d t q
    let endTime := routedTime+fuel
    let z := run ddfProgram input endTime
    have routOrig : (run ddfProgram input routedTime).naturals 60=N :=
      (route.fixedNats 60 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans divReady'.original
    have seedExact (go : sweepGuard n) : seed=v := by
      unfold sweepGuard at go
      rw [show n.k=k+1 from processed,nDegree] at go
      apply followSeed_eq_of_live_guard dividedState d t k v tLe
      omega
    have nextReady : DdfReady z N n :=
      DdfReady.of_reentered reentered finalStored routOrig rfl modulus processed base seedExact
    have endOps : z.fieldOps ≤ s.fieldOps+56*d^2*Nat.size q := by
      rw [show z.fieldOps=dividedState.fieldOps+2*t*(d-t) from ops]
      exact divReady'.charge t tLe
    have endSpace : z.fieldSpace ≤ max s.fieldSpace (ddfWorkspace N) :=
      space.trans (max_le divisionSpace (factorRoom.trans (le_max_right _ _)))
    have tick : time+(divFuel+appendFuel+1+fuel)=endTime := by
      dsimp [endTime,routedTime,afterAppend,dividedTime]
      omega
    exact ⟨divFuel+appendFuel+1+fuel,by rw [tick]; exact ⟨floor.trans (run_charge_mono ddfProgram input (show time+divFuel≤endTime by dsimp only [endTime,routedTime,afterAppend,dividedTime];omega)),nextReady,endOps,endSpace⟩⟩

theorem ddfProgram_next {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (input : Input F) (f : F[X]) (nonzero : f ≠ 0) (S : DdfState F) (time : ℕ)
    (ready : DdfReady (run ddfProgram input time) f.natDegree S)
    (valid : SweepLaw f S) (active : sweepGuard S) :
    ∃ fuel, DdfReady (run ddfProgram input (time+fuel)) f.natDegree (ddfStep (Fintype.card F) S) ∧
      (run ddfProgram input (time+fuel)).fieldOps ≤ (run ddfProgram input time).fieldOps+
        56*S.f.natDegree^2*Nat.size (Fintype.card F) ∧
      (run ddfProgram input (time+fuel)).fieldSpace ≤
        max (run ddfProgram input time).fieldSpace (ddfWorkspace f.natDegree) := by
  obtain ⟨k,_,val⟩:=ddfProgram_next_measured input f nonzero S time ready valid active
  exact ⟨k,val⟩

theorem ddfProgram_finish {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (input : Input F) (f : F[X]) (nonzero : f ≠ 0) (S : DdfState F) (time : ℕ)
    (ready : DdfReady (run ddfProgram input time) f.natDegree S)
    (valid : SweepLaw f S) (inactive : ¬sweepGuard S) :
    ∃ fuel, (run ddfProgram input (time+fuel)).status=.done ∧
      factorizationOutput (readOutput (run ddfProgram input (time+fuel))) (sweepOutput S) ∧
      (run ddfProgram input (time+fuel)).fieldOps=(run ddfProgram input time).fieldOps ∧
      (run ddfProgram input (time+fuel)).fieldSpace ≤
        max (run ddfProgram input time).fieldSpace (ddfWorkspace f.natDegree) := by
  let p := ddfFinishEntry ddfTail
  have fetch := ddfFixedCode_fetch ddfTail
  have gAppend : ∀ j < 27, ddfProgram[(p+4)+j]?=(appendFactorCode (p+4) (p+31))[j]? :=
    fetch.finishAppend
  exact ready.stored.guard_finish_conditional ddfProgram input time 12 15 p (p+4) (p+31) (p+52)
    f nonzero S valid inactive fetch.guard fetch.finishHead gAppend fetch.finishFieldsHead
    fetch.finishFieldsCopy fetch.finishFieldsHeaders fetch.finishNaturals ready.pc ready.live
    ready.original ready.degree ready.zero ready.one ready.processed ready.modulus

end

/-- Run the fixed tape from the source polynomial encoding to the completed
book-order decomposition, with the charged field-operation and workspace bounds. -/
theorem ddfProgram_correct {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (D : DdfLoop F) :
    ∃ out factors, factorizationOutput out factors ∧ distinctDegreeDecomposition D.f factors ∧
      ComputesWithWorkspace ddfProgram (polynomialInput [Fintype.card F] [D.f]) out
        (56*D.f.natDegree^3*Nat.size (Fintype.card F)) (56*(D.f.natDegree+1)^2) := by
  let input := polynomialInput [Fintype.card F] [D.f]
  obtain ⟨ready,zeroCharge,space⟩ := ddfFixedCode_initial ddfTail D
  exact certify_ddf ddfProgram D (fun z S => DdfReady z D.f.natDegree S) ready zeroCharge space
    (fun time S a h work => ddfProgram_next input D.f D.monic.ne_zero S time a h work)
    (fun time S a h stop => ddfProgram_finish input D.f D.monic.ne_zero S time a h stop)

end ANTLocal.Ch20.DdfMachine
end


@[expose] public section
open Polynomial ANTLocal.Computation

namespace ANTLocal.Ch20
/-- The fixed machine halts with the encoded distinct-degree factorization
using a cubic number of field operations and bounded workspace. -/
theorem distinct_degree_factorization_algorithm :
    ∃ (code : FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F],
      ∀ f : F[X], f.Monic → Squarefree f → 0 < f.natDegree →
        ∃ (out : FieldRAM.Output F) (factors : List (F[X] × ℕ)),
          factorizationOutput out factors ∧ distinctDegreeDecomposition f factors ∧
          FieldRAM.ComputesWithWorkspace code (polynomialInput [Fintype.card F] [f]) out
            (C*f.natDegree^3*Nat.size (Fintype.card F)) (C*(f.natDegree+1)^2) := by
  refine ⟨DdfMachine.ddfProgram,56,by decide,?_⟩
  intro F _ _ f monic squarefree positive
  classical
  let D : EdFComplexity.DdfLoop F := ⟨f,monic,squarefree,positive⟩
  exact DdfMachine.ddfProgram_correct D

end ANTLocal.Ch20
end
