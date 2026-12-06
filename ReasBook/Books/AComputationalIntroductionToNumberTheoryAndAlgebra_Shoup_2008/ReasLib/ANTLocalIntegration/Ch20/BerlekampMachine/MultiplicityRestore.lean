/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Algorithm_20_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Algorithm_20_6_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_5_4_Spec
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Handoff
open Polynomial ANTLocal.Computation UniqueFactorizationMonoid
variable {F : Type*} [Field F]

noncomputable def squarefreeProduct (bs : List (F[X] × ℕ)) := (bs.map Prod.fst).prod

noncomputable def multiplicityTag (p : F[X]) (bs : List (F[X] × ℕ)) : ℕ := by
  classical
  exact ((bs.find? fun b => decide (p ∣ b.1)).map Prod.snd).getD 0

private theorem coprime_blocks (p : F[X]) (bs : List (F[X]×ℕ))
    (h : ∀ b∈bs, IsCoprime p b.1) : IsCoprime p (squarefreeProduct bs) := by
  induction bs with
  | nil => exact isCoprime_one_right
  | cons a rest ih =>
    exact (h a (by simp)).mul_right (ih (fun b hb => h b (by simp [hb])))

private theorem prod_properties (bs : List (F[X]×ℕ))
    (positive : ∀ b∈bs, b.1.Monic ∧ b.1≠1 ∧ Squarefree b.1 ∧ 0<b.2)
    (pair : bs.Pairwise (fun a b => IsCoprime a.1 b.1 ∧ a.2≠b.2)) :
    (squarefreeProduct bs).Monic ∧ Squarefree (squarefreeProduct bs) ∧
      Polynomial.Monic ((bs.map (fun (b : F[X] × ℕ) => b.1^b.2)).prod) := by
  induction bs with
  | nil => simp [squarefreeProduct]
  | cons a tail ih =>
    obtain ⟨ac,ap⟩ := List.pairwise_cons.mp pair
    obtain ⟨hm,_,hs,_⟩ := positive a (by simp)
    obtain ⟨tm,ts,tp⟩ := ih (fun b hb => positive b (by simp [hb])) ap
    exact ⟨hm.mul tm,squarefree_mul_iff.mpr ⟨(coprime_blocks _ _ (fun b hb => (ac b hb).1)).isRelPrime,
      hs,ts⟩,(hm.pow _).mul tp⟩

private theorem prime_occurs (p : F[X]) (hp : Irreducible p) (bs : List (F[X]×ℕ))
    (positive : ∀ b∈bs, 0<b.2) :
    (p∣squarefreeProduct bs ↔ ∃ b∈bs, p∣b.1) ∧
    (p∣(bs.map (fun b => b.1^b.2)).prod ↔ ∃ b∈bs, p∣b.1) := by
  induction bs with
  | nil => simp [squarefreeProduct,hp.not_dvd_one]
  | cons a tail ih =>
    obtain ⟨u,v⟩ := ih (fun b hb => positive b (by simp [hb]))
    have ph : p∣a.1^a.2 ↔ p∣a.1 :=
      ⟨hp.prime.dvd_of_dvd_pow,fun d => d.trans (dvd_pow_self _ (positive a (by simp)).ne')⟩
    simpa only [squarefreeProduct,List.map_cons,List.prod_cons,hp.prime.dvd_mul,ph,
      List.exists_mem_cons_iff,squarefreeProduct] using And.intro (or_congr Iff.rfl u) (or_congr Iff.rfl v)

theorem radical_spec {f : F[X]} (bs : List (F[X]×ℕ)) (sfd : squarefreeDecomposition f bs)
    (pos : 0<f.natDegree) : (squarefreeProduct bs).Monic ∧ Squarefree (squarefreeProduct bs) ∧
      0<(squarefreeProduct bs).natDegree ∧ (squarefreeProduct bs).natDegree ≤ f.natDegree ∧
      ∀ p : F[X], Irreducible p → (p∣squarefreeProduct bs ↔ p∣f) := by
  obtain ⟨each,pairs,full⟩ := sfd
  obtain ⟨monic,sq,pm⟩ := prod_properties bs each pairs
  have divs (p : F[X]) (hp : Irreducible p) : p∣squarefreeProduct bs ↔ p∣f := by
    rw [←full]
    obtain ⟨a,b⟩ := prime_occurs p hp bs (fun z hz => (each z hz).2.2.2)
    exact a.trans b.symm
  have productDvd : squarefreeProduct bs ∣ (bs.map (fun b => b.1^b.2)).prod := by
    clear full pm sq monic divs pos
    induction bs with
    | nil => rfl
    | cons a bs ih =>
      obtain ⟨_,tail⟩ := List.pairwise_cons.mp pairs
      exact mul_dvd_mul (dvd_pow_self a.1 (each a (by simp)).2.2.2.ne')
        (ih (fun b hb => each b (by simp [hb])) tail)
  have bound := natDegree_le_of_dvd (full ▸ productDvd) (full ▸ pm.ne_zero)
  refine ⟨monic,sq,?_,bound,divs⟩
  by_contra! zero
  have one := eq_one_of_monic_natDegree_zero monic (by omega)
  have nonunit : ¬IsUnit f := by intro h;have := natDegree_eq_zero_of_isUnit h;omega
  obtain ⟨p,hp,hpf⟩ := WfDvdMonoid.exists_irreducible_factor nonunit (full ▸ pm.ne_zero)
  exact hp.not_dvd_one (one ▸ (divs p hp).mpr hpf)

-- Only private factor counts require a normalization instance. Match the
-- monic polynomial factorization used by Mathlib for these counts.
attribute [local instance 2000] instNormalizedGCDMonoidOfStrongNormalizedGCDMonoid

open scoped Classical in
private theorem tag_is_count (p : F[X]) (hm : p.Monic) (hp : Irreducible p) (bs : List (F[X]×ℕ))
    (each : ∀ b∈bs, b.1.Monic ∧ b.1≠1 ∧ Squarefree b.1 ∧ 0<b.2)
    (pairs : bs.Pairwise (fun a b => IsCoprime a.1 b.1 ∧ a.2≠b.2)) :
    multiplicityTag p bs = (normalizedFactors ((bs.map fun b => b.1^b.2).prod)).count p := by
  classical
  induction bs with
  | nil => simp [multiplicityTag]
  | cons a tail ih =>
    obtain ⟨distinct,pairTail⟩ := List.pairwise_cons.mp pairs
    have eachT := fun b hb => each b (List.mem_cons_of_mem _ hb)
    obtain ⟨am,_,sq,ep⟩ := each a (by simp)
    obtain ⟨_,_,tm⟩ := prod_properties tail eachT pairTail
    have filter : p ∈ normalizedFactors a.1 ↔ p ∣ a.1 := by
      rw [Polynomial.mem_normalizedFactors_iff am.ne_zero];simp [hp,hm]
    simp only [List.map_cons,List.prod_cons,normalizedFactors_mul (pow_ne_zero _ am.ne_zero) tm.ne_zero,
      normalizedFactors_pow,Multiset.count_add,Multiset.count_nsmul]
    by_cases divides : p∣a.1
    · have ones := Multiset.count_eq_one_of_mem ((squarefree_iff_nodup_normalizedFactors am.ne_zero).mp sq)
        (filter.mpr divides)
      have absent (b) (hb : b ∈ tail) : ¬p∣b.1 := fun d =>
        hp.not_isUnit ((distinct b hb).1.isUnit_of_dvd' divides d)
      have none : p ∉ normalizedFactors ((tail.map fun b => b.1^b.2).prod) := by
        rw [Polynomial.mem_normalizedFactors_iff tm.ne_zero]
        rintro ⟨_,_,dvd⟩
        obtain ⟨b,hb,bad⟩ := (prime_occurs p hp tail (fun z hz => (eachT z hz).2.2.2)).2.mp dvd
        exact absent b hb bad
      simp [multiplicityTag,divides,ones,Multiset.count_eq_zero.mpr none]
    · have zero := Multiset.count_eq_zero.mpr (fun mem => divides (filter.mp mem))
      simpa [multiplicityTag,divides,zero] using ih eachT pairTail


noncomputable def attachMultiplicities (blocks : List (F[X] × ℕ)) (xs : List F[X]) :
    List (F[X] × ℕ) := xs.map fun p => (p,multiplicityTag p blocks)

private theorem prime_in_product {p : F[X]} (hp : Irreducible p) (xs : List F[X]) :
    p∣xs.prod ↔ ∃ q∈xs, p∣q := by
  induction xs with
  | nil => simp [hp.not_dvd_one]
  | cons a bs ih => simp only [List.prod_cons,hp.prime.dvd_mul,List.exists_mem_cons_iff,ih]

/-- The exponent returned by the first dividing SFD block is the original
factor multiplicity, and the retagged output multiplies back to the exact input. -/
theorem restore_complete {f : F[X]} (blocks : List (F[X]×ℕ)) (sfd : squarefreeDecomposition f blocks)
    (pos : 0<f.natDegree) (xs : List F[X]) (prod : xs.prod=squarefreeProduct blocks)
    (good : ∀ p∈xs, p.Monic ∧ Irreducible p) (nodup : xs.Nodup) (out : FieldRAM.Output F)
    (encoded : factorizationOutput out (attachMultiplicities blocks xs)) : FullFactorization f out := by
  classical
  obtain ⟨_,_,_,_,support⟩ := radical_spec blocks sfd pos
  obtain ⟨each,pairs,mprod⟩ := sfd
  have monic : f.Monic := mprod ▸ (prod_properties blocks each pairs).2.2
  let nf := UniqueFactorizationMonoid.normalizedFactors f
  have memb (p : F[X]) : p∈xs ↔ p∈nf := by
    constructor
    · intro hit
      obtain ⟨pm,pi⟩ := good p hit
      exact (Polynomial.mem_normalizedFactors_iff monic.ne_zero).mpr
        ⟨pi,pm,(support p pi).mp (prod ▸ List.dvd_prod hit)⟩
    · intro hit
      obtain ⟨pi,pm,divf⟩ := (Polynomial.mem_normalizedFactors_iff monic.ne_zero).mp hit
      have div := (support p pi).mpr divf
      rw [←prod,prime_in_product pi] at div
      obtain ⟨q,belongs,pq⟩ := div
      obtain ⟨qm,qi⟩ := good q belongs
      exact (eq_of_monic_of_associated pm qm (pi.associated_of_dvd qi pq)).symm ▸ belongs
  have tag (p : F[X]) (hit : p∈xs) : multiplicityTag p blocks=nf.count p := by
    obtain ⟨pm,pi⟩ := good p hit
    simpa only [nf,mprod] using tag_is_count p pm pi blocks each pairs
  refine ⟨attachMultiplicities blocks xs,encoded,?_,?_,?_⟩
  · intro z hz
    obtain ⟨p,hit,rfl⟩ := List.mem_map.mp hz
    exact ⟨(good p hit).1,(good p hit).2,(tag p hit).symm ▸ (Multiset.count_pos.mpr ((memb p).mp hit))⟩
  · simpa [attachMultiplicities,List.pairwise_map] using (show xs.Pairwise (fun a b => a≠b) from nodup)
  · change ((xs.map fun p => (p,multiplicityTag p blocks)).map (fun z => z.1^z.2)).prod=f
    simp only [List.map_map,Function.comp_def]
    rw [←List.prod_toFinset _ nodup]
    have sets : xs.toFinset=nf.toFinset := Finset.ext fun p => by simpa only [List.mem_toFinset,Multiset.mem_toFinset] using memb p
    calc
      ∏ p ∈ xs.toFinset, p ^ multiplicityTag p blocks = ∏ p ∈ xs.toFinset, p^nf.count p :=
        Finset.prod_congr rfl fun p h => congrArg _ (tag p (List.mem_toFinset.mp h))
      _ = nf.prod := by rw [sets,←Finset.prod_multiset_count]
      _ = f := (prod_normalizedFactors_eq monic.ne_zero).trans ((normalize_eq_self_iff_monic monic.ne_zero).mpr monic)

end ANTLocal.Ch20.Berlekamp.Handoff
end
