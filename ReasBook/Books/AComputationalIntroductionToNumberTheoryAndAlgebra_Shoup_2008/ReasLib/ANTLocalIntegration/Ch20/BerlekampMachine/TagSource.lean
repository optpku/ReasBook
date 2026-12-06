/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.TagSetup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Algorithm_20_6_2
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Tag
open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine SfdTransfer Handoff

private theorem keep_odd_table {F : Type*} [Field F] (s z : State F) (A H : ℕ) (bs : List (F[X]×ℕ))
    (input : Cells s A H bs) (oo : A%2=1) (oh : H%2=1) (high : 7 ≤ H)
    (nat : ∀ i, 3 ≤ i → z.naturals (2*i+1)=s.naturals (2*i+1))
    (field : ∀ i,z.fields (2*i+1)=s.fields (2*i+1)) : Cells z A H bs := by
  induction bs generalizing A H with
  | nil => trivial
  | cons hd bs ih =>
    rcases hd with ⟨a,k⟩
    obtain ⟨h,kf,data,rest⟩ := input
    have r0 := nat (H/2) (by omega)
    have r1 := nat (H/2+2) (by omega)
    rw [show 2*(H/2)+1=H by omega] at r0
    rw [show 2*(H/2+2)+1=H+4 by omega] at r1
    refine ⟨r0.trans h,r1.trans kf,?_,ih _ _ rest (by omega) (by omega) (by omega)⟩
    intro i hi;have eq := field (A/2+2*i)
    rw [show 2*(A/2+2*i)+1=A+4*i by omega] at eq
    exact eq.trans (data i hi)

theorem length_headers {F : Type*} [Field F] (ps : List (F[X]×ℕ)) : (blockHeaders ps).length=2*ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => change (blockHeaders ps).length+1+1 = 2*(ps.length+1);omega

theorem width_eq {F : Type*} [Field F] (ps : List F[X]) :
    (ps.map polynomialCoefficients).flatten.length=RadicalProduct.widthSum ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (polynomialCoefficients p++(ps.map polynomialCoefficients).flatten).length=p.natDegree+1+RadicalProduct.widthSum ps
    rw [List.length_append,ih];simp only [polynomialCoefficients,List.length_ofFn]

/-- Decode the real B2 return layout in the even bank and the SFD metadata
in the odd bank. Both lists retain their original ordering. -/
theorem of_return {F : Type*} [Field F] [Fintype F] (f : F[X]) (bs : List (F[X]×ℕ))
    (s v t : State F) (e cont cap base C prior : ℕ) (store : OddArchive f bs s e C)
    (enc : Banked base cont cap (fun i => s.naturals (oddCell i)) (fun i => s.fields (oddCell i))
       (withPriorCharge prior v) t) (out : CompleteFactorization (squarefreeProduct bs) (FieldRAM.readOutput v)) :
    ∃ xs : List F[X], xs.prod=squarefreeProduct bs ∧ (∀ p∈xs,p.Monic ∧ Irreducible p) ∧
      xs.Nodup ∧ Source (f.natDegree+1) bs xs t := by
  obtain ⟨ps,⟨headers,fields⟩,valid,pairs,prod⟩ := out
  let xs := ps.map Prod.fst
  have arr : (xs.map polynomialCoefficients).flatten=blockData ps := by simp [xs,List.map_map,Function.comp_def,blockData]
  change (FieldRAM.readOutput v).naturals=blockHeaders ps at headers
  change (FieldRAM.readOutput v).fields=blockData ps at fields
  obtain ⟨n0,n1⟩ : v.naturals 0=2*ps.length ∧ v.naturals 1=(blockData ps).length := by
    exact ⟨(by simpa only [FieldRAM.readOutput,List.length_ofFn,length_headers] using congrArg List.length headers),
      (by simpa only [FieldRAM.readOutput,List.length_ofFn] using congrArg List.length fields)⟩
  have len : xs.length=ps.length := List.length_map ..
  refine ⟨xs,prod,?_,?_,(enc.keptNat 9 (by decide)).trans store.original,
    (enc.keptNat 11 (by decide)).trans store.count,(enc.nat 0).trans (n0.trans (by rw [len])),
    (enc.nat 1).trans (n1.trans (congrArg List.length arr.symm)),?_,?_,?_⟩
  · intro p h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    exact ⟨(valid b hb).1,(valid b hb).2.1⟩
  · change (ps.map Prod.fst).Pairwise _;simpa only [List.pairwise_map] using pairs
  · intro i hi
    have small : 2*i < v.naturals 0 := by omega
    have source := congrArg (fun A : List ℕ => A[2*i]?.getD 0) headers
    simp only [FieldRAM.readOutput,List.getElem?_ofFn,small,dif_pos,Option.getD_some] at source
    have width := header_width ps ⟨i,by omega⟩
    change (blockHeaders ps)[2*i]?.getD 0=ps[i].1.natDegree+1 at width
    rw [show 4+4*i=evenCell (2*i+2) by unfold evenCell;omega,enc.nat]
    exact source.trans (width.trans (by simp only [xs,List.getElem_map]))
  · intro i hi
    have gate : i < (blockData ps).length := by rwa [←arr]
    have low : i < v.naturals 1 := by omega
    have hit := congrArg (fun A : List F => A[i]?.getD 0) fields
    simp only [FieldRAM.readOutput,List.getElem?_ofFn,low,dif_pos,Option.getD_some,
      List.getElem?_eq_getElem gate,Option.getD_some] at hit
    exact (enc.field i).trans (hit.trans (by simp only [xs,blockData,List.map_map,Function.comp_def]))
  · apply keep_odd_table s t _ _ bs (archived_cells f bs s _ _ store) (by omega) (by omega)
      (by unfold archiveNat;omega) enc.keptNat enc.keptField

theorem prime_dimensions {F : Type*} [Field F] (xs : List F[X])
    (good : ∀ p∈xs,p.Monic ∧ Irreducible p) :
    xs.prod.Monic ∧ xs.prod.natDegree=RadicalProduct.degSum xs ∧ xs.length ≤ RadicalProduct.degSum xs ∧
      RadicalProduct.widthSum xs ≤ 2*RadicalProduct.degSum xs := by
  induction xs with
  | nil => simp [RadicalProduct.degSum,RadicalProduct.widthSum]
  | cons p ps ih =>
    obtain ⟨mp,degree,size,width⟩ := ih (fun q h => good q (List.mem_cons_of_mem _ h))
    obtain ⟨pm,pi⟩ := good p (by simp)
    have positive : 0 < p.natDegree := by
      by_contra h
      exact pi.not_isUnit ((eq_one_of_monic_natDegree_zero pm (by omega)) ▸ isUnit_one)
    refine ⟨pm.mul mp,?_,?_,?_⟩
    · rw [List.prod_cons,natDegree_mul pm.ne_zero mp.ne_zero,degree];rfl
    · change ps.length+1 ≤ p.natDegree+RadicalProduct.degSum ps;omega
    · change p.natDegree+1+RadicalProduct.widthSum ps ≤ 2*(p.natDegree+RadicalProduct.degSum ps);omega

theorem tag_positive {F : Type*} [Field F] (p : F[X]) (prime : Irreducible p) (bs : List (F[X]×ℕ))
    (exps : ∀ b∈bs,0 < b.2) (dvd : p∣squarefreeProduct bs) : 0 < multiplicityTag p bs := by
  classical
  induction bs with
  | nil => exact (prime.not_dvd_one dvd).elim
  | cons b bs ih =>
    change p∣b.1*squarefreeProduct bs at dvd
    by_cases d : p∣b.1
    · simpa [multiplicityTag,d] using exps b (by simp)
    · simpa [multiplicityTag,d] using ih (fun q h => exps q (List.mem_cons_of_mem _ h)) ((prime.prime.dvd_mul.mp dvd).resolve_left d)

theorem positive_words {F : Type*} [Field F] (bs : List (F[X]×ℕ)) (positive : ∀ b∈bs,0 < b.2) (i : ℕ)
    (hi : i < (blockHeaders bs).length) : 0 < (blockHeaders bs)[i]?.getD 0 := by
  induction bs generalizing i with
  | nil => simp [blockHeaders] at hi
  | cons b bs ih =>
    change 0 < ((b.1.natDegree+1)::b.2::blockHeaders bs)[i]?.getD 0
    match i with
    | 0 => exact Nat.zero_lt_succ _
    | 1 => exact positive b (by simp)
    | j+2 =>
      exact ih (fun q h => positive q (List.mem_cons_of_mem _ h)) j (by change j+2 < (blockHeaders bs).length+1+1 at hi;omega)
end ANTLocal.Ch20.Berlekamp.Tag
end
