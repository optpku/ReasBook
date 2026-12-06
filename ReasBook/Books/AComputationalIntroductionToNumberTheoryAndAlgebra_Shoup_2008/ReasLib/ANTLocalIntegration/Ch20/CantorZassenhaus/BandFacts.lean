/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.CantorZassenhaus.SfdDdf
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.TagSource
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.CantorZassenhaus
open Polynomial ANTLocal.Computation EDFMachine Berlekamp Berlekamp.Handoff Berlekamp.SfdTransfer

structure Band {F : Type*} [Field F] (g : F[X]) (k : ℕ) : Prop where
  monic : g.Monic
  squarefree : Squarefree g
  positive : 0 < g.natDegree
  index : 0 < k
  fits : k ≤ g.natDegree
  factors : ∀ p : F[X],Irreducible p → p∣g → p.natDegree=k

theorem band_valid {F : Type*} [Field F] {R : F[X]} {bands : List (F[X]×ℕ)}
    (decomp : distinctDegreeDecomposition R bands) (sr : Squarefree R) {b : F[X]×ℕ} (member : b∈bands) :
    Band b.1 b.2 := by
  obtain ⟨mon,proper,k,theory⟩:=decomp.1 b member
  have nonunit : ¬IsUnit b.1 := by
    intro u
    exact proper (eq_one_of_monic_natDegree_zero mon (natDegree_eq_zero_of_isUnit u))
  have dvd : b.1∣R := decomp.2.2 ▸ List.dvd_prod (List.mem_map.mpr ⟨b,member,rfl⟩)
  obtain ⟨p,ip,pg⟩:=WfDvdMonoid.exists_irreducible_factor nonunit mon.ne_zero
  have ea (r) (ir : Irreducible r) (rg : r∣b.1) : r.natDegree=b.2:=((theory r ir).mp rg).2
  have fit : b.2≤b.1.natDegree := ea p ip pg ▸ natDegree_le_of_dvd pg mon.ne_zero
  exact ⟨mon,sr.squarefree_of_dvd dvd,k.trans_le fit,k,fit,ea⟩

theorem band_dimensions {F : Type*} [Field F] (bs : List (F[X]×ℕ))
    (valid : ∀ b∈bs,Band b.1 b.2) :
    let ps:=bs.map Prod.fst
    ps.prod.Monic ∧ ps.prod.natDegree=RadicalProduct.degSum ps ∧
    bs.length≤RadicalProduct.degSum ps ∧
    (blockData bs).length≤2*RadicalProduct.degSum ps := by
  induction bs with
  | nil => simp [RadicalProduct.degSum,blockData]
  | cons b bs ih =>
    obtain ⟨m,d,n,len⟩:=ih (fun b h=>valid b (List.mem_cons_of_mem _ h))
    have head:=valid b (List.mem_cons_self ..)
    change (b.1*(bs.map Prod.fst).prod).Monic ∧
      (b.1*(bs.map Prod.fst).prod).natDegree=b.1.natDegree+RadicalProduct.degSum (bs.map Prod.fst) ∧
      bs.length+1≤b.1.natDegree+RadicalProduct.degSum (bs.map Prod.fst) ∧
      (polynomialCoefficients b.1++blockData bs).length≤2*(b.1.natDegree+RadicalProduct.degSum (bs.map Prod.fst))
    rw [natDegree_mul head.monic.ne_zero m.ne_zero,d,List.length_append]
    have hw : (polynomialCoefficients b.1).length=b.1.natDegree+1 := by simp [polynomialCoefficients]
    have positive:=head.positive
    exact ⟨head.monic.mul m,rfl,by omega,by omega⟩

/-- Debit the single EDF call against the degree of its input band. This
makes the budget telescope even when the accepted factor order is random. -/
theorem band_charge (D d k q tail : ℕ) (hd : d≤D) (hk : k≤d) :
    846*k*d^2*q + 846*D^2*tail*q ≤ 846*D^2*(d+tail)*q := by
  have less : k*d≤D*D:=Nat.mul_le_mul (hk.trans hd) hd
  calc
    _ = 846*(k*d)*d*q+846*D^2*tail*q := by ring
    _ ≤ 846*(D*D)*d*q+846*D^2*tail*q := by gcongr
    _ = _ := by ring

theorem collected_nodup {F : Type*} [Field F] (xs : List F[X]) {R : F[X]} (sr : Squarefree R)
    (product : xs.prod=R) (good : ∀ p∈xs,p.Monic ∧ Irreducible p) : xs.Nodup :=
  squarefree_list_nodup xs (product.symm ▸ sr) (fun p h=>(good p h).2.not_isUnit)

end ANTLocal.Ch20.CantorZassenhaus
