/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFCollectedKernel
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFMachineKernelLaw
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFCollection
open SEFProduct
open AntStatements.Ch15 AntStatements.Ch15.SEFParityRows

theorem count_eq (y:ℕ) : primeCount y=(sourceSEFFactorBase y).card := by simp [primeCount,primeList]
theorem rowCount_eq (y:ℕ) : rowCount y=(sourceSEFFactorBase y).card+2 := by rw [rowCount,count_eq]
theorem columns_eq (y:ℕ) : columns y=(sourceSEFFactorBase y).card+1 := by rw [columns,count_eq]

theorem coefficient_source {n y : ℕ} [NeZero n] (a d : (ZMod n)ˣ) (j : Fin ((sourceSEFFactorBase y).card+1)) :
    (coefficient n y a.val.val d.val.val j.val:ℤ)=sourceSEFRow n y d (a^2) j := by
  refine Fin.lastCases ?_ (fun v=>?_) j
  · simp [coefficient,primeList,sourceSEFRow]
  · have low : v.val<(primeList y).length:=by simpa [primeList] using v.isLt
    simp only [Fin.coe_castSucc,coefficient,dif_pos low,sourceSEFRow,Fin.snoc_castSucc,sourceSEFExponents,shifted_value]
    simp [primeList]

theorem coefficient_le_width {n w : ℕ} (positive : 0<n) (fit : n≤2^w) (width : 0<w) (y a d j:ℕ) :
    coefficient n y a d j≤w := by
  unfold coefficient
  split
  · rename_i h
    have prime:=((primeList_spec y).2 _).mp (List.getElem_mem h)
    exact Nat.factorization_le_of_le_pow ((Nat.mod_lt _ positive).le.trans (fit.trans (Nat.pow_le_pow_left prime.1.two_le _)))
  · omega

theorem selected_cast {n m d e:ℕ} (hn:n=m) (hd:d=e) (nt:d<n) (mt:e<m)
    (a : Fin n→Fin d→ℤ) (b : Fin m→Fin e→ℤ)
    (agree : ∀i j,a i j=b (i.cast hn) (j.cast hd)) (i:Fin n) :
    i∈selectedSupport nt a ↔ i.cast hn∈selectedSupport mt b := by
  subst m;subst e
  have eq : a=b:=funext fun i=>funext fun j=>agree i j
  subst b;rfl

/-- The exact support selected by the physical solver is the source
support used in the established factor-or-failure law. -/
theorem source_mask {n y : ℕ} [NeZero n] (d : (ZMod n)ˣ)
    (r : Fin ((sourceSEFFactorBase y).card+2)→(ZMod n)ˣ) (H:List ℕ) (full:H.length=rowCount y)
    (ar : ∀ i:Fin (rowCount y), H[i.val]'(full.symm ▸ i.isLt)=(r (i.cast (rowCount_eq y))).val.val) (i:Fin (rowCount y)) :
    i∈selectedSupport (show columns y<rowCount y by dsimp [columns,rowCount];omega) (entries n y d.val.val H full) ↔
      i.cast (rowCount_eq y)∈relationSupport d (fun j=>(r j)^2) := by
  apply selected_cast (rowCount_eq y) (columns_eq y)
  intro k j
  simp only [entries,ar]
  exact coefficient_source (r (k.cast (rowCount_eq y))) d (j.cast (columns_eq y))

end ANTLocal.Ch15.SEFCollection
