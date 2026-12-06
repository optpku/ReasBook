/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFBothProducts
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFCollection
open SEFProduct
open CRT.BitRAM (NaturalWord)
open AntStatements.Ch15 AntStatements.Ch15.SEFParityRows
open ANTLocal.IntRAM (Memory)

abbrev bookRows (y:ℕ) := Fin ((sourceSEFFactorBase y).card+2)
abbrev bookPrimes (y:ℕ) := Fin (sourceSEFFactorBase y).card
def rowSet {n y:ℕ} [NeZero n] (d:(ZMod n)ˣ) (r:bookRows y → (ZMod n)ˣ) := relationSupport d (fun i=>(r i)^2)
def rootsData {n y:ℕ} [NeZero n] (d:(ZMod n)ˣ) (r:bookRows y → (ZMod n)ˣ) := tagged (rowSet d r) (fun i=>(r i).val.val)
def primeData {n y:ℕ} [NeZero n] (d:(ZMod n)ˣ) (r:bookRows y → (ZMod n)ˣ) := columnValues d r (rowSet d r)
def rowVal {n y:ℕ} [NeZero n] (d:(ZMod n)ˣ) (r:bookRows y → (ZMod n)ˣ) (i:bookRows y) (j:bookPrimes y):ℕ:=
  ((r i^2*d:(ZMod n)ˣ):ZMod n).val.factorization (sourceSEFPrimeAt y j)

theorem card_roots {n y:ℕ} [NeZero n] (d:(ZMod n)ˣ) (r:bookRows y → (ZMod n)ˣ):
    (rootsData d r).length=rowCount y:=by rw [rowCount_eq];simp [rootsData,tagged]
theorem card_primes {n y:ℕ} [NeZero n] (d:(ZMod n)ˣ) (r:bookRows y → (ZMod n)ˣ):
    (primeData d r).length=primeCount y:=by rw [count_eq];simp [primeData,columnValues]

theorem rowVal_le {n y w:ℕ} [NeZero n] (valid:SourceSEFValid n y) (fit:n ≤ 2^w) (d:(ZMod n)ˣ) (r:bookRows y → (ZMod n)ˣ)
    (i:bookRows y) (j:bookPrimes y):rowVal d r i j ≤ w:=by
  have prime:=(Finset.mem_filter.mp (sourceSEFPrimeAt_mem y j)).2
  exact Nat.factorization_le_of_le_pow ((ZMod.val_lt _).le.trans (fit.trans (Nat.pow_le_pow_left prime.two_le _)))

theorem rowVal_coef {n y:ℕ} [NeZero n] (d:(ZMod n)ˣ) (r:bookRows y → (ZMod n)ˣ) (i:bookRows y) (j:bookPrimes y):
    coefficient n y (r i).val.val d.val.val j.val=rowVal d r i j:=by
  have h:j.val < (primeList y).length:=by simpa [primeList] using j.isLt
  simp [coefficient,h,rowVal,primeList,pow_two,ZMod.val_mul]

structure BookArchive {n y:ℕ} [NeZero n] (w t mask:ℕ) (d:(ZMod n)ˣ) (r:bookRows y → (ZMod n)ˣ) (m:Memory) : Prop where
  chosen: ∀ i:bookRows y, m (mask+i.val)=1 ↔ i∈rowSet d r
  root: ∀ i:bookRows y, NaturalWord m (roots t y+i.val*w) w (r i).val.val
  value: ∀ i:bookRows y, ∀ j:bookPrimes y,m (exponents t y+j.val+i.val*columns y)=(rowVal d r i j:ℤ)
  prime: ∀ j:bookPrimes y,m (t+j.val)=(sourceSEFPrimeAt y j:ℤ)

theorem sums_bound {n y w:ℕ} [NeZero n] (valid:SourceSEFValid n y) (fit:n ≤ 2^w) (d:(ZMod n)ˣ)
    (r:bookRows y → (ZMod n)ˣ) (j:bookPrimes y):
    SEFCollection.weighted (tagged (rowSet d r) (fun i=>rowVal d r i j)) ≤ rowCount y*w:=by
  rw [tag_sum]
  calc _  ≤  ∑ _ ∈ rowSet d r,w := Finset.sum_le_sum (fun i _=>rowVal_le valid fit d r i j)
       _ = (rowSet d r).card*w:=by simp
       _  ≤  rowCount y*w:=by apply Nat.mul_le_mul_right;rw [rowCount_eq];simpa using Finset.card_le_univ (rowSet d r)

/-- Turn the exact physical rows, exponent matrix, prime table and
computed witness into both operands of the extraction tape. -/
theorem bookData {n y:ℕ} [NeZero n] (valid:SourceSEFValid n y) (w t mask B:ℕ) (d:(ZMod n)ˣ) (r:bookRows y → (ZMod n)ˣ) (m:Memory)
    (fit:n ≤ 2^w) (top:binaryStop w ≤ t) (mt:matrix t y w ≤ mask) (mc:mask+rowCount y ≤ flags t y w)
    (cap:flags t y w ≤ B) (arc:BookArchive w t mask d r m):
    ProductData n w B (roots t y) mask (exponents t y) t (rootsData d r) (primeData d r) m:=by
  let rs:=rootsData d r
  let cs:=primeData d r
  let J:=rowSet d r
  have len:rs.length=rowCount y:=card_roots d r
  have klen:cs.length=primeCount y:=card_primes d r
  have srcLen:rs.length=(sourceSEFFactorBase y).card+2:=len.trans (rowCount_eq y)
  have srcK:cs.length=(sourceSEFFactorBase y).card:=klen.trans (count_eq y)
  have expT:t ≤ exponents t y:=by dsimp [exponents];omega
  have rootT:exponents t y ≤ roots t y:=by dsimp [roots];omega
  have matT:roots t y+rowCount y*w=matrix t y w:=rfl
  have fc:matrix t y w ≤ flags t y w:=by dsimp [flags];omega
  change ProductData n w B _ mask _ t rs cs m
  refine ⟨by omega,by omega,by omega,top,by rw [len];omega,by rw [len];omega,?_,by rw [klen];dsimp [exponents] at expT;dsimp [exponents] at rootT;omega,?_,?_,?_⟩
  · rw [len,klen]
    have h:exponents t y+primeCount y+rowCount y*(primeCount y+1) ≤ roots t y:=by dsimp [roots,columns];rw [Nat.add_mul,one_mul];omega
    omega
  · change selectedCount (tagged J _) ≤ B;rw [tag_card]
    have h:J.card ≤ (sourceSEFFactorBase y).card+2:=by simpa using Finset.card_le_univ J
    omega
  · intro i hi
    let idx:bookRows y:=⟨i,srcLen ▸ hi⟩
    have row:rs[i]=(decide (idx∈J),(r idx).val.val):=by simp only [rs,rootsData,tagged,J,idx,List.getElem_ofFn]
    rw [row];simpa [J,idx] using And.intro (arc.chosen idx) (And.intro (arc.root idx) ((r idx).val.val_lt))
  · intro j hj
    let col:bookPrimes y:=⟨j,srcK ▸ hj⟩
    have row:cs[j]=(sourceSEFPrimeAt y col,tagged J (fun i=>rowVal d r i col)):=by simp [cs,primeData,columnValues,J,col,rowVal]
    rw [row]
    have p:=Finset.mem_filter.mp (sourceSEFPrimeAt_mem y col)
    refine ⟨arc.prime col,(Nat.lt_succ_iff.mp (Finset.mem_range.mp p.1)).trans_lt (factorBase_lt valid),?_,
      (sums_bound valid fit d r col).trans (by omega),?_⟩
    · rw [srcLen];simp [tagged]
    · intro i hi
      have lt:i < (sourceSEFFactorBase y).card+2:=by simpa only [tagged,List.length_ofFn] using hi
      let idx:bookRows y:=⟨i,lt⟩
      have val:(tagged J (fun i=>rowVal d r i col))[i]=(decide (idx∈J),rowVal d r idx col):=by simp only [tagged,idx,List.getElem_ofFn]
      rw [val,klen]
      exact ⟨by simpa [J,idx] using arc.chosen idx,arc.value idx col⟩
end ANTLocal.Ch15.SEFCollection
