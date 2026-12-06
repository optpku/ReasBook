/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFRootFold
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFPrimeFold
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFOutputProducts
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFBookMatrix
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEFProduct
open scoped BigOperators

open AntStatements.Ch15 AntStatements.Ch15.SEFParityRows

def tagged {k:ℕ} (J:Finset (Fin k)) (a:Fin k → ℕ):List (Bool×ℕ):=
  List.ofFn fun i=>(decide (i∈J),a i)
def columnValues {n y:ℕ} [NeZero n] (d:(ZMod n)ˣ) (r:Fin ((sourceSEFFactorBase y).card+2) → (ZMod n)ˣ)
    (J:Finset (Fin ((sourceSEFFactorBase y).card+2))):List PrimeColumn:=
  List.ofFn fun j:Fin (sourceSEFFactorBase y).card=>(sourceSEFPrimeAt y j,
    tagged J (fun i=>((r i ^ 2*d:(ZMod n)ˣ):ZMod n).val.factorization (sourceSEFPrimeAt y j)))

theorem selectedCount_sum (xs:List (Bool×ℕ)):selectedCount xs=(xs.map (fun p=>if p.1 then 1 else 0)).sum:=by
  induction xs with
  | nil=>rfl
  | cons p xs ih=>obtain ⟨b,x⟩:=p;cases b  <;> simp_all [selectedCount,Nat.add_comm]

theorem tag_card {k:ℕ} (J:Finset (Fin k)) (a:Fin k → ℕ):selectedCount (tagged J a)=J.card:=by
  rw [selectedCount_sum];simp [tagged,List.sum_ofFn]
theorem tag_sum {k:ℕ} (J:Finset (Fin k)) (a:Fin k → ℕ):SEFCollection.weighted (tagged J a)=∑i∈J,a i:=by
  simp [SEFCollection.weighted,tagged,List.sum_ofFn]

theorem rootValue_cast {n:ℕ} [NeZero n] (x:ℕ) (xs:List (Bool×ℕ)):
    (rootValue n x xs:ZMod n)=(x:ZMod n)*(xs.map fun p=>if p.1 then (p.2:ZMod n) else 1).prod:=by
  induction xs generalizing x with
  | nil=>simp [rootValue]
  | cons p xs ih=>obtain ⟨b,a⟩:=p;cases b  <;> simp [rootValue,ih,mul_assoc]
theorem rootValue_lt {n x:ℕ} (h:x < n) (xs:List (Bool×ℕ)):rootValue n x xs < n:=by
  induction xs generalizing x with
  | nil=>exact h
  | cons p xs ih=>obtain ⟨b,a⟩:=p;cases b  <;> apply ih  <;> first|exact h|exact Nat.mod_lt _ (by omega)

theorem tagged_product {n k : ℕ} [NeZero n] (J:Finset (Fin k)) (r:Fin k → (ZMod n)ˣ):
    (rootValue n 1 (tagged J (fun i=>(r i).val.val)):ZMod n)=∏i∈J,(r i:ZMod n) := by
  simp [rootValue_cast,tagged,List.prod_ofFn]

theorem left_value {n y:ℕ} [NeZero n] (d:(ZMod n)ˣ) (r:Fin ((sourceSEFFactorBase y).card+2) → (ZMod n)ˣ)
    (J:Finset (Fin ((sourceSEFFactorBase y).card+2))):
    let xs:=tagged J (fun i=>(r i).val.val)
    (rootValue n 1 xs*d.val.val^(selectedCount xs/2)%n)=(leftProduct d r J).val.val:=by
  dsimp only
  have h : ((rootValue n 1 (tagged J (fun i=>(r i).val.val))*d.val.val^(selectedCount (tagged J (fun i=>(r i).val.val))/2):ℕ):ZMod n)=(leftProduct d r J).val := by
    rw [Nat.cast_mul,Nat.cast_pow,ZMod.natCast_zmod_val,tagged_product,tag_card]
    simp [leftProduct]
  simpa only [ZMod.val_natCast] using congrArg ZMod.val h

theorem factorValue_cast {n:ℕ} [NeZero n] (x:ℕ) (xs:List PrimeColumn):
    (factorValue n x xs:ZMod n)=(x:ZMod n)*(xs.map fun (p:PrimeColumn)=>(p.1:ZMod n)^(SEFCollection.weighted p.2/2)).prod:=by
  induction xs generalizing x with
  | nil=>simp [factorValue]
  | cons p xs ih=>obtain ⟨a,r⟩:=p;simp [factorValue,ih,mul_assoc]
theorem factorValue_lt {n x:ℕ} (h:x < n) (xs:List PrimeColumn):factorValue n x xs < n:=by
  induction xs generalizing x with
  | nil=>exact h
  | cons p xs ih=>obtain ⟨a,r⟩:=p;exact ih (Nat.mod_lt _ (by omega))

theorem right_value {n y:ℕ} [NeZero n] (valid:SourceSEFValid n y) (d:(ZMod n)ˣ)
    (r:Fin ((sourceSEFFactorBase y).card+2) → (ZMod n)ˣ) (J:Finset (Fin ((sourceSEFFactorBase y).card+2))):
    factorValue n 1 (columnValues d r J)=(rightProduct valid d r J).val.val:=by
  have h:((factorValue n 1 (columnValues d r J):ℕ):ZMod n)=(rightProduct valid d r J).val:=by
    simp [factorValue_cast,columnValues,List.prod_ofFn,tag_sum,rightProduct,sourceSEFPrimeUnit]
  simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (factorValue_lt valid.1 _)] using congrArg ZMod.val h

theorem products_square {n y:ℕ} [NeZero n] (valid:SourceSEFValid n y) (d:(ZMod n)ˣ)
    (r:Fin ((sourceSEFFactorBase y).card+2) → (ZMod n)ˣ) (accepted:∀i,(r i)^2*d ∈ sourceSEFSmoothUnits n y):
    let J:=relationSupport d (fun i=>(r i)^2)
    (leftProduct d r J / rightProduct valid d r J)^2=1 := by
  dsimp only
  rw [← relationGamma_products]
  exact sourceSEF_selected_gamma_sq_eq_one n y valid d r _ (relationSupport_spec d (fun i=>(r i)^2)).2.2 accepted

theorem factorBase_lt {n y:ℕ} (valid:SourceSEFValid n y):y < n:=by
  by_contra! h
  exact valid.2.2.2.2.2 n.minFac (Nat.minFac_prime (by have:=valid.1;omega)) ((Nat.minFac_le (by have:=valid.1;omega)).trans h) n.minFac_dvd
end ANTLocal.Ch15.SEFProduct
