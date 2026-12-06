/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLWeightedResult
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLAdaptiveCoefficients
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEDLUnits
open ANTLocal.SmoothRelations
open scoped ENNReal BigOperators Classical

def primeAt (y : ℕ) (i : Fin (primeBase y).card) : ℕ := (primeBase y).orderEmbOfFin rfl i

theorem primeAt_mem (y : ℕ) (i:Fin (primeBase y).card) : primeAt y i∈primeBase y :=
  Finset.orderEmbOfFin_mem ..

def primeUnit (p y:ℕ) [Fact p.Prime] (small:y<p) (i:Fin (primeBase y).card) : (ZMod p)ˣ :=
  ZMod.unitOfCoprime (primeAt y i) (by
    have fact:=Finset.mem_filter.mp (primeAt_mem y i)
    have le := Nat.lt_succ_iff.mp (Finset.mem_range.mp fact.1)
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt fact.2.pos (by omega)) |>.symm)

theorem source_factors {p y : ℕ} [Fact p.Prime] (small:y<p)
    (a:(ZMod p)ˣ) (smooth:Smooth y a.val.val) :
    a=∏ j,primeUnit p y small j ^ a.val.val.factorization (primeAt y j) := by
  classical
  let m:=a.val.val
  let P:=primeBase y
  let E:Fin P.card ↪ ℕ:=(P.orderEmbOfFin rfl).toEmbedding
  have eq (i:Fin P.card): primeAt y i=E i:=rfl
  let f:=fun z=> z ^ m.factorization z
  have prod:(∏i:Fin P.card,f (primeAt y i))=m := by
    simp only [eq]
    calc
      _ = ∏ b ∈ Finset.univ.map E,f b := (Finset.prod_map ..).symm
      _ = ∏ b ∈ P,f b := by rw [show Finset.univ.map E=P from Finset.map_orderEmbOfFin_univ P rfl]
      _ = ∏ b ∈ m.primeFactors,f b := by
        symm
        apply Finset.prod_subset
        · intro b inM
          have pr:=Nat.prime_of_mem_primeFactors inM
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr
            (smooth.2 b pr (Nat.dvd_of_mem_primeFactors inM))),pr⟩
        · intro b _ absent
          change b^m.factorization b=1
          rw [show m.factorization b=0 from Finsupp.notMem_support_iff.mp absent,pow_zero]
      _ = m := (Nat.prod_primeFactors_pow_factorization smooth.1.ne').symm
  apply Units.ext
  change a.val=Units.coeHom (ZMod p) _
  have lift:(m:ZMod p)=a.val:=ZMod.natCast_zmod_val _
  conv_lhs => rw [←lift,←prod,Nat.cast_prod]
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  change (↑(f (primeAt y i)):ZMod p)=((primeUnit p y small i ^ a.val.val.factorization (primeAt y i): (ZMod p)ˣ) : ZMod p)
  simp [f,m,primeUnit]

abbrev Rows (y : ℕ) := Fin ((primeBase y).card+1)
abbrev Cols (y : ℕ) := Fin (primeBase y).card

def exponentMatrix {p:ℕ} (q y:ℕ) (values:Rows y→(ZMod p)ˣ) : Rows y→Cols y→ZMod q :=
  fun i j=>(values i).val.val.factorization (primeAt y j)

def rowIndex {p:ℕ} (q y:ℕ) [Fact q.Prime] (values:Rows y→(ZMod p)ˣ) : Rows y :=
  let A:=exponentMatrix q y values
  let z:=SEDLElim.sweep (SEDLElim.initial A) (List.finRange (primeBase y).card)
  z.free.min' (by obtain ⟨i,h,_⟩:=SEDLElim.kernel (A:=A) (Nat.lt_succ_self _);exact ⟨i,h⟩)

def rowCoeffs {p:ℕ} (q y:ℕ) [Fact q.Prime] (values:Rows y→(ZMod p)ˣ) : Rows y→ZMod q :=
  (SEDLElim.sweep (SEDLElim.initial (exponentMatrix q y values))
    (List.finRange (primeBase y).card)).witness (rowIndex q y values)

theorem selected_row {p:ℕ} (q y:ℕ) [Fact q.Prime] (values:Rows y→(ZMod p)ˣ) :
    rowCoeffs q y values (rowIndex q y values)≠0 ∧
    ∀j, ∑i,rowCoeffs q y values i * exponentMatrix q y values i j = 0 := by
  let A:=exponentMatrix q y values
  let z:=SEDLElim.sweep (SEDLElim.initial A) (List.finRange (primeBase y).card)
  let j:=rowIndex q y values
  have mem:j∈z.free:=Finset.min'_mem ..
  obtain ⟨r,inR,nz,kern,least⟩:=SEDLElim.kernel (A:=A) (Nat.lt_succ_self _)
  have same:j=r:=le_antisymm (Finset.min'_le _ _ inR) (least j mem)
  change z.witness j j≠0 ∧ ∀b,∑i,z.witness j i*A i b=0
  simpa only [same] using And.intro nz kern

attribute [local irreducible] rowCoeffs rowIndex

set_option maxHeartbeats 1600000 in
/-- The conditional failure probability is exactly 1/q for the very
row returned by deterministic elimination on the observed smooth values. -/
theorem selected_failure {p:ℕ} (q y:ℕ) [Fact q.Prime] (law:PMF (Rows y→(ZMod p)ˣ)) :
    (law.bind fun vals=>(PMF.uniformOfFintype (Rows y→ZMod q)).map
      (fun v=>∑i,rowCoeffs q y vals i*v i)) 0=(q:ℝ≥0∞)⁻¹ := by
  let c : (Rows y→(ZMod p)ˣ) → Rows y→ZMod q := rowCoeffs q y
  have nonzero (vals:Rows y→(ZMod p)ˣ) : ∃i,c vals i≠0 := ⟨rowIndex q y vals,(selected_row q y vals).1⟩
  have h:=adaptive_failure (I:=Rows y) q c nonzero law
  have eqDec : (fun (a b:Rows y)=>Classical.propDecidable (a=b)) = instDecidableEqFin ((primeBase y).card+1) := Subsingleton.elim _ _
  rw [eqDec] at h
  exact h

theorem output_of_source_rows {p q y:ℕ} [Fact p.Prime] [Fact q.Prime]
    (γ α:(ZMod p)ˣ) (ord:orderOf γ=q) (hq:q∣p-1) (uniq:¬q^2∣p-1)
    (member:α∈Subgroup.zpowers γ) (small:y<p) (t:Rows y→Trial p q)
    (smooth:∀i,Smooth y (candidate γ α (t i)).val.val) :
    let vals:=fun i=>candidate γ α (t i)
    let c:=rowCoeffs q y vals
    let u:=∑i,c i*(t i).1
    let v:=∑i,c i*(t i).2.1
    v≠0 → DLSuccess γ α q [1,((-u/v).val:ℤ)] := by
  intro vals c u v nv
  apply log_output γ ord hq uniq α member u v nv
  apply weighted_balance c _ _ (exponentMatrix q y vals)
    (fun j=>(unitProjection γ ord hq uniq (primeUnit p y small j)).toAdd)
  · exact fun i=>factor_projection γ α ord hq uniq _ _
      (fun j=>(vals i).val.val.factorization (primeAt y j)) _ (source_factors small (vals i) (smooth i))
  · exact (selected_row q y vals).2
end ANTLocal.Ch15.SEDLUnits
end
