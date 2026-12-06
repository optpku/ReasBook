/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.B2RoundProgram
import Mathlib.Tactic

@[expose] public section
open scoped Classical
namespace ANTLocal.Ch20.Berlekamp.RoundProgram
open Polynomial ANTLocal.Computation EDFMachine Machine B2Machine
open RoundVault RoundLoader RoundSource

theorem computes {F : Type*} [Field F] [Fintype F] (r : ℕ) (f : F[X])
    (g : Fin r → F[X]) (c : Fin r → F) (H : Finset F[X])
    (hm : f.Monic) (hs : Squarefree f) (hp : 0<f.natDegree) (hb : ValidBasis f g)
    (parts : B2PartialFactors f H) :
    ∃ (out : FieldRAM.Output F) (result : List F[X]),
      result.Nodup ∧ result.toFinset=b2Iteration (samplePolynomial g c) H ∧
      factorizationOutput out (result.map fun h => (h,1)) ∧
      FieldRAM.ComputesWithWorkspace program (b2RoundInput f g c H) out
        (520*(r*f.natDegree + f.natDegree*(∑ h ∈ H,h.natDegree) +
          Nat.size (Fintype.card F)*(∑ h ∈ H,h.natDegree^2))) (520*(f.natDegree+1)^2) := by
  classical
  let W := f.natDegree+1
  let A := archivedFieldBase W
  let input := b2RoundInput f g c H
  have agenda : BlockAgenda f H.toList :=
    ⟨by simpa using parts.1,fun p inH => ⟨(parts.2.1 p (Finset.mem_toList.mp inH)).1,
       (parts.2.1 p (Finset.mem_toList.mp inH)).2.2⟩⟩
  have rk := r_le_degree hm hs hb
  have linear : 512*W ≤ A := by
    simpa [A,archivedFieldBase] using Nat.mul_le_mul_left (512*W) (show 1≤W from Nat.succ_pos _)
  have shift : A-r+r=A := by dsimp [W] at *;omega
  have rkW : r≤W := rk.trans (Nat.le_succ _)
  have widths (i : ℕ) (hi : i<r) : rowWidth g i ≤ W :=
    (validBasis_row_width hm hp hb i hi).trans (Nat.le_succ _)
  obtain ⟨t,s,p₁,raw⟩ := snapshots f g c H tape sites.vault hm hs hp hb agenda
  have total := fieldSize f g c H agenda
  change input.fields.length=r+rowOffset g W r+f.natDegree+H.card at total
  have entry : HeaderInput f g c H.card s := by
    refine ⟨raw.pc,raw.live,raw.zero,raw.one,raw.vault,raw.width,raw.rank,raw.count,raw.card,?_,?_,?_⟩
    · intro i hi
      change s.naturals (base W+4+i)=_
      rw [Nat.add_assoc,raw.header (4+i) (by omega) (by omega),original_basis_length _ _ _ _ i hi,
        rowWidth_of_lt _ _ hi]
    · intro i j hj
      have next := rowOffset_mono g W (show i.val+1≤r from i.isLt)
      rw [rowOffset_succ] at next
      have bound : r+rowOffset g W i+j < input.fields.length := by omega
      have cell := raw.data _ bound
      change s.fields (A-r+(r+rowOffset g W i+j))=_ at cell
      change s.fields (A+rowOffset g W i+j)=_
      rw [show A+rowOffset g W i+j=A-r+(r+rowOffset g W i+j) by omega,cell]
      exact raw_basis f g c H i j hj
    · intro i
      have fit : i.val < input.fields.length := lt_of_lt_of_le i.isLt (by omega)
      exact (raw.data _ fit).trans (original_sample_coeff f g c H i i.isLt)
  obtain ⟨nt,b,p₂,loaded⟩ := header_run f g c H.card tape s sites.header entry rk
  have poolSource : PoolSource f g c H.toList b := by
    refine ⟨loaded.basis,loaded.draws,(loaded.controls _ (.inl (by decide))).trans raw.vault,
      (loaded.controls _ (.inl (by decide))).trans raw.width,
      (loaded.controls _ (.inl (by decide))).trans raw.rank,?_,?_,?_,?_⟩
    · simpa using (loaded.controls 393 (.inl (by decide))).trans raw.count
    · intro i hi
      have hi' : i<H.card := by simpa using hi
      change b.naturals (base W+4+r+i)=_
      rw [loaded.controls _ (.inr (by change base W≤_;omega)),
        show base W+4+r+i=base W+(4+r+i) by omega,raw.header _ (by omega) (by omega)]
      exact raw_factor_width f g c H i hi
    · intro i hi j hj
      obtain ⟨fit,cell⟩ := raw_factor f g c H i j hi hj
      let k := rowOffset g W r+(fieldPrefix H.toList i).length+j
      have rd := raw.data _ fit
      change s.fields (A-r+(r+rowOffset g W r+(fieldPrefix H.toList i).length+j))=_ at rd
      change b.fields (A+rowOffset g W r+(fieldPrefix H.toList i).length+j)=_
      have outside : drawBase W+r≤A+rowOffset g W r+(fieldPrefix H.toList i).length+j := by
        dsimp only [drawBase];omega
      rw [loaded.outside _ (.inr outside),
        show A+rowOffset g W r+(fieldPrefix H.toList i).length+j =
          A-r+(r+rowOffset g W r+(fieldPrefix H.toList i).length+j) by omega,rd]
      exact cell
    · exact loaded.space.trans (max_le raw.space (archive_fits f.natDegree))
  obtain ⟨pt,m,p₃,ready,mc⟩ := poolLoad_run tape f g c H.toList b sites.pool loaded.here loaded.live
    poolSource agenda rk widths
  obtain ⟨z,zt,p₄,atPass,limit,sample,charge⟩ := dispatch_run f g c H.toList tape m sites.dispatch ready
    (finite_after (p₂.trans p₃) raw.memory) hm hs hp hb agenda
  let elapsed := t+nt+pt+zt
  have path := ((p₁.trans p₂).trans p₃).trans p₄
  have atZ : FieldRAM.run program input elapsed=z := by
    have cont := path.counted 0
    simpa only [Nat.zero_add] using run_of_deterministic_continuation program input 0 elapsed z
      (by simpa only [tape_eq,FieldRAM.run] using cont)
  obtain ⟨final,ps,success⟩ := detRoundTail_afterSample program input elapsed f g c H g positive
    (tape_eq ▸ sites.tail) hs hp agenda (atZ.symm ▸ atPass) (atZ.symm ▸ (by simpa using limit))
    (atZ.symm ▸ sample)
  let endState := FieldRAM.run program input (elapsed+final)
  obtain ⟨nodup,eq,done,output,work,space⟩ := success
  refine ⟨FieldRAM.readOutput endState,ps,nodup,eq,output,elapsed+final,endState.fieldOps,
    endState.fieldSpace,⟨done,rfl,rfl,rfl⟩,?_,?_⟩
  · rw [atZ] at work
    rw [mc,loaded.charge,raw.ops,Nat.zero_add] at charge
    dsimp only [endState]
    simp only [Nat.mul_assoc] at work charge
    omega
  · exact space.trans (Nat.le_add_left _ _)
end ANTLocal.Ch20.Berlekamp.RoundProgram
end
