/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFShiftedProduct
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SmoothRelationTrial
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.SourceSEFAlgebra
import Mathlib.Tactic

/-! Run both modular products on the sampled root and the current shift.
The same program sends the shifted residue through a full factor-base
trial and returns the exact exponent row required by SEF. -/
@[expose] public section
namespace ANTLocal.Ch15.SEFProduct
open ANTLocal.IntRAM ANTLocal.SmoothRelations
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.ExtendedEuclid (occurs_seq)
open CRT.BitRAM CRT.BinaryMerge
open SmoothTrialDivision AntStatements.Ch15

def candidateBlock := seq (call true) (call false)
def candidateTicks (w : ℕ) := (7+productTicks w)+(7+productTicks w)

set_option maxHeartbeats 1200000 in
theorem candidate_run (P : Program) (pc w B α δ n : ℕ) (m : Memory)
    (loc : Occurs P pc candidateBlock) (physical : Ports m w)
    (a : NaturalWord m (bank w 0) (2*w) α) (d : NaturalWord m (bank w 1) (2*w) δ)
    (modulus : NaturalWord m (bank w 5) w n) (pos : 0<n) (width : 0<w)
    (space : 2*n ≤ 2^w) (smallA : α<n) (smallD : δ<n)
    (heap : BinaryHeap (binaryStop w) m) (safe : StoreBound B m) (room : binaryStop w ≤ B) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+306,z⟩ (candidateTicks w) B ∧
      NaturalWord z (bank w 3) w ((α*α%n)*δ%n) ∧ BinaryHeap (binaryStop w) z ∧
      Ports z w ∧ ∀ i, 187 ≤ i → (i<bank w 2 ∨ bank w 5 ≤ i) → z i=m i := by
  obtain ⟨s0,s1⟩ := occurs_seq (a:=call true) loc rfl
  obtain ⟨u,p,square,h1,p1,fr1⟩ := call_run P pc w B α α n m true s0 physical
    (a.fit_narrow (by omega) (smallA.trans modulus.fits)) a modulus pos width space smallA smallA heap safe room
  have carry (i : ℕ) (hi : 187 ≤ i) (out : i<bank w 2 ∨ bank w 5 ≤ i) : u i=m i := by
    apply fr1 i hi <;> (norm_num [destO,bank] at out ⊢ <;> omega)
  have d' : NaturalWord u (bank w 1) (2*w) δ := d.transport fun i hi =>
    carry _ (by dsimp [bank];omega) (.inl (by dsimp [bank];omega))
  have n' : NaturalWord u (bank w 5) w n := modulus.transport fun i _ =>
    carry _ (by dsimp [bank];omega) (.inr (by omega))
  have bounded := Nat.mod_lt (α*α) pos
  obtain ⟨z,path,val,h2,p2,fr2⟩ := call_run P (pc+153) w B (α*α%n) δ n u false s1 p1
    (square.fit_narrow (by omega) (bounded.trans modulus.fits)) d' n' pos width space bounded smallD h1 (boundedPath_final p) room
  refine ⟨z,boundedPath_trans p path,val.fit_narrow (by omega) ((Nat.mod_lt _ pos).trans modulus.fits),h2,p2,?_⟩
  intro i hi away
  apply Eq.trans (fr2 i hi ?_ ?_) (carry i hi away) <;> (norm_num [destO,bank] at away ⊢ <;> omega)

def scanMoves : List (ℕ×ℕ) := [(6,193),(7,192),(8,196),(11,198),(12,199),(13,200)]
def scanBlock := seq (controlTape (copyWrites scanMoves)) relationTrial
def shiftedTrial := seq candidateBlock scanBlock

def primeList (y : ℕ) := List.ofFn (sourceSEFPrimeAt y)
theorem primeList_spec (y : ℕ) : (primeList y).Nodup ∧ ∀ p, p∈primeList y ↔ p.Prime ∧ p≤y := by
  classical
  have enumerates : ∀ p, p∈primeList y ↔ p∈ sourceSEFFactorBase y := by
    intro p
    simp only [primeList,List.mem_ofFn]
    change p ∈ Set.range ((sourceSEFFactorBase y).orderEmbOfFin rfl) ↔ _
    rw [Finset.range_orderEmbOfFin];rfl
  refine ⟨List.nodup_ofFn_ofInjective ((sourceSEFFactorBase y).orderEmbOfFin rfl).injective,?_⟩
  intro p
  rw [enumerates]
  unfold sourceSEFFactorBase
  simp [and_comm]

theorem shifted_value (n : ℕ) [NeZero n] (a d : (ZMod n)ˣ) :
    (((a^2*d:(ZMod n)ˣ):ZMod n).val) = (a.val.val*a.val.val % n) * d.val.val % n := by
  simp [pow_two,ZMod.val_mul]
end ANTLocal.Ch15.SEFProduct
