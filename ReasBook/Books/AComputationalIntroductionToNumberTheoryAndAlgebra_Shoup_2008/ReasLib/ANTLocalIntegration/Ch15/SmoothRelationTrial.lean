/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SmoothAcceptance
import Mathlib.Tactic

/-! A single subroutine tests a positive candidate for smoothness and
writes its factor-base exponents. The final branch reads the binary
cofactor left by successive exact divisions. -/
@[expose] public section
namespace ANTLocal.Ch15.SmoothTrialDivision
open ANTLocal.IntRAM ANTLocal.SmoothRelations
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open CRT.BitRAM (NaturalWord)

def relationCode (pc : ℕ) : Program := factorCode pc ++ unitCode (pc+27)

def relationTrial : Block := ⟨37,fun pc => (relationCode pc).map ANTLocal.RandomIntRAM.Instr.deterministic⟩

private theorem scanAt {P : Program} {pc : ℕ} (loc : Occurs P pc relationTrial) :
    Occurs P pc factorScan := by
  intro i
  have b : i.val < 27 := i.isLt
  have h := loc ⟨i.val,by change i.val < 37;omega⟩
  convert h using 1
  fin_cases i <;> rfl

private theorem testAt {P : Program} {pc : ℕ} (loc : Occurs P pc relationTrial) :
    Occurs P (pc+27) testUnit := by
  intro i
  have b : i.val < 10 := i.isLt
  have h := loc ⟨27+i.val,by change 27+i.val < 37;omega⟩
  rw [show pc+27+i.val=pc+(27+i.val) by omega]
  convert h using 1
  fin_cases i <;> rfl

theorem relationTrial_run (P : Program) (pc B s d w t f a y : ℕ) (ps : List ℕ) (m : Memory)
    (loc : Occurs P pc relationTrial) (safe : StoreBound B m) (ports : FactorPorts m s d w t (t+ps.length) f)
    (pos : 0<a) (sl : 14 ≤ s) (dl : 14 ≤ d) (tl : 14 ≤ t) (fl : 14 ≤ f)
    (sb : s+w ≤ B) (db : d+w ≤ B) (tb : t+ps.length ≤ B) (fb : f+ps.length ≤ B)
    (buffers : s+w ≤ d ∨ d+w ≤ s) (tables : t+ps.length ≤ f ∨ f+ps.length ≤ t)
    (space : ∀ i<ps.length, Apart s d w (t+i) ∧ Apart s d w (f+i))
    (base : ∀ p, p∈ps ↔ p.Prime ∧ p≤y) (nodup : ps.Nodup) (cap : ∀ p∈ps, 2*p ≤ B)
    (table : ∀ i<ps.length, m (t+i)=(ps.getD i 0:ℤ)) (input : NaturalWord m s w a) :
    ∃ z out tmp, BoundedPath P ⟨pc,m⟩ ⟨pc+37,z⟩ (((10*w+11)*(w+1)+7)*ps.length+4*w+5) B ∧
      ((out=s ∧ tmp=d) ∨ (out=d ∧ tmp=s)) ∧
      FactorPorts z out tmp w (t+ps.length) (t+ps.length) (f+ps.length) ∧
      (z 4=1 ↔ Smooth y a) ∧ (z 4=0 ↔ ¬Smooth y a) ∧ NaturalWord z out w (residual a ps) ∧
      (∀ (i : ℕ) (hi : i<ps.length), z (f+i)=(a.factorization ps[i]:ℤ)) ∧
      ∀ j, 14 ≤ j → Apart s d w j → (j<f ∨ f+ps.length ≤ j) → z j=m j := by
  classical
  obtain ⟨u,out,tmp,scan,switch,ctrl,word,exps,fr⟩ := factorScan_run P pc B s d w t f a ps m (scanAt loc)
    safe ports pos sl dl tl fl sb db tb fb buffers tables space (fun p hp => ⟨((base p).mp hp).1,cap p hp⟩) table input
  have bound : 14 ≤ out ∧ out+w ≤ B := by rcases switch with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  have wide : 0<w := by
    by_contra! h
    have e : w=0 := by omega
    have fit := input.fits
    simp [e] at fit
    omega
  obtain ⟨z,walk,flag,keep⟩ := testUnit_run P (pc+27) B out w (residual a ps) u (testAt loc) (boundedPath_final scan)
    ctrl.src ctrl.width (by omega) bound.2 wide word
  have stable (i : ℕ) (high : 5 ≤ i) : z i=u i := keep i (by omega) (by omega) (by omega)
  refine ⟨z,out,tmp,boundedPath_mono (boundedPath_trans scan walk) (by omega),switch,
    ⟨(stable _ (by decide)).trans ctrl.src,(stable _ (by decide)).trans ctrl.dst,(stable _ (by decide)).trans ctrl.width,
      (stable _ (by decide)).trans ctrl.table,(stable _ (by decide)).trans ctrl.finish,(stable _ (by decide)).trans ctrl.output⟩,?_,?_,
    ⟨word.fits,fun i hi => (stable _ (by omega)).trans (word.digits i hi)⟩,?_,
    fun j hj away other => (stable _ (by omega)).trans (fr j hj away other)⟩
  · rw [flag,← residual_one_iff_smooth a y pos ps base]
    split <;> simp_all
  · rw [flag,← residual_one_iff_smooth a y pos ps base]
    split <;> simp_all
  · intro i hi
    rw [stable _ (by omega),exps i hi,powers_eq_factorization a ps nodup]
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]

end ANTLocal.Ch15.SmoothTrialDivision
