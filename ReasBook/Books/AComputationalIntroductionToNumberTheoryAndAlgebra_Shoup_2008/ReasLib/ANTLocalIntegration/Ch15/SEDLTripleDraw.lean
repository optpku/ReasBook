/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFProposal
import Mathlib.Tactic
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEDLSampler
open ANTLocal.RandomIntRAM
open ANTLocal.IntRAM (Memory)
open SEFFairWord (result emit live)
open CRT.BitRAM (NaturalWord bit)
attribute [local instance] Classical.propDecidable

abbrev Words (w v:ℕ):=Fin (2^w)×Fin (2^w)×Fin (2^v)
def pairSplit (l h:ℕ):Fin (2^(l+h))≃Fin (2^l)×Fin (2^h):=
  ((finCongr (by rw [Nat.add_comm l h,pow_add])).trans finProdFinEquiv.symm).trans (Equiv.prodComm _ _)
def split3 (w v:ℕ):Fin (2^(w+(w+v)))≃Words w v:=(pairSplit w (w+v)).trans ((Equiv.refl _).prodCongr (pairSplit w v))

theorem pair_words (l h a:ℕ) (x:Fin (2^(l+h))) {m:Memory} (word:NaturalWord m a (l+h) x.val):
    NaturalWord m a l ((pairSplit l h x).1.val) ∧ NaturalWord m (a+l) h ((pairSplit l h x).2.val):=by
  have div:((pairSplit l h x).2.val)=x.val/2^l:=rfl
  have mod:((pairSplit l h x).1.val)=x.val%2^l:=rfl
  constructor
  · refine ⟨(pairSplit l h x).1.isLt,?_⟩
    intro i hi;rw [word.digits i (by omega),mod]
    simp only [bit,←Nat.toNat_testBit,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  · refine ⟨(pairSplit l h x).2.isLt,?_⟩
    intro i hi;rw [Nat.add_assoc,word.digits (l+i) (by omega),div]
    simp only [bit,Nat.div_div_eq_div_mul,pow_add]

def draw (pc a w v t:ℕ) (m:Memory) (x:Words w v):State:=
  result pc a (w+(w+v)) t m ((split3 w v).symm x)

theorem draw_words (pc a w v t:ℕ) (m:Memory) (x:Words w v) (lo:2≤a):
    let z:=(draw pc a w v t m x).core.memory
    NaturalWord z a w x.1.val ∧ NaturalWord z (a+w) w x.2.1.val ∧ NaturalWord z (a+w+w) v x.2.2.val ∧
    ∀j,j≠0→(j<a ∨ a+(w+(w+v))≤j)→z j=m j:=by
  dsimp only
  let p:=(split3 w v).symm x
  obtain ⟨word,frame⟩:=SEFFairWord.result_spec pc a _ t m p lo
  obtain ⟨first,rest⟩:=pair_words w (w+v) a p word
  obtain ⟨second,last⟩:=pair_words w v (a+w) (pairSplit w (w+v) p).2 rest
  have eq:split3 w v p=x:=(split3 w v).apply_symm_apply _
  have ea:(pairSplit w (w+v) p).1=x.1:=congrArg Prod.fst eq
  have eb:(pairSplit w v (pairSplit w (w+v) p).2).1=x.2.1:=congrArg (fun t:Words w v=>t.2.1) eq
  have ec:(pairSplit w v (pairSplit w (w+v) p).2).2=x.2.2:=congrArg (fun t:Words w v=>t.2.2) eq
  exact ⟨ea ▸ first,eb ▸ second,ec ▸ last,frame⟩

theorem transport_uniform {X Y:Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (e:X≃Y):
    (PMF.uniformOfFintype X).map e=PMF.uniformOfFintype Y:=by
  ext y;rw [PMF.map_apply,PMF.uniformOfFintype_apply]
  simp_rw [PMF.uniformOfFintype_apply,show ∀x,(y=e x)↔e.symm y=x from fun x=>e.symm_apply_eq.symm]
  rw [tsum_ite_eq',Fintype.card_congr e]

/-- One actual fair-bit loop produces the three independent variable-width
proposal words. The two short exponent banks are sampled at q's own width. -/
theorem triple_law (P:Program) (pc a w v t:ℕ) (m:Memory) (no:NoOracle P)
    (lo:2≤a) (start:m 0=(a:ℤ)) (stop:m 1=((a+(w+(w+v)):ℕ):ℤ)) (loc:SEFFairWord.Located P pc):
    runSegment P (live pc m t) (4*(w+(w+v))+1)=(PMF.uniformOfFintype (Words w v)).map (draw pc a w v t m):=by
  rw [SEFFairWord.draw_law P pc a _ t m no lo start stop loc,←transport_uniform (split3 w v),PMF.map_comp]
  congr 1;funext z;simp [Function.comp_def,draw]

end ANTLocal.Ch15.SEDLSampler
