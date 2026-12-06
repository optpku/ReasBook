/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.CyclicCoefficient
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.AKSCore
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLRowElimination
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEDLElim
open ANTLocal.IntRAM AKS.IntProgram AKS.IntProgram.Cyclic
open ANT.Ch4.TwoSquaresMachine.Assembly hiding reg jump
open ANT.Ch4.TwoSquaresMachine.Timing ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final)
open CRT.BitRAM

def updateWord (pc : ℕ) : Program :=
  RandomIntRAM.deterministicCode (coefficientUpdate.emit pc) ++
  ([assign (reg 218) 180,assign (reg 219) 181] ++ RandomIntRAM.deterministicCode (coefficientUpdate.emit (pc+139)))

def wordTicks (w : ℕ) := coefficientTicks w+2+coefficientTicks w

/-- The row pointers and modular operands may be in dynamically allocated
tables, as long as neither MAC destroys its own input. -/
def Away (i out tmp w : ℕ) := 128 ≤ i ∧ (i<out ∨ out+w ≤ i) ∧ (i<tmp ∨ tmp+2*w ≤ i)

private theorem mac_value (q : ℕ) [Fact q.Prime] (p x a y : ZMod q):
    (((p.val*x.val)%q)+(-a).val*y.val)%q=(p*x-a*y).val := by
  rw [sub_eq_add_neg,← neg_mul,ZMod.val_add,ZMod.val_mul,ZMod.val_mul]
  exact (Nat.add_mod_mod _ _ _).symm

set_option maxHeartbeats 1400000 in
/-- Two genuine dense binary modular multiply-and-add calls apply the
fraction-free update to one coefficient. The two forwarding instructions
select the second multiplier pair. The negative column scalar is shared
across the row. A cleared output word is supplied separately from the old
coefficient, so reads of the pivot row survive. -/
theorem update_word_run (P : Program) (pc q ap ax an ay out tmp mod w L stop B : ℕ)
    [Fact q.Prime] (p x a y : ZMod q) (m : Memory) (loc : Placed P pc (updateWord pc))
    (g1 : CoefficientLayout ap ax out tmp mod w L stop B) (g2 : CoefficientLayout an ay out tmp mod w L stop B)
    (c : CoefficientControls m ap ax out tmp mod w) (swN:m 218=(an:ℤ)) (swY:m 219=(ay:ℤ))
    (pp : NaturalWord m ap w p.val) (xx : NaturalWord m ax (2*w) x.val)
    (nn : NaturalWord m an w (-a).val) (yy : NaturalWord m ay (2*w) y.val)
    (zero : NaturalWord m out (2*w) 0) (modulus : NaturalWord m mod w q) (fit : 2*q≤2^w)
    (heap : BinaryHeap stop m) (safe : StoreBound B m)
    (quiet : ∀ j<w, Away (an+j) out tmp w ∧ Away (mod+j) out tmp w)
    (other : ∀ j<2*w, Away (ay+j) out tmp w)
    (high : 259≤out ∧ 259≤tmp) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+276,z⟩ (wordTicks w) B ∧
      NaturalWord z out (2*w) (p*x-a*y).val ∧ BinaryHeap stop z ∧
      ∀ i, 181 < i → Away i out tmp w → z i=m i := by
  obtain ⟨first,rest⟩:=placed_append (xs:=RandomIntRAM.deterministicCode (coefficientUpdate.emit pc)) loc
  have l1 : (RandomIntRAM.deterministicCode (coefficientUpdate.emit pc)).length=137:=rfl
  rw [l1] at rest
  obtain ⟨switch,last⟩:=placed_append (xs:=[assign (reg 218) 180,assign (reg 219) 181]) rest
  have lp : Occurs P pc coefficientUpdate:=fun i=>first i.val (by rw [l1];exact i.isLt)
  have rp : Occurs P (pc+139) coefficientUpdate:=fun i=>last i.val i.isLt
  have qp : 0<q:=(Fact.out : q.Prime).pos
  obtain ⟨u,left,prod,hp,old⟩:=coefficient_update_run P pc ap ax out tmp mod w L stop B m
    p.val x.val 0 q lp g1 c pp xx zero modulus qp fit (ZMod.val_lt _) (ZMod.val_lt _) qp heap safe
  have u0 (i) (h:128 ≤ i ∧ i<259) : u i=m i:=old i h.1 (.inl (by omega)) (.inl (by omega))
  have ptrN : u 218=(an:ℤ):=(u0 218 (by decide)).trans swN
  have ptrY : u 219=(ay:ℤ):=(u0 219 (by decide)).trans swY
  let v:=Function.update u 180 (an:ℤ)
  let t:=Function.update v 181 (ay:ℤ)
  have s1 : BoundedPath P ⟨pc+137,u⟩ ⟨pc+138,v⟩ 1 B :=
    assign_path (switch 0 (by simp)) (congrArg some ptrN) (boundedPath_final left) (by
      have h:=safe 218; rw [swN] at h; exact h)
  have s2 : BoundedPath P ⟨pc+138,v⟩ ⟨pc+139,t⟩ 1 B :=
    assign_path (switch 1 (by simp)) (by change some (v 219)=_;simp [v,ptrY]) (boundedPath_final s1) (by
      have h:=safe 219;rw [swY] at h;exact h)
  have after(i)(hi:i≠180 ∧ i≠181) : t i=u i := by simp [t,v,Function.update_of_ne hi.1,Function.update_of_ne hi.2]
  have kept(i)(ha:Away i out tmp w)(lo:i≠180 ∧ i≠181) : t i=m i:=(after _ lo).trans (old _ ha.1 ha.2.1 ha.2.2)
  have hp' : BinaryHeap stop t:=by intro i l r;rw [after _ (by omega)];exact hp _ l r
  have ctrl(i)(lo:128 ≤ i)(hi:i<259)(ex:i≠180 ∧ i≠181):t i=m i:=(after _ ex).trans (u0 _ ⟨lo,hi⟩)
  have cfg : CoefficientControls t an ay out tmp mod w := by
    refine ⟨by simp [t,v],by simp [t],?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals apply (ctrl _ (by decide) (by decide) (by decide)).trans
    all_goals first|exact c.oReg|exact c.tReg|exact c.dReg|exact c.wReg|exact c.uReg|exact c.zeroReg|exact c.oneReg|exact c.seedReg
  have highN:259≤an:=g2.multiply.qBig
  have highY:259≤ay:=g2.multiply.curBig
  have n':NaturalWord t an w (-a).val:=nn.transport (fun i hi=>kept _ (quiet i hi).1 (by omega))
  have y':NaturalWord t ay (2*w) y.val:=yy.transport (fun i hi=>kept _ (other i hi) (by omega))
  have m':NaturalWord t mod w q:=modulus.transport (fun i hi=>kept _ (quiet i hi).2 (by have :=g2.divisorFits.1;omega))
  have prod':NaturalWord t out (2*w) ((p.val*x.val)%q):=by
    simpa only [Nat.zero_add] using prod.transport (m:=u) (q:=t) (a:=out) (b:=out) (fun i _=>after _ (by omega))
  obtain ⟨z,right,res,hz,frame⟩:=coefficient_update_run P (pc+139) an ay out tmp mod w L stop B t
    (-a).val y.val ((p.val*x.val)%q) q rp g2 cfg n' y' prod' m' qp fit (ZMod.val_lt _) (ZMod.val_lt _)
    (Nat.mod_lt _ qp) hp' (boundedPath_final s2)
  refine ⟨z,?_,(mac_value q p x a y) ▸ res,hz,?_⟩
  · have path:=boundedPath_trans left (boundedPath_trans s1 (boundedPath_trans s2 right))
    rw [show coefficientTicks w+(1+(1+coefficientTicks w))=wordTicks w by unfold wordTicks;omega] at path
    exact path
  · intro i hi ha
    exact (frame _ ha.1 ha.2.1 ha.2.2).trans (kept _ ha (by omega))
end ANTLocal.Ch15.SEDLElim
