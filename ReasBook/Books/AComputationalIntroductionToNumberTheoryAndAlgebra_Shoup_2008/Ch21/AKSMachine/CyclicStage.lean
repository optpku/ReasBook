/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.CyclicPower
import Mathlib.Tactic.Ring

@[expose] public section

namespace AKS.IntProgram.Cyclic

open ANTLocal.IntRAM ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.ExtendedEuclid (occurs_seq)
open ANT.Ch4.InverseMachine (boundedPath_final)
open CRT.BitRAM CRT.BinaryInverse

def saveGlobals : Block := stagedMove false (fromNat 50) (fromNat 149) (fromNat 19)

def restoreGlobals : Block := stagedMove false (fromNat 149) (fromNat 50) (fromNat 19)

def powerWithGlobals : Block := seq saveGlobals (seq exponentCore restoreGlobals)

def powerWithGlobalsTicks (r w L : ℕ) := 236+exponentCoreTicks r w L

theorem power_with_globals_sized : SizedBlock powerWithGlobals :=
  seq_sized (fun _ => rfl) (seq_sized exponent_core_sized (fun _ => rfl))

set_option maxHeartbeats 1500000 in
theorem power_with_globals_run {P : Program} {pc n r a b s tmp nBase w L Lenv stop B : ℕ}
    {m : Memory} {rPos : 0 < r} {acc base : Fin r → ℕ}
    (loc : Occurs P pc powerWithGlobals)
    (layout : PowerGeometry r a b s tmp nBase w L Lenv stop B rPos)
    (controls : PowerControls m n r a b s tmp nBase w L)
    (accWord : VectorWord m a w acc) (baseWord : VectorWord m b w base)
    (accRed : ∀ j,acc j < n) (baseRed : ∀ j,base j < n)
    (accValue : interpret (n:=n) acc=1) (nPos : 0 < n) (nFit : 2*n ≤ 2^w)
    (lenWidth : L ≤ w) (heap : BinaryHeap stop m) (bound : StoreBound B m) :
    ∃ out v, BoundedPath P ⟨pc,m⟩ ⟨pc+371,out⟩ (powerWithGlobalsTicks r w L) B ∧
      VectorWord out a w v ∧ (∀ j,v j < n) ∧ BinaryHeap stop out ∧
      interpret (n:=n) v = (interpret (n:=n) base)^n ∧
      (∀ p, 50 ≤ p → p < 69 → out p=m p) ∧
      (∀ p, 168 ≤ p → ¬powerChanges p → (p < a ∨ a+vectorCells r w ≤ p) →
        (p < s ∨ s+vectorCells r w ≤ p) → (p < tmp ∨ tmp+2*w ≤ p) → out p=m p) := by
  let i : Fin r := ⟨0,rPos⟩
  have g0 := layout.squaring.fits i i
  have range : 168 ≤ B := by have := g0.boundFits;omega
  have aPos : 259 ≤ a := by simpa [i,coefficientAddress] using g0.multiply.qBig
  have bPos : 259 ≤ b := by simpa [i,coefficientAddress] using (layout.multiplying.fits i i).multiply.curBig
  have sPos : 259 ≤ s := by
    simpa [i,coefficientAddress] using (layout.multiplying.fits i i).multiply.qBig
  have tmpPos := g0.numeratorFits.1
  have nBasePos := g0.divisorFits.1
  obtain ⟨saveAt,tail⟩ := occurs_seq (a:=saveGlobals) (b:=seq exponentCore restoreGlobals) loc rfl
  obtain ⟨mainAt,restoreAt⟩ := occurs_seq (a:=exponentCore) (b:=restoreGlobals) tail (exponent_core_sized _)
  obtain ⟨start,begin,first⟩ :=
    stagedMove_run P pc 50 149 19 B m false (fromNat 50) (fromNat 149) (fromNat 19)
      saveAt rfl rfl rfl (Or.inl (by decide)) (Or.inr (by decide)) (by omega) range
      (Or.inr (by decide)) bound
  have afterSave (p : ℕ) (lo : 168 ≤ p) : start p=m p :=
    first.frame p (by change p≠121;omega) (by change p≠122;omega) (by change p≠123;omega)
      (Or.inr lo)
  have saved (p : ℕ) (lo : 149 ≤ p) (hi : p < 168) :
      start p=m (50+(p-149)) := by
    have eq : p=149+(p-149) := by omega
    exact (congrArg start eq).trans (by simpa using first.data (p-149) (by omega))
  have n1 : NaturalWord start nBase w n := controls.arith.divisorWord.transport
    (fun j _ => afterSave (nBase+j) (by omega))
  have n2 : NaturalWord start nBase L n := controls.bits.transport
    (fun j _ => afterSave (nBase+j) (by omega))
  have ctr : PowerControls start n r a b s tmp nBase w L :=
    ⟨⟨(afterSave _ (by decide)).trans controls.arith.count,
      (afterSave _ (by decide)).trans controls.arith.temporary,
      (afterSave _ (by decide)).trans controls.arith.divisor,
      (afterSave _ (by decide)).trans controls.arith.width,
      (afterSave _ (by decide)).trans controls.arith.stride,
      (afterSave _ (by decide)).trans controls.arith.span,n1,
      (afterSave _ (by decide)).trans controls.arith.zero,
      (afterSave _ (by decide)).trans controls.arith.one,
      (afterSave _ (by decide)).trans controls.arith.seed⟩,
      (afterSave _ (by decide)).trans controls.archive,(afterSave _ (by decide)).trans controls.len,
      (afterSave _ (by decide)).trans controls.acc,(afterSave _ (by decide)).trans controls.fixed,
      (afterSave _ (by decide)).trans controls.sq,n2⟩
  have heap' : BinaryHeap stop start := by
    intro p lo hi
    rw [afterSave p (by omega)]
    exact heap p lo hi
  have wordLive {c : ℕ} {v : Fin r → ℕ} (hi : 259 ≤ c) (word : VectorWord m c w v) :
      VectorWord start c w v := by
    intro i
    apply (word i).transport
    intro p _
    apply afterSave
    have := (coefficient_below c w i).1
    omega
  obtain ⟨mid,v,work,vec,red,hp,eval,frame⟩ := exponent_core_run mainAt layout ctr
    (wordLive aPos accWord) (wordLive bPos baseWord) accRed baseRed accValue nPos nFit lenWidth
    heap' (boundedPath_final begin)
  have restoreSite : Occurs P (pc+362) restoreGlobals := by
    simpa [Nat.add_assoc,show exponentCore.length=353 from rfl,show saveGlobals.length=9 from rfl] using restoreAt
  obtain ⟨out,rest,restore⟩ :=
    stagedMove_run P (pc+362) 149 50 19 B mid false (fromNat 149) (fromNat 50) (fromNat 19)
      restoreSite rfl rfl rfl (Or.inr (by decide)) (Or.inl (by decide)) range (by omega)
      (Or.inl (by decide)) (boundedPath_final work)
  have restored (p : ℕ) (lo : 124 ≤ p) : out p=mid p :=
    restore.frame p (by change p≠121;omega) (by change p≠122;omega) (by change p≠123;omega)
      (Or.inr (by omega))
  have result : VectorWord out a w v := by
    intro j
    apply (vec j).transport
    intro p _
    apply restored
    have := (coefficient_below a w j).1
    omega
  have hp' : BinaryHeap stop out := by
    intro p lo hi
    rw [restored p (by omega)]
    exact hp p lo hi
  refine ⟨out,v,?_,result,red,hp',eval,?_,?_⟩
  · have run := boundedPath_trans begin (boundedPath_trans work rest)
    convert run using 1 <;> unfold powerWithGlobalsTicks <;> omega
  · intro p lo hi
    let k := p-50
    have pEq : p=50+k := by dsimp [k];omega
    have kLt : k < 19 := by dsimp [k];omega
    have left : out p=mid (149+k) :=
      (congrArg out pEq).trans (by simpa using restore.data k kLt)
    have keep := frame (149+k) (by omega) (by unfold powerChanges productChanges multiplyChanges addressReg;omega)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    have right : start (149+k)=m p :=
      (saved (149+k) (by omega) (by omega)).trans (congrArg m (by omega))
    exact left.trans (keep.trans right)
  · intro p lo h ha hs ht
    exact (restored p (by omega)).trans ((frame p (by omega) h ha hs ht).trans (afterSave p lo))

theorem power_ticks_bound (r L : ℕ) (hr : 1 ≤ r) (hl : 1 ≤ L) :
    powerWithGlobalsTicks r (L+1) L ≤ 3400 * r^2 * L^3 := by
  let w := L+1
  let T := r^2*w^2
  let q := r*w
  have qPos : 1 ≤ q := Nat.mul_pos hr (by dsimp [w];omega)
  have eqT : T=q*q := by dsimp [T,q]; ring
  have qLe : q ≤ T := by rw [eqT]; simpa using Nat.mul_le_mul_left q qPos
  have tPos : 1 ≤ T := qPos.trans qLe
  have tSize : vectorMoveTicks r w ≤ 16*T := by
    unfold vectorMoveTicks vectorCells
    have eq : r*(2*w)=2*q := by simp [q,Nat.mul_assoc,Nat.mul_comm]
    rw [eq]
    omega
  have tConv : convolutionTicks r w ≤ 261*T := by
    simpa [T,Nat.mul_assoc] using convolution_ticks_bound r w hr (by dsimp [w];omega)
  have product : productTicks r w ≤ 280*T := by unfold productTicks;omega
  have each : exponentRoundTicks r w + 3 ≤ 585*T := by unfold exponentRoundTicks;omega
  have all := Nat.mul_le_mul_left L each
  have padded : powerWithGlobalsTicks r w L ≤ 823*L*T := by
    have budget : 1 ≤ L*T := Nat.mul_pos hl tPos
    unfold powerWithGlobalsTicks exponentCoreTicks
    have rearrange : L*(585*T)=585*(L*T) := by ac_rfl
    rw [rearrange] at all
    rw [Nat.mul_assoc 823 L T]
    omega
  have sqBound : w^2 ≤ 4*L^2 := by
    have twoL : w ≤ 2*L := by dsimp [w];omega
    simpa [pow_two,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul twoL twoL
  have total := Nat.mul_le_mul_left (823*L*r^2) sqBound
  calc
    powerWithGlobalsTicks r (L+1) L ≤ 823*L*T := padded
    _ ≤ 3292*r^2*L^3 := by
      convert total using 1 <;> (try dsimp [T,w]) <;> ring
    _ ≤ 3400*r^2*L^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

end AKS.IntProgram.Cyclic
