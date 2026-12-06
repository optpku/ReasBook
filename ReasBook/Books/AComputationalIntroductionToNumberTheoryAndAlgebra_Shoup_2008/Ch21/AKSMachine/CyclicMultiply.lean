/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.CyclicAddresses
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.CyclicAlgebra
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.CyclicLoop
import Mathlib.Tactic.Linarith

@[expose] public section

namespace AKS.IntProgram.Cyclic

open ANTLocal.IntRAM ANT.Ch4.AdaptiveDivision.StoreSafety
open ANTLocal.RandomIntRAM (deterministicCode)
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open CRT.BitRAM

def multiplyChanges (p : ℕ) : Prop := addressReg p ∨ p=187 ∨ p=188

def separate (a x b y : ℕ) : Prop := a+x ≤ b ∨ b+y ≤ a

structure CyclicMultiplyLayout (r left right output tmp modulus w Lenv stop bound : ℕ)
    (rPos : 0 < r) : Prop where
  fits : ∀ i j : Fin r, CoefficientLayout (coefficientAddress left w i)
    (coefficientAddress right w j) (coefficientAddress output w (shift rPos (i.val+j.val)))
    tmp modulus w Lenv stop bound
  leftOut : separate left (vectorCells r w) output (vectorCells r w)
  rightOut : separate right (vectorCells r w) output (vectorCells r w)
  leftTmp : separate left (vectorCells r w) tmp (2*w)
  rightTmp : separate right (vectorCells r w) tmp (2*w)
  outTmp : separate output (vectorCells r w) tmp (2*w)
  modulusOut : separate modulus w output (vectorCells r w)
  modulusTmp : separate modulus w tmp (2*w)
  rwBound : 2*r ≤ bound

structure MultiplyConfiguration (m : Memory) (r left right output tmp modulus w : ℕ) : Prop where
  controls : AddressControls m r left right output w
  tmpReg : m 183 = (tmp:ℤ)
  modReg : m 184 = (modulus:ℤ)
  widthReg : m 185 = (w:ℤ)
  zeroReg : m regZero = 0
  oneReg : m regOne = 1
  seedReg : m regSeed = 260

def multiplyFrame (base out : Memory) (output r w tmp : ℕ) : Prop :=
  ∀ p, 128 ≤ p → ¬multiplyChanges p → (p < output ∨ output+vectorCells r w ≤ p) →
    (p < tmp ∨ tmp+2*w ≤ p) → out p=base p

private theorem multiply_frame_register {m out : Memory} {output r w tmp p : ℕ}
    (frame : multiplyFrame m out output r w tmp) (ol : 259 ≤ output) (tl : 259 ≤ tmp)
    (pl : 128 ≤ p) (pu : p < 259) (pc : ¬multiplyChanges p) : out p=m p :=
  frame p pl pc (Or.inl (by omega)) (Or.inl (by omega))

private theorem multiply_frame_update {m out : Memory} {output r w tmp p : ℕ} {z : ℤ}
    (frame : multiplyFrame m out output r w tmp) (write : multiplyChanges p) :
    multiplyFrame m (Function.update out p z) output r w tmp := by
  intro i lo free hout ht
  rw [Function.update_of_ne (by rintro rfl;exact free write)]
  exact frame i lo free hout ht

private theorem word_after_counter {m : Memory} {base w x c : ℕ} {z : ℤ}
    (word : NaturalWord m base w x) (hi : c < base) :
    NaturalWord (Function.update m c z) base w x :=
  word.transport (fun j _ => Function.update_of_ne (by omega) _ _)

private theorem heap_after_counter {m : Memory} {stop c : ℕ} {z : ℤ}
    (heap : BinaryHeap stop m) (hc : c < 259) : BinaryHeap stop (Function.update m c z) := by
  intro p lo hi
  rw [Function.update_of_ne (by omega)]
  exact heap p lo hi

private theorem live_array {m out : Memory} {r base w output tmp : ℕ}
    {v : Fin r → ℕ} (word : VectorWord m base w v)
    (basePos : 259 ≤ base) (noOut : separate base (vectorCells r w) output (vectorCells r w))
    (noTmp : separate base (vectorCells r w) tmp (2*w))
    (frame : multiplyFrame m out output r w tmp) : VectorWord out base w v := by
  intro i
  obtain ⟨lo,hi⟩ := coefficient_below base w i
  apply (word i).transport
  intro k hk
  apply frame _ (by omega) (by unfold multiplyChanges addressReg;omega)
  · rcases noOut with a|a <;> omega
  · rcases noTmp with a|a <;> omega

private theorem live_configuration {m out : Memory} {r a b c tmp modulus w : ℕ}
    (control : MultiplyConfiguration m r a b c tmp modulus w)
    (outPos : 259 ≤ c) (tmpPos : 259 ≤ tmp) (frame : multiplyFrame m out c r w tmp) :
    MultiplyConfiguration out r a b c tmp modulus w := by
  have live (p : ℕ) (hp : 183 ≤ p ∧ p ≤ 186 ∨ 189 ≤ p ∧ p ≤ 192 ∨ 240 ≤ p ∧ p ≤ 242) :
      out p=m p := multiply_frame_register frame outPos tmpPos (by omega) (by omega)
        (by unfold multiplyChanges addressReg;omega)
  exact ⟨⟨(live 189 (by decide)).trans control.controls.degree,
    (live 190 (by decide)).trans control.controls.left,
    (live 191 (by decide)).trans control.controls.right,
    (live 192 (by decide)).trans control.controls.output,
    (live 186 (by decide)).trans control.controls.stride⟩,
    (live 183 (by decide)).trans control.tmpReg,(live 184 (by decide)).trans control.modReg,
    (live 185 (by decide)).trans control.widthReg,(live 240 (by decide)).trans control.zeroReg,
    (live 241 (by decide)).trans control.oneReg,(live 242 (by decide)).trans control.seedReg⟩

def convolutionInner : Block := forBlock 188 189 addressedUpdate

def convolutionCore : Block := forBlock 187 189 convolutionInner

def convolutionTicks (r w : ℕ) : ℕ :=
  r * (r * (addressedTicks w + 3) + 2 + 3) + 2

theorem take_finRange_succ {r i : ℕ} (hi : i < r) :
    (List.finRange r).take (i+1) = (List.finRange r).take i ++ [⟨i,hi⟩] := by
  rw [List.take_succ_eq_append_getElem (by simpa using hi),List.getElem_finRange]
  rfl

def pairStep {n r : ℕ} (rPos : 0 < r) (a b : Fin r → ℕ)
    (v : Fin r → ℕ) (p : Fin r × Fin r) : Fin r → ℕ :=
  addAt n (shift rPos (p.1.val+p.2.val)) v (a p.1*b p.2)

def rowPrefix {n r : ℕ} (rPos : 0 < r) (a b : Fin r → ℕ) (i : Fin r) (j : ℕ)
    (v : Fin r → ℕ) : Fin r → ℕ :=
  ((List.finRange r).take j).foldl (fun cur k => pairStep (n:=n) rPos a b cur (i,k)) v

def convolutionPrefix {n r : ℕ} (rPos : 0 < r) (a b : Fin r → ℕ) (i : ℕ)
    (v : Fin r → ℕ) : Fin r → ℕ :=
  ((List.finRange r).take i).foldl (fun cur k => rowPrefix (n:=n) rPos a b k r cur) v

theorem cyclicMultiply_prefix {n r : ℕ} (rPos : 0 < r) (a b : Fin r → ℕ) :
    convolutionPrefix (n:=n) rPos a b r (fun _ => 0) = cyclicMultiply (n:=n) rPos a b := by
  unfold convolutionPrefix cyclicMultiply multiplicationSites
  rw [List.take_of_length_le (by simp)]
  have eq (t : List (Fin r)) (v : Fin r → ℕ) :
      t.foldl (fun cur k => rowPrefix (n:=n) rPos a b k r cur) v =
        (t.flatMap (fun i => (List.finRange r).map (fun j => (i,j)))).foldl
          (pairStep (n:=n) rPos a b) v := by
    induction t generalizing v with
    | nil => rfl
    | cons i rest ih =>
      rw [List.flatMap_cons,List.foldl_append,List.foldl_map,List.foldl_cons,ih]
      unfold rowPrefix
      rw [List.take_of_length_le (by simp)]
  exact eq _ _

theorem convolution_ticks_bound (r w : ℕ) (hr : 1 ≤ r) (hw : 1 ≤ w) :
    convolutionTicks r w ≤ 261 * r^2 * w^2 := by
  have ww : 1 ≤ w^2 := Nat.one_le_pow _ _ hw
  have c : addressedTicks w + 3 ≤ 254*w^2 := by
    have t := coefficient_ticks_bound w hw
    unfold addressedTicks
    omega
  have rr := Nat.mul_le_mul_left r (Nat.mul_le_mul_left r c)
  have p : r ≤ r^2*w^2 := by
    calc
      r = r*1 := by simp
      _ ≤ r*r := Nat.mul_le_mul_left r hr
      _ = r^2 := by rw [pow_two]
      _ ≤ r^2*w^2 := by simpa using Nat.mul_le_mul_left (r^2) ww
  have pp : 1 ≤ r^2*w^2 := by omega
  unfold convolutionTicks
  nlinarith [rr]

private theorem rowWord_step {m out : Memory} {n r output w tmp : ℕ}
    {rPos : 0 < r} {a b v : Fin r → ℕ} {i j : Fin r}
    (bounds : ∀ k, v k < n) (nPos : 0 < n) (vec : VectorWord m output w v)
    (outPos : 259 ≤ output) (outTmp : separate output (vectorCells r w) tmp (2*w))
    (newCell : NaturalWord out (coefficientAddress output w (shift rPos (i.val+j.val))) (2*w)
      ((v (shift rPos (i.val+j.val))+a i*b j)%n))
    (frame : ∀ p, 128 ≤ p → ¬addressReg p →
      (p < coefficientAddress output w (shift rPos (i.val+j.val)) ∨
        coefficientAddress output w (shift rPos (i.val+j.val))+w ≤ p) →
      (p < tmp ∨ tmp+2*w ≤ p) → out p=m p) :
    VectorWord out output w (pairStep (n:=n) rPos a b v (i,j)) := by
  let k := shift rPos (i.val+j.val)
  have values := addAt_values nPos k v (a i*b j) bounds
  intro u
  by_cases same : u=k
  · subst u
    change NaturalWord out (coefficientAddress output w k) _ (addAt n k v (a i*b j) k)
    rwa [values.1]
  · change NaturalWord out (coefficientAddress output w u) _ (addAt n k v (a i*b j) u)
    rw [values.2.1 u same]
    apply (vec u).transport
    intro p hi
    obtain ⟨lo,cap⟩ := coefficient_below output w u
    have hsep := coefficient_disjoint output w u k same
    apply frame _ (by omega) (by unfold addressReg;omega)
    · change coefficientAddress output w u + p < coefficientAddress output w k ∨
        coefficientAddress output w k + w ≤ coefficientAddress output w u + p
      rcases hsep with h|h <;> omega
    · rcases outTmp with h|h <;> omega

structure ConvolutionState (origin m : Memory) (n r output w tmp stop : ℕ)
    (v : Fin r → ℕ) : Prop where
  words : VectorWord m output w v
  reduced : ∀ i, v i < n
  heap : BinaryHeap stop m
  preserved : multiplyFrame origin m output r w tmp

private theorem state_after_counter {origin m : Memory} {n r output w tmp stop c : ℕ}
    {v : Fin r → ℕ} {z : ℤ}
    (h : ConvolutionState origin m n r output w tmp stop v)
    (outputBig : 259 ≤ output) (cLow : c < 259) (cReg : multiplyChanges c) :
    ConvolutionState origin (Function.update m c z) n r output w tmp stop v :=
  ⟨fun i => word_after_counter (h.words i) (by have := (coefficient_below output w i).1; omega),
    h.reduced,heap_after_counter h.heap cLow,multiply_frame_update h.preserved cReg⟩

private theorem rowPrefix_succ {n r j : ℕ} {rPos : 0 < r} {a b v : Fin r → ℕ}
    (i : Fin r) (hj : j < r) :
    rowPrefix (n:=n) rPos a b i (j+1) v =
      pairStep (n:=n) rPos a b (rowPrefix (n:=n) rPos a b i j v) (i,⟨j,hj⟩) := by
  simp [rowPrefix,take_finRange_succ hj,List.foldl_append]

set_option maxHeartbeats 1800000 in
theorem convolution_row_run {P : Program} {pc n r left right output tmp modulus w Lenv stop B : ℕ}
    {origin m : Memory} {rPos : 0 < r} {a b v : Fin r → ℕ} (i : Fin r)
    (loc : Occurs P pc convolutionInner)
    (layout : CyclicMultiplyLayout r left right output tmp modulus w Lenv stop B rPos)
    (cfg : MultiplyConfiguration origin r left right output tmp modulus w)
    (aWords : VectorWord origin left w a) (bWords : VectorWord origin right w b)
    (nm : NaturalWord origin modulus w n)
    (nPos : 0 < n) (nFit : 2*n ≤ 2^w) (aRed : ∀ k, a k < n) (bRed : ∀ k, b k < n)
    (initial : ConvolutionState origin m n r output w tmp stop v)
    (row : m 187 = (i.val:ℤ)) (safe : StoreBound B m) :
    ∃ final, BoundedPath P ⟨pc,m⟩ ⟨pc+151,final⟩ (r*(addressedTicks w+3)+2) B ∧
      ConvolutionState origin final n r output w tmp stop (rowPrefix (n:=n) rPos a b i r v) ∧
      final 187=(i.val:ℤ) := by
  let z : Fin r := ⟨0,rPos⟩
  have vg := layout.fits z z
  have oo : output=coefficientAddress output w (shift rPos (z.val+z.val)) := by
    simp [z,shift,coefficientAddress]
  have oPos : 259 ≤ output := by rw [oo]; exact vg.remainderFits.1
  have tPos : 259 ≤ tmp := vg.numeratorFits.1
  have dPos : 259 ≤ modulus := vg.divisorFits.1
  have aPos : 259 ≤ left := by simpa [z,coefficientAddress] using vg.multiply.qBig
  have bPos : 259 ≤ right := by simpa [z,coefficientAddress] using vg.multiply.curBig
  let Inv (j : ℕ) (mx : Memory) : Prop :=
    ConvolutionState origin mx n r output w tmp stop (rowPrefix (n:=n) rPos a b i j v) ∧
      mx 187=(i.val:ℤ) ∧ mx 188=(j:ℤ)
  have atSites : ForSites P pc 188 189 addressedUpdate :=
    for_sites loc (by rfl)
  have init : Inv 0 (Function.update m 188 0) := by
    refine ⟨?_,by simpa using row,by simp⟩
    simpa [rowPrefix] using state_after_counter initial oPos (by decide : 188 < 259)
      (Or.inr (Or.inr rfl) : multiplyChanges 188)
  have last (j : ℕ) (mx : Memory) (h : Inv j mx) : mx 189=(r:ℤ) :=
    (live_configuration cfg oPos tPos h.1.preserved).controls.degree
  have iter (j : ℕ) (hj : j < r) (mx : Memory) (h : Inv j mx) (bound : StoreBound B mx) :
      ∃ my, BoundedPath P ⟨pc+2,mx⟩ ⟨pc+addressedUpdate.length+2,my⟩ (addressedTicks w) B ∧
        my 188=(j:ℤ) ∧ Inv (j+1) (Function.update my 188 ((j+1:ℕ):ℤ)) := by
    let jf : Fin r := ⟨j,hj⟩
    let k := shift rPos (i.val+jf.val)
    let value := rowPrefix (n:=n) rPos a b i j v
    have controls := live_configuration cfg oPos tPos h.1.preserved
    have liveA := live_array aWords aPos layout.leftOut layout.leftTmp h.1.preserved
    have liveB := live_array bWords bPos layout.rightOut layout.rightTmp h.1.preserved
    have liveN : NaturalWord mx modulus w n := by
      apply nm.transport
      intro t ht
      apply h.1.preserved _ (by omega) (by unfold multiplyChanges addressReg;omega)
      · rcases layout.modulusOut with d|d <;> omega
      · rcases layout.modulusTmp with d|d <;> omega
    have ax := liveA i
    have xFit : a i < 2^w := (aRed i).trans nm.fits
    obtain ⟨my,work,cell,heap,frame⟩ :=
      addressed_update_run rPos P (pc+2) left right output tmp modulus w Lenv stop B n (a i) (b jf)
        (value k) mx i jf atSites.bodyAt controls.controls h.2.1 h.2.2 controls.tmpReg controls.modReg
        controls.widthReg controls.zeroReg controls.oneReg controls.seedReg layout.rwBound
        (layout.fits i jf) (ax.fit_narrow (by omega) xFit) (liveB jf) (h.1.words k) liveN nPos nFit
        (aRed i) (bRed jf) (h.1.reduced k) h.1.heap bound
    change ∀ p, 128 ≤ p → ¬addressReg p →
      (p < coefficientAddress output w k ∨ coefficientAddress output w k+w ≤ p) →
      (p < tmp ∨ tmp+2*w ≤ p) → my p=mx p at frame
    have keep (p : ℕ) (hp : p=187 ∨ p=188) : my p=mx p := by
      obtain ⟨lo,_⟩ := coefficient_below output w k
      apply frame _ (by omega) (by unfold addressReg;omega) (Or.inl (by omega)) (Or.inl (by omega))
    have vect := rowWord_step h.1.reduced nPos h.1.words oPos layout.outTmp cell frame
    have sane : ConvolutionState origin my n r output w tmp stop (rowPrefix (n:=n) rPos a b i (j+1) v) := by
      rw [rowPrefix_succ i hj]
      refine ⟨vect,(addAt_values nPos k value (a i*b jf) h.1.reduced).2.2,heap,?_⟩
      intro p lo pc ho ht
      obtain ⟨kiLo,kiHi⟩ := coefficient_below output w k
      exact (frame p lo (fun x => pc (Or.inl x)) (by omega) ht).trans (h.1.preserved p lo pc ho ht)
    refine ⟨my,by simpa [Nat.add_assoc,show addressedUpdate.length=147 from rfl] using work,(keep 188 (Or.inr rfl)).trans h.2.2,?_⟩
    exact ⟨state_after_counter sane oPos (by decide) (Or.inr (Or.inr rfl)),
      by simpa using (keep 187 (Or.inl rfl)).trans h.2.1,by simp⟩
  obtain ⟨final,ran,result⟩ := for_run atSites Inv (by have := layout.rwBound;omega)
    init (fun _ _ h => h.2.2) last iter safe
  exact ⟨final,ran,result.1,result.2.1⟩

private theorem convolutionPrefix_succ {n r i : ℕ} {rPos : 0 < r} {a b v : Fin r → ℕ}
    (hi : i < r) :
    convolutionPrefix (n:=n) rPos a b (i+1) v =
      rowPrefix (n:=n) rPos a b ⟨i,hi⟩ r (convolutionPrefix (n:=n) rPos a b i v) := by
  simp [convolutionPrefix,take_finRange_succ hi,List.foldl_append]

set_option maxHeartbeats 1500000 in
theorem convolution_core_run {P : Program} {pc n r left right output tmp modulus w Lenv stop B : ℕ}
    {m : Memory} {rPos : 0 < r} {a b v : Fin r → ℕ}
    (loc : Occurs P pc convolutionCore)
    (layout : CyclicMultiplyLayout r left right output tmp modulus w Lenv stop B rPos)
    (cfg : MultiplyConfiguration m r left right output tmp modulus w)
    (aWords : VectorWord m left w a) (bWords : VectorWord m right w b)
    (nm : NaturalWord m modulus w n)
    (nPos : 0 < n) (nFit : 2*n ≤ 2^w) (aRed : ∀ k, a k < n) (bRed : ∀ k, b k < n)
    (vWords : VectorWord m output w v) (vRed : ∀ k, v k < n)
    (heap : BinaryHeap stop m) (safe : StoreBound B m) :
    ∃ final, BoundedPath P ⟨pc,m⟩ ⟨pc+155,final⟩ (convolutionTicks r w) B ∧
      ConvolutionState m final n r output w tmp stop (convolutionPrefix (n:=n) rPos a b r v) := by
  let z : Fin r := ⟨0,rPos⟩
  have vg := layout.fits z z
  have oo : output=coefficientAddress output w (shift rPos (z.val+z.val)) := by
    simp [z,shift,coefficientAddress]
  have oPos : 259 ≤ output := by rw [oo]; exact vg.remainderFits.1
  have tPos : 259 ≤ tmp := vg.numeratorFits.1
  let Inv (i : ℕ) (mx : Memory) : Prop :=
    ConvolutionState m mx n r output w tmp stop (convolutionPrefix (n:=n) rPos a b i v) ∧
      mx 187=(i:ℤ)
  have atSites : ForSites P pc 187 189 convolutionInner := for_sites loc (by rfl)
  have initial : ConvolutionState m m n r output w tmp stop v :=
    ⟨vWords,vRed,heap,fun _ _ _ _ _ => rfl⟩
  have init : Inv 0 (Function.update m 187 0) := by
    refine ⟨?_,by simp⟩
    simpa [convolutionPrefix] using state_after_counter initial oPos (by decide : 187 < 259)
      (Or.inr (Or.inl rfl) : multiplyChanges 187)
  have last (i : ℕ) (mx : Memory) (h : Inv i mx) : mx 189=(r:ℤ) :=
    (live_configuration cfg oPos tPos h.1.preserved).controls.degree
  have iter (i : ℕ) (hi : i < r) (mx : Memory) (h : Inv i mx) (bound : StoreBound B mx) :
      ∃ my, BoundedPath P ⟨pc+2,mx⟩ ⟨pc+convolutionInner.length+2,my⟩ (r*(addressedTicks w+3)+2) B ∧
        my 187=(i:ℤ) ∧ Inv (i+1) (Function.update my 187 ((i+1:ℕ):ℤ)) := by
    obtain ⟨my,work,state,row⟩ := convolution_row_run ⟨i,hi⟩ atSites.bodyAt layout cfg aWords bWords nm
      nPos nFit aRed bRed h.1 h.2 bound
    refine ⟨my,by simpa [Nat.add_assoc,show convolutionInner.length=151 from rfl] using work,row,?_,by simp⟩
    rw [convolutionPrefix_succ hi]
    exact state_after_counter state oPos (by decide) (Or.inr (Or.inl rfl))
  obtain ⟨final,ran,result⟩ := for_run atSites Inv (by have := layout.rwBound;omega)
    init (fun _ _ h => h.2) last iter safe
  exact ⟨final,ran,result.1⟩

end AKS.IntProgram.Cyclic
