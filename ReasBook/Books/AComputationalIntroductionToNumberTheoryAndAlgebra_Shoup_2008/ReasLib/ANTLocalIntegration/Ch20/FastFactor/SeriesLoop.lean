/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.SeriesRotate
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.FrobeniusTables
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.FastFactor

open Polynomial ANTLocal.Computation ANTLocal.Ch20.EDFMachine
open ANTLocal.Ch20.Berlekamp ANTLocal.Ch20.Berlekamp.B2Machine ANTLocal.Ch20.Berlekamp.Machine

def seriesPorts : List NatCommand :=
  [.mul seriesStride hornerWidth hornerWidth, .add seriesNext hornerCoeffs seriesStride]

def seriesLoopCode (e : ℕ) : Program :=
  controlCode seriesPorts ++ ([det (.branchNatEq seriesNext scalarTempReg (e+115) (e+3))] ++
    (hornerLoopCode (e+3) ++ (seriesRotateCode (e+93) ++ [det (.jump e)])))

noncomputable def advanceSeries {F : Type*} [Field F] (f b x : F[X]) : ℕ → F[X]
  | 0 => x
  | n+1 => advanceSeries f b ((x.comp b)%ₘf) n

theorem advanceSeries_from_iterate {F : Type*} [Field F] (f b : F[X]) (i n : ℕ) :
    advanceSeries f b (composeIterates f b i) n = composeIterates f b (i+n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    change advanceSeries f b (composeIterates f b (i+1)) n = _
    rw [ih, show i+1+n=i+(n+1) by omega]

private theorem at_pc {F : Type*} [Field F] {s : State F} {e src p temp h n pc : ℕ}
    {f giant x : F[X]} (st : HornerAt s e src p temp h n f giant x) :
    HornerAt {s with pc := pc} pc src p temp h n f giant x :=
  ⟨rfl,st.go,⟨st.ctrl.width,st.ctrl.accumulator,st.ctrl.work,st.ctrl.scratch,
    st.ctrl.generator,st.ctrl.product⟩,st.source,st.coeff,st.scratch,st.width,st.left,
    st.outPtr,st.deg,st.zero,st.one,st.acc,st.gen,st.modulus,st.clear⟩

private theorem guard_prepared {F : Type*} [Field F] {s : State F} {e src p temp h n : ℕ}
    {f giant x : F[X]} (st : HornerAt s e src p temp h n f giant x) :
    let z := controlState seriesPorts s
    HornerAt z (e+2) src p temp h n f giant x ∧ z.naturals seriesNext = p+h*h := by
  let z := controlState seriesPorts s
  have reg (i) (ok : i≠seriesStride ∧ i≠seriesNext) : z.naturals i = s.naturals i := by
    simp [z,seriesPorts,controlState,NatCommand.apply,NatCommand.effect,Function.update_of_ne,ok.1,ok.2]
  refine ⟨⟨?_,st.go,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,st.acc,st.gen,st.modulus,st.clear⟩,?_⟩
  · simp [seriesPorts,controlState,NatCommand.apply,st.pc,Nat.add_assoc]
  · constructor
    all_goals rw [reg _ (by decide)]
    all_goals first | exact st.ctrl.width | exact st.ctrl.accumulator | exact st.ctrl.work |
      exact st.ctrl.scratch | exact st.ctrl.generator | exact st.ctrl.product
  · exact (reg _ (by decide)).trans st.source
  · exact (reg _ (by decide)).trans st.coeff
  · exact (reg _ (by decide)).trans st.scratch
  · exact (reg _ (by decide)).trans st.width
  · exact (reg _ (by decide)).trans st.left
  · exact (reg _ (by decide)).trans st.outPtr
  · exact (reg _ (by decide)).trans st.deg
  · exact (reg _ (by decide)).trans st.zero
  · exact (reg _ (by decide)).trans st.one
  · simp [seriesPorts,controlState,NatCommand.apply,NatCommand.effect,st.width,st.coeff]

/-- Iterate the fixed modular-composition kernel. Slot i, of width h², contains the i-th
successive modular composition, including the initial residue in slot zero. -/
theorem series_loop_run {F : Type*} [Field F] (P : Program) (I : FieldRAM.Input F)
    (t e src p temp h n : ℕ) (f b giant x : F[X]) (powers : ℕ → F[X])
    (hm : f.Monic) (hd : 0 < f.natDegree) (fits : f.natDegree ≤ h*h)
    (gx : giant.natDegree < f.natDegree) (sx : x.natDegree < f.natDegree)
    (small : ∀ i < h, (powers i).natDegree < f.natDegree)
    (baby : ∀ i < h, AdjoinRoot.mk f (powers i) = AdjoinRoot.mk f b ^ i)
    (big : AdjoinRoot.mk f giant = AdjoinRoot.mk f b ^ h)
    (loc : Placed P e (seriesLoopCode e)) (s : State F)
    (entry : FieldRAM.run (RandomFieldRAM.deterministicCode P) I t = s)
    (st : HornerAt s e src p temp h h f giant 0)
    (rows : ∀ i < h, ∀ j < f.natDegree, s.fields (src+i*f.natDegree+j) = (powers i).coeff j)
    (weights : ∀ j < h*h, s.fields (p+j) = x.coeff j)
    (untouched : ∀ j, p+h*h ≤ j → j < temp → s.fields j = 0)
    (hs : 9*f.natDegree+3 ≤ src) (sep : src+h*f.natDegree ≤ p)
    (stopAddr : temp = p+(n+1)*(h*h)) :
    ∃ ticks, let z := FieldRAM.run (RandomFieldRAM.deterministicCode P) I (t+ticks)
             HornerAt z (e+115) src (p+n*(h*h)) temp h h f giant 0 ∧
             (∀ i ≤ n, ∀ j < h*h, z.fields (p+i*(h*h)+j) = (advanceSeries f b x i).coeff j) ∧
             (∀ j, 9*f.natDegree+3 ≤ j → (j < p+h*h ∨ temp < j) → z.fields j = s.fields j) ∧
             z.fieldOps = s.fieldOps + n*(h*(4*f.natDegree*f.natDegree+2*f.natDegree*h)) ∧
             z.fieldSpace ≤ max s.fieldSpace (temp+1) := by
  let raw := RandomFieldRAM.deterministicCode P
  let w := h*h
  have pos : 0 < w := lt_of_lt_of_le hd fits
  obtain ⟨ports, body⟩ := placed_append loc
  obtain ⟨gate, body⟩ := placed_append body
  obtain ⟨horner, body⟩ := placed_append body
  obtain ⟨rotate, tail⟩ := placed_append body
  have guardLoc : P[e+2]? = some (det (.branchNatEq seriesNext scalarTempReg (e+115) (e+3))) :=
    gate 0 (by simp)
  have hl : (hornerLoopCode (e+3)).length=90 := rfl
  have rl : (seriesRotateCode (e+93)).length=21 := rfl
  have hloc : Placed P (e+3) (hornerLoopCode (e+3)) := by
    change Placed P (e+2+1) _ at horner; simpa only [Nat.add_assoc,Nat.reduceAdd] using horner
  have rloc : Placed P (e+93) (seriesRotateCode (e+93)) := by
    change Placed P (e+2+1+(hornerLoopCode (e+3)).length) _ at rotate
    simpa only [hl,Nat.add_assoc,Nat.reduceAdd] using rotate
  have backLoc : P[e+114]? = some (det (.jump e)) := by
    have this := tail 0 (by simp)
    change P[e+2+1+(hornerLoopCode (e+3)).length+(seriesRotateCode (e+93)).length+0]? = _ at this
    simpa only [hl,rl,Nat.add_assoc,Nat.reduceAdd,Nat.add_zero,List.getElem?_cons_zero] using this
  induction n generalizing t s p x with
  | zero =>
    have ⟨ready,next⟩ := guard_prepared st
    have path := control_run P e seriesPorts s ports st.pc st.go
    have test := eq_branch_run P _ guardLoc ready.pc ready.go
    rw [if_pos (next.trans (by simpa using stopAddr.symm.trans ready.scratch.symm))] at test
    have out := RadicalProduct.advance_path I (path.trans test) (t:=t) entry
    change FieldRAM.run _ I (t+3) = _ at out
    refine ⟨3, ?_⟩; dsimp only; rw [out]
    simp only [Nat.zero_mul,Nat.add_zero]
    refine ⟨at_pc ready, ?_, fun _ _ _ => rfl, rfl, le_max_left ..⟩
    intro i hi j hj
    obtain rfl := Nat.eq_zero_of_le_zero hi
    simp only [Nat.zero_mul,Nat.add_zero,advanceSeries]; exact weights j hj
  | succ n ih =>
    let u := controlState seriesPorts s
    let v : State F := {u with pc := e+3}
    have ⟨ready,next⟩ := guard_prepared st
    have path : DetPath P s u 2 := control_run P e seriesPorts s ports st.pc st.go
    have test := eq_branch_run P u guardLoc ready.pc ready.go
    change temp = p+(n+1+1)*w at stopAddr
    rw [Nat.succ_mul (n+1) w, Nat.succ_mul n w] at stopAddr
    rw [if_neg (by rw [next,ready.scratch]; change p+w ≠ temp; omega)] at test
    have begin_ := RadicalProduct.advance_path I (path.trans test) (t:=t) entry
    have prep : HornerAt v (e+3) src p temp h h f giant 0 := at_pc ready
    obtain ⟨a, done_, saved, charged, room⟩ :=
      horner_loop_run P I (t+3) (e+3) src p temp h h f x giant 0 powers hm hd gx
        (by simpa using hd) small hloc v begin_ prep rows weights hs (by omega) (by omega)
        (.inr (by omega)) (.inr (by change p+w ≤ temp; omega))
    let z := FieldRAM.run raw I (t+3+a)
    let y := (x.comp b)%ₘf
    have result := descendHorner_composition f x b giant h h powers hm hd (sx.trans_le fits) small baby big
    have finish : HornerAt z (e+93) src p temp h 0 f giant y := by
      simpa only [z, raw, y, Nat.add_assoc,Nat.reduceAdd,result] using done_
    obtain ⟨r, z', rotatePath, after, value, framed, feeR, spaceR⟩ :=
      series_rotate P (e+93) src p temp h f giant y z rloc finish (by omega)
    have back := jump_run P z' backLoc (after.pc.trans (by omega)) after.go
    let znext : State F := {z' with pc := e}
    have route : FieldRAM.run raw I ((t+3+a)+(r+1)) = znext :=
      RadicalProduct.advance_path I (rotatePath.trans back) rfl
    have after' : HornerAt znext e src (p+w) temp h h f giant 0 := at_pc after
    have keep (i) (high : 9*f.natDegree+3 ≤ i) (ne : i≠temp)
        (free : i < p+w ∨ p+w+f.natDegree ≤ i) : znext.fields i = s.fields i :=
      (framed i high free).trans (saved i high ne)
    have ysmall : y.natDegree < f.natDegree := natDegree_modByMonic_lt _ hm (fun bad => by simp [bad] at hd)
    have rowNext (i) (hi : i<h) (j) (hj : j<f.natDegree) :
        znext.fields (src+i*f.natDegree+j) = (powers i).coeff j := by
      have lim := Nat.mul_le_mul_right f.natDegree (show i+1≤h by omega)
      rw [Nat.succ_mul] at lim
      exact (keep _ (by omega) (by omega) (.inl (by omega))).trans (rows i hi j hj)
    have weightNext (j) (hj : j<w) : znext.fields (p+w+j) = y.coeff j := by
      by_cases hj' : j<f.natDegree
      · exact value j hj'
      · rw [keep _ (by omega) (by omega) (.inr (by omega)), untouched _ (by omega) (by omega)]
        exact (coeff_eq_zero_of_natDegree_lt (ysmall.trans_le (by omega))).symm
    have nextZero (j) (lo : p+w+w ≤ j) (hi : j<temp) : znext.fields j=0 :=
      (keep _ (by omega) (by omega) (.inr (by change f.natDegree ≤ w at fits; omega))).trans
        (untouched j (by omega) hi)
    obtain ⟨k, exit, values, outside, fee, space⟩ :=
      ih ((t+3+a)+(r+1)) (p+w) y ysmall znext route after' rowNext weightNext nextZero
        (by omega) (by change temp=p+w+(n+1)*w; rw [Nat.succ_mul]; omega)
    refine ⟨3+a+(r+1)+k, ?_⟩
    dsimp only
    rw [show t+(3+a+(r+1)+k)=((t+3+a)+(r+1))+k by omega]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change HornerAt _ _ _ (p+(n+1)*w) _ _ _ _ _ _
      rw [Nat.succ_mul, show p+(n*w+w)=(p+w)+n*w by omega]; exact exit
    · intro i hi j hj
      cases i with
      | zero =>
        simp only [Nat.zero_mul,Nat.add_zero,advanceSeries]
        have hjw : j<w := hj
        exact (outside (p+j) (by omega) (.inl (by omega))).trans
          ((keep _ (by omega) (by omega) (.inl (by omega))).trans (weights j hj))
      | succ i =>
        simpa only [Nat.succ_mul,advanceSeries,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
          using values i (by omega) j hj
    · intro j high free
      exact (outside j high (by change j < p+w+w ∨ temp < j; omega)).trans
        (keep j high (by change j<p+w ∨ temp<j at free; omega)
          (by change j<p+w ∨ temp<j at free; change f.natDegree≤w at fits; omega))
    · rw [fee]
      change z'.fieldOps + _ = _
      rw [feeR, show z.fieldOps = s.fieldOps + h*(4*f.natDegree*f.natDegree+2*f.natDegree*h) from charged,
        Nat.succ_mul n]; ac_rfl
    · change z.fieldSpace ≤ max s.fieldSpace _ at room
      apply space.trans
      change max z'.fieldSpace _ ≤ _
      change f.natDegree ≤ w at fits
      omega

end ANTLocal.Ch20.FastFactor
end
