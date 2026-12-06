/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFParameterSetup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFDecodeRelocation
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFParameterSetup
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open CRT.BinaryMerge SEFUnaryDecode
open AntStatements.Ch9.RN (prefixNat prefixNat_binaryDigits)
open ANT.Ch4.TwoSquaresMachine.Timing (Occurs)

theorem setupRun_add (P:Program) (s:State) (a b:ℕ):
    run P s (a+b)=(run P s a).bind (fun u=>run P u b):=by
  induction b with
  | zero=>simp[run]
  | succ b ih=>rw[Nat.add_succ,run,ih,Option.bind_assoc];rfl

private theorem decode_past {P:Program} {s z:State} {t k:ℕ}
    (h:run P s (t+k)=some z):∃u,run P s t=some u:=by
  induction k generalizing z with
  | zero=>exact ⟨z,h⟩
  | succ k ih=>
    rw[Nat.add_succ,run]at h
    cases prev:run P s (t+k) with
    | none=>simp[prev]at h
    | some u=>exact ih prev

theorem setup_all (P:Program) (pc v y M B:ℕ) (m:Memory)
    (loc:Placed P pc (tape pc)) (bound:261+v+(binaryDigits y).length ≤ M)
    (nw:m 258=(v:ℤ)) (yw:m (260+v)=((binaryDigits y).length:ℤ))
    (yd:∀i<(binaryDigits y).length,m (261+v+i)=((binaryDigits y).getD i 0:ℤ))
    (safe:StoreBound M m) (mb:M≤B) (yb:y≤B):
    ∃z t,t ≤ 4*y+9*(binaryDigits y).length+7 ∧
      run P ⟨pc,m⟩ t=some ⟨pc+18,z⟩ ∧ z 220=(y:ℤ) ∧
      (∀i,226 ≤ i → z i=m i) ∧
      (∀j≤t,∀u,run P ⟨pc,m⟩ j=some u→StoreBound B u.memory) ∧
      (∀j≤t,∀u,run P ⟨pc,m⟩ j=some u→StoreBound (M*(j+1)) u.memory) ∧
      y ≤ M*(t+1):=by
  let u:=(binaryDigits y).length
  let a:=Function.update m 223 ((260+v:ℕ):ℤ)
  let b:=Function.update a 224 (u:ℤ)
  let c:=Function.update b 223 ((260+v+u:ℕ):ℤ)
  let d:=Function.update c 223 ((261+v+u:ℕ):ℤ)
  let e:=Function.update d 220 0
  let f:=Function.update e 225 0
  have trace:ControlTrace M setup m f:=by
    apply ControlTrace.next (x:=(v:ℤ)) (y:=260) (z:=((260+v:ℕ):ℤ))
    · exact congrArg some nw
    · rfl
    · simp [arithmetic];ring
    · change 260+v ≤ M;omega
    change ControlTrace M (setup.drop 1) a f
    apply ControlTrace.next (x:=(u:ℤ)) (y:=0) (z:=(u:ℤ))
    · have index:a 223=((260+v:ℕ):ℤ):=Function.update_self ..
      have data:a (260+v)=(u:ℤ):=(Function.update_of_ne (by omega) _ _).trans yw
      simp only [ANTLocal.IntRAM.read,index,Int.natCast_nonneg,↓reduceIte,Int.toNat_natCast,data]
    · rfl
    · simp [arithmetic]
    · change u ≤ M;omega
    change ControlTrace M (setup.drop 2) b f
    apply ControlTrace.next (x:=((260+v:ℕ):ℤ)) (y:=(u:ℤ)) (z:=((260+v+u:ℕ):ℤ))
    · simp [ANTLocal.IntRAM.read,b,a]
    · exact congrArg some (Function.update_self ..)
    · simp [arithmetic]
    · change 260+v+u ≤ M;omega
    change ControlTrace M (setup.drop 3) c f
    apply ControlTrace.next (x:=((260+v+u:ℕ):ℤ)) (y:=1) (z:=((261+v+u:ℕ):ℤ))
    · exact congrArg some (Function.update_self ..)
    · rfl
    · simp [arithmetic];ring
    · change 261+v+u ≤ M;exact bound
    change ControlTrace M (setup.drop 4) d f
    exact ControlTrace.literal (by simp) (ControlTrace.literal (by simp) (.empty _))
  have framing (i:ℕ) (hi:226 ≤ i):f i=m i:=by
    apply trace.frame
    simp [setup,ControlWrite.literal];omega
  obtain ⟨init,rest⟩:=placed_append (xs:=RandomIntRAM.deterministicCode ((controlTape setup).emit pc)) loc
  have located:Occurs P pc (controlTape setup):=by
    intro i
    exact init i.val (by change i.val<6;exact i.isLt)
  have head:=controlTape_run P pc M setup m f located trace safe
  have tail:Placed P (pc+6) (decodeCode (pc+6)):=rest
  have fit:result (fun i=>(binaryDigits y).getD i 0) u 0=y:=by
    simp only [result,zero_mul,zero_add]
    exact prefixNat_binaryDigits y
  have digits (i:ℕ) (hi:i<u):(binaryDigits y).getD i 0<2:=by
    rw [←List.getElem_eq_getD (h:=hi)]
    by_cases yz:y=0
    · subst y
      have eq:i=0:=by
        have hi':i<1:=by simpa only [u,binaryDigits,↓reduceIte,List.length_cons,List.length_nil]using hi
        omega
      subst i;norm_num [binaryDigits]
    · apply Nat.digits_lt_base (by decide : 1<2)
      have eq:binaryDigits y=Nat.digits 2 y:=by simp only [binaryDigits,if_neg yz]
      rw [←eq]
      exact List.getElem_mem hi

  have fSafe:StoreBound M f:=boundedPath_final head
  have wideSafe:StoreBound B f:=fun i=>(boundedPath_final head i).trans (by omega)
  obtain ⟨z,path,zv,zp,zr,zf⟩:=decode_loop (decodeCode 0) 0 (261+v) u 0 B
    (fun i=>(binaryDigits y).getD i 0) f (fun _ _=>by simp only[Nat.zero_add])
    (by omega) (by rw[fit];omega) (by omega) digits
    (fun i hi=>(framing _ (by omega)).trans (yd i hi))
    (by simp[f,e]) (by simp[f,e,d]) (by simp[f,e,d,c,b]) wideSafe
  obtain ⟨T,hT,exec,big⟩:=path
  have good:SEFDecodeSafety.Good (261+v) M f ⟨0,f⟩:=by
    refine ⟨?_,?_,?_,?_,fun _ _=>rfl⟩
    · simp[f,e,d,c,b,remaining]
    · intro h;exact (h.1 rfl).elim
    · simp[f,e,d,c,b,pointer,remaining]
    · simp[f,bit]
  obtain ⟨lift,dynamic⟩:=SEFDecodeSafety.prefix_lift_bound P (pc+6) (261+v) M f tail ⟨0,f⟩ ⟨12,z⟩ T
    (by omega) (by omega) fSafe good fSafe (by simpa using exec)
  have lifted:run P ⟨pc+6,f⟩ T=some ⟨pc+18,z⟩:=by simpa[SEFDecodeSafety.shifted,Nat.add_assoc]using lift
  obtain ⟨H,hH,hRun,hBound⟩:=head
  simp only[setup,List.length_cons,List.length_nil,Nat.reduceAdd]at hRun hH
  have hv:z 220=(y:ℤ):=by simpa only[fit]using zv
  have all:∀j≤H+T,∀u,run P ⟨pc,m⟩ j=some u→StoreBound (M*(j+1)) u.memory:=by
    intro j hj u reach
    by_cases early:j≤H
    · intro i;exact (hBound j early u reach i).trans (by nlinarith)
    · rw[show j=H+(j-H) by omega,setupRun_add,hRun,Option.bind_some]at reach
      have low:StoreBound (M*((j-H)+1)) u.memory:=dynamic (j-H) (by omega) u (by simpa[SEFDecodeSafety.shifted]using reach)
      intro i;exact (low i).trans (Nat.mul_le_mul_left M (by omega))
  have total:run P ⟨pc,m⟩ (H+T)=some ⟨pc+18,z⟩:=by
    rw[setupRun_add,hRun,Option.bind_some];exact lifted
  refine ⟨z,H+T,?_,total,hv,fun i hi=>(zf i hi).trans (framing i hi),?_,all,?_⟩
  · have hH':H≤6:=by simpa[setup]using hH
    simpa only[fit,Nat.sub_zero,u]using (show H+T≤4*result (fun i=>(binaryDigits y).getD i 0) u 0+9*u+7 by omega)
  · intro j hj u reach
    by_cases early:j≤H
    · exact fun i=>(hBound j early u reach i).trans mb
    · rw[show j=H+(j-H) by omega,setupRun_add,hRun,Option.bind_some]at reach
      obtain ⟨q,hq⟩:=decode_past (t:=j-H) (k:=T-(j-H))
        (by simpa only[Nat.add_sub_of_le (show j-H≤T by omega)]using exec)
      have lifted:=SEFDecodeSafety.run_lift P (pc+6) tail ⟨0,f⟩ q (j-H) hq
      have equal:SEFDecodeSafety.shifted (pc+6) q=u:=Option.some.inj (lifted.symm.trans (by simpa[SEFDecodeSafety.shifted]using reach))
      subst u;exact big (j-H) (by omega) q hq
  · have size:=(all (H+T) le_rfl _ total) 220
    simpa[hv]using size
end ANTLocal.Ch15.SEFParameterSetup
end
