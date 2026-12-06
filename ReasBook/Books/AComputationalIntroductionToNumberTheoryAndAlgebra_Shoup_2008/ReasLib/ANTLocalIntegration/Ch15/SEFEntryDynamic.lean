/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFEntryFlags
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFSetupDynamic
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFEntryDynamic
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open CRT.BinaryMerge SEFProduct SEFCollection
open ANT.Ch4.TwoSquaresMachine.Timing (Occurs)

def SmallThrough (P:Program) (n y M cut:ℕ):Prop:=
  ∀j≤cut,∀u,run P ⟨0,inputMemory [(n:ℤ),(y:ℤ)]⟩ j=some u→StoreBound (M*(j+1)) u.memory

theorem ready_timed (P:Program) (n y M B:ℕ) (loc:Placed P 0 SEFEntryFlags.entryCode) (pos:2≤y)
    (initial:512*((serialize [(n:ℤ),(y:ℤ)]).length+SEFInputRelocation.ticks [(n:ℤ),(y:ℤ)]+1)≤M)
    (decode:261+(binaryDigits n).length+(binaryDigits y).length≤M) (mb:M≤B) (yb:y≤B)
    (tableRoom:binaryStop ((binaryDigits n).length+1)+y≤B) (primes:2*y≤B)
    (room:flags (binaryStop ((binaryDigits n).length+1)) y ((binaryDigits n).length+1)+rowCount y≤B):
    let w:=(binaryDigits n).length+1
    let t:=binaryStop w
    ∃z fuel cut,fuel≤SEFEntryFlags.cost n y ∧ cut≤fuel ∧
      run P ⟨0,inputMemory [(n:ℤ),(y:ℤ)]⟩ fuel=some ⟨113,z⟩ ∧
      (∀j≤fuel,∀u,run P ⟨0,inputMemory [(n:ℤ),(y:ℤ)]⟩ j=some u→StoreBound B u.memory) ∧
      SmallThrough P n y M cut ∧ y≤M*(cut+1) ∧
      Ready n y w t (exponents t y) B z ∧ Counters t y w 0 z ∧
      z 212=(matrix t y w:ℤ) ∧ z 213=(flags t y w:ℤ) ∧
      z 214=(exponents t y:ℤ) ∧ z 215=(roots t y:ℤ) ∧
      ∀i<rowCount y,z (flags t y w+i)=0:=by
  dsimp only
  let v:=(binaryDigits n).length
  let w:=v+1
  let t:=binaryStop w
  have cap:binaryStop w ≤ B:=by dsimp [w,v];omega
  obtain ⟨initialCode,flagCode⟩:=placed_append (xs:=SEFEntryProgram.entryCode) loc
  obtain ⟨first,rest⟩:=placed_append (xs:=SEFInputRelocation.initialCode) initialCode
  obtain ⟨params,rest⟩:=placed_append (xs:=SEFParameterSetup.tape 9) rest
  obtain ⟨ports0,rest⟩:=placed_append (xs:=RandomIntRAM.deterministicCode ((controlTape SEFEntryPorts.writes).emit 27)) rest
  obtain ⟨buffers0,table⟩:=placed_append (xs:=RandomIntRAM.deterministicCode (SEFEntryBuffers.block.emit 46)) rest
  have ports:Occurs P 27 (controlTape SEFEntryPorts.writes):=by
    intro i;exact ports0 i.val i.isLt
  have buffers:Occurs P 46 SEFEntryBuffers.block:=by
    intro i;exact buffers0 i.val i.isLt
  obtain ⟨a,pa,a0,a1,aw,ah,dynamic⟩:=SEFInputRelocation.prefix_path P first (n:ℤ) (y:ℤ)
  obtain ⟨H,hH,hExec,hBound⟩:=pa
  have aSmall:StoreBound M a:=fun i=>(hBound H le_rfl _ hExec i).trans initial
  have headBound:∀j≤H,∀u,run P ⟨0,inputMemory [(n:ℤ),(y:ℤ)]⟩ j=some u→StoreBound B u.memory:=
    fun j hj u hu i=>(hBound j hj u hu i).trans (initial.trans mb)
  have aw':a 258=(v:ℤ):=by simpa [v]using aw
  obtain ⟨ay,ayb⟩:=SEFEntrySource.archive_y n y a ah
  obtain ⟨b,T,tBound,tExec,byv,bf,tStatic,tDynamic,tDecoded⟩:=SEFParameterSetup.setup_all P 9 v y M B a params decode aw' ay ayb aSmall mb yb
  have pb:BoundedPath P ⟨9,a⟩ ⟨27,b⟩ (4*y+9*(binaryDigits y).length+7) B:=⟨T,tBound,tExec,tStatic⟩
  have bw:b 258=(v:ℤ):=(bf _ (by decide)).trans aw'
  obtain ⟨c,pc,cp,ct,ci,cy,ct0,ce,cs,cl,cf⟩:=SEFEntryPorts.ports_run P 27 v y B b ports bw byv cap (by omega) (boundedPath_final pb)
  have cw:CRT.BitRAM.NaturalWord c 259 w n:=(SEFEntrySource.archive_modulus n y a ah).transport
    (fun i hi=>(cf _ (by omega)).trans (bf _ (by omega)))
  obtain ⟨d,pd,dp,dw,dh,dpad,df,dlow⟩:=SEFEntryBuffers.buffers_run P 46 n w B c buffers cp (by omega) cap ci ce cs cl cw (boundedPath_final pc)
  have reg (i:ℕ) (lo:128 ≤ i) (hi:i<259):d i=c i:=df i lo (.inl hi)
  have d27:d 27=(y:ℤ):=(dlow 27 (by decide)).trans cy
  obtain ⟨z,pz,zr,zc,zm,zf,ze,zroot⟩:=SEFEntryTable.table_ready P 73 n t y w B d table pos (by omega) le_rfl room tableRoom primes dp
    ((reg _ (by decide) (by decide)).trans ct) d27
    ((dlow 28 (by decide)).trans ct0) dw dh dpad (boundedPath_final pd)
  have atFlags:Occurs P 104 SEFEntryFlags.clear:=fun i=>flagCode i.val i.isLt
  obtain ⟨out,flagsPath,outReady,outCount,outFlags,outFrame⟩:=SEFEntryFlags.clear_run P 104 n t y w B z atFlags zr zc zf room
  have tailPath:=boundedPath_trans pc (boundedPath_trans pd (boundedPath_trans pz flagsPath))
  obtain ⟨R,rBound,rExec,rStatic⟩:=tailPath
  have actual:run P ⟨0,inputMemory [(n:ℤ),(y:ℤ)]⟩ (H+T+R)=some ⟨113,out⟩:=by
    rw[Nat.add_assoc,SEFParameterSetup.setupRun_add,hExec,Option.bind_some,SEFParameterSetup.setupRun_add,tExec,Option.bind_some]
    exact rExec
  have all:∀j≤H+T+R,∀u,run P ⟨0,inputMemory [(n:ℤ),(y:ℤ)]⟩ j=some u→StoreBound B u.memory:=by
    intro j hj u hu
    by_cases first:j≤H
    · exact headBound j first u hu
    · rw[show j=H+(j-H) by omega,SEFParameterSetup.setupRun_add,hExec,Option.bind_some]at hu
      by_cases second:j-H≤T
      · exact tStatic _ second u hu
      · rw[show j-H=T+(j-H-T) by omega,SEFParameterSetup.setupRun_add,tExec,Option.bind_some]at hu
        exact rStatic _ (by omega) u hu
  have early:SmallThrough P n y M (H+T):=by
    intro j hj u hu
    by_cases first:j≤H
    · intro i;have le:=(hBound j first u hu i).trans initial
      exact le.trans (by nlinarith)
    · rw[show j=H+(j-H) by omega,SEFParameterSetup.setupRun_add,hExec,Option.bind_some]at hu
      intro i;exact (tDynamic (j-H) (by omega) u hu i).trans (Nat.mul_le_mul_left M (by omega))
  refine ⟨out,H+T+R,H+T,?_,by omega,actual,all,early,tDecoded.trans (Nat.mul_le_mul_left M (by omega)),
    outReady,outCount,(outFrame _ (by decide) (by decide)).trans zm,(outFrame _ (by decide) (by decide)).trans zf,
    (outFrame _ (by decide) (by decide)).trans ze,(outFrame _ (by decide) (by decide)).trans zroot,outFlags⟩
  dsimp[SEFEntryFlags.cost,SEFEntryProgram.cost,v,w,t]at rBound ⊢
  omega
end ANTLocal.Ch15.SEFEntryDynamic
end
