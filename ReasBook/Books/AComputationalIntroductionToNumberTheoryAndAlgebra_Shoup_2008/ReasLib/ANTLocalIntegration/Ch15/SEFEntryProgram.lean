/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFEntrySource
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFParameterSetup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFEntryTable
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFEntryPorts
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEFEntryProgram
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open CRT.BinaryMerge SEFProduct SEFCollection
open ANT.Ch4.TwoSquaresMachine.Timing (Occurs)

def entryCode:Program:=SEFInputRelocation.initialCode++(SEFParameterSetup.tape 9++
  (RandomIntRAM.deterministicCode ((controlTape SEFEntryPorts.writes).emit 27)++
  (RandomIntRAM.deterministicCode (SEFEntryBuffers.block.emit 46)++SEFEntryTable.tape 73)))

def cost (n y:ℕ):ℕ:=SEFInputRelocation.ticks [(n:ℤ),(y:ℤ)]+
  (4*y+9*(binaryDigits y).length+7)+19+(48+180*((binaryDigits n).length+1))+
  (20+(y-1)*(10+6*y))

theorem ready (P:Program) (n y B:ℕ) (loc:Placed P 0 entryCode) (pos:2 ≤ y)
    (initial:512*((serialize [(n:ℤ),(y:ℤ)]).length+SEFInputRelocation.ticks [(n:ℤ),(y:ℤ)]+1) ≤ B)
    (decode:261+(binaryDigits n).length+(binaryDigits y).length ≤ B)
    (tableRoom:binaryStop ((binaryDigits n).length+1)+y ≤ B) (primes:2*y ≤ B)
    (room:flags (binaryStop ((binaryDigits n).length+1)) y ((binaryDigits n).length+1)+rowCount y ≤ B):
    ∃z,BoundedPath P ⟨0,inputMemory [(n:ℤ),(y:ℤ)]⟩ ⟨104,z⟩ (cost n y) B ∧
      Ready n y ((binaryDigits n).length+1) (binaryStop ((binaryDigits n).length+1))
        (exponents (binaryStop ((binaryDigits n).length+1)) y) B z ∧
      Counters (binaryStop ((binaryDigits n).length+1)) y ((binaryDigits n).length+1) 0 z ∧
      z 212=(matrix (binaryStop ((binaryDigits n).length+1)) y ((binaryDigits n).length+1):ℤ) ∧
      z 213=(flags (binaryStop ((binaryDigits n).length+1)) y ((binaryDigits n).length+1):ℤ) ∧
      z 214=(exponents (binaryStop ((binaryDigits n).length+1)) y:ℤ) ∧
      z 215=(roots (binaryStop ((binaryDigits n).length+1)) y:ℤ):=by
  let v:=(binaryDigits n).length
  let w:=v+1
  let t:=binaryStop w
  have cap:binaryStop w ≤ B:=by dsimp [w,v];omega
  obtain ⟨first,rest⟩:=placed_append (xs:=SEFInputRelocation.initialCode) loc
  obtain ⟨params,rest⟩:=placed_append (xs:=SEFParameterSetup.tape 9) rest
  obtain ⟨ports0,rest⟩:=placed_append (xs:=RandomIntRAM.deterministicCode ((controlTape SEFEntryPorts.writes).emit 27)) rest
  obtain ⟨buffers0,table⟩:=placed_append (xs:=RandomIntRAM.deterministicCode (SEFEntryBuffers.block.emit 46)) rest
  have ports:Occurs P 27 (controlTape SEFEntryPorts.writes):=by
    intro i;exact ports0 i.val i.isLt
  have buffers:Occurs P 46 SEFEntryBuffers.block:=by
    intro i;exact buffers0 i.val i.isLt
  obtain ⟨a,pa,a0,a1,aw,ah,dynamic⟩:=SEFInputRelocation.prefix_path P first (n:ℤ) (y:ℤ)
  have pa':BoundedPath P ⟨0,inputMemory [(n:ℤ),(y:ℤ)]⟩ ⟨9,a⟩ (SEFInputRelocation.ticks [(n:ℤ),(y:ℤ)]) B:=by
    rcases pa with ⟨time,lt,exec,bounded⟩
    exact ⟨time,lt,exec,fun j hj u hu k=>(bounded j hj u hu k).trans initial⟩
  have aw':a 258=(v:ℤ):=by simpa [v]using aw
  obtain ⟨ay,ayb⟩:=SEFEntrySource.archive_y n y a ah
  obtain ⟨b,pb,byv,bf⟩:=SEFParameterSetup.setup_run P 9 v y B a params decode (by omega) aw' ay ayb (boundedPath_final pa')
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
  refine ⟨z,?_,zr,zc,zm,zf,ze,zroot⟩
  apply boundedPath_mono (boundedPath_trans pa' (boundedPath_trans pb (boundedPath_trans pc (boundedPath_trans pd pz))))
  dsimp [cost,v,w,t];omega
end ANTLocal.Ch15.SEFEntryProgram
end
