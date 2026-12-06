/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLPacketParameter
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SmoothPrimeTable
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLAcceptedRow
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEDLPacket
open ANTLocal.IntRAM AKS.IntProgram SEDLInput
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine CRT.BinaryMerge
open ANT.Ch4.TwoSquaresMachine.Timing (Occurs)

theorem ordered_prime_list (y : ℕ) : SEFProduct.primeList y=SEDLRowPack.orderedPrimes y := rfl

def primePorts : List ControlWrite := [.copy 27 220,.copy 28 240]
def primeCode (pc : ℕ) : Program := RandomIntRAM.deterministicCode ((controlTape primePorts).emit pc) ++
  SmoothPrimeTest.tableCode (pc+2)

theorem build_primes (P : Program) (pc y t B : ℕ) (m : Memory) (loc : Placed P pc (primeCode pc))
    (positive : 2≤y) (low : 259≤t) (room : t+y≤B) (val : m 220=(y:ℤ)) (base : m 240=(t:ℤ)) (safe : StoreBound B m) :
    let ps:=SEDLRowPack.orderedPrimes y
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+16,z⟩ (5+(y-1)*(10+6*y)) B ∧ z 26=((t+ps.length:ℕ):ℤ) ∧
      z 27=(y:ℤ) ∧ z 28=(t:ℤ) ∧ (∀i<ps.length,z (t+i)=(ps.getD i 0:ℤ)) ∧
      ∀i,29 ≤ i → (i<t ∨ t+ps.length ≤ i) → z i=m i := by
  let a:=Function.update m 27 (m 220)
  let b:=Function.update a 28 (a 240)
  have tr : ControlTrace B primePorts m b := ControlTrace.copy (safe _) (ControlTrace.copy
    (show (a 240).natAbs≤B by change (m 240).natAbs≤B;exact safe _) (.empty _))
  obtain ⟨config,sieve⟩:=placed_append (xs:=RandomIntRAM.deterministicCode ((controlTape primePorts).emit pc)) loc
  have at_ : Occurs P pc (controlTape primePorts) := fun i=>config i.val (by change i.val<2;exact i.isLt)
  have start:=controlTape_run P pc B primePorts m b at_ tr safe
  have cutoff : b 27=(y:ℤ) := (Function.update_of_ne (by decide) _ _).trans ((Function.update_self ..).trans val)
  have location : b 28=(t:ℤ) := (Function.update_self ..).trans ((Function.update_of_ne (by decide) _ _).trans base)
  obtain ⟨z,walk,stop,data,frame⟩:=SmoothPrimeTest.tableCode_run P (pc+2) y t B b sieve positive low room cutoff location (boundedPath_final start)
  refine ⟨z,boundedPath_mono (boundedPath_trans start walk) (by change 2+(3+_)≤5+_;omega),stop,
    (frame _ (by decide) (.inl (by omega))).trans cutoff,(frame _ (by decide) (.inl (by omega))).trans location,data,?_⟩
  intro i lo off
  exact (frame i (by omega) off).trans ((Function.update_of_ne (by omega) _ _).trans (Function.update_of_ne (by omega) _ _))

def packetPrimeCode : Program := inputCapture ++ (parameterCode 40 ++ primeCode 60)

structure PrimePacket (m : Memory) (xs : List ℤ) (y : ℕ) : Prop where
  ports : Saved m 230 (packetSign xs) (widths xs)
  words : ArchivedFields m (archive (serialize xs).length) xs
  raw : RawArchive m xs
  savedScalar : m 220=(y:ℤ)
  savedTable : m 240=(storeCap (serialize xs).length:ℤ)
  scalar : m 27=(y:ℤ)
  table : m 28=(storeCap (serialize xs).length:ℤ)
  finish : m 26=((storeCap (serialize xs).length+(SEDLRowPack.orderedPrimes y).length:ℕ):ℤ)
  primes : ∀i<(SEDLRowPack.orderedPrimes y).length,
    m (storeCap (serialize xs).length+i)=((SEDLRowPack.orderedPrimes y).getD i 0:ℤ)
  fresh : ∀j, storeCap (serialize xs).length+(SEDLRowPack.orderedPrimes y).length ≤ j → m j=0

/-- Start with the original input and reach the first free cell after the canonical prime
table. Every intermediate integer is bounded in terms of the elapsed ticks and packet size. -/
theorem packet_primes_run (P : Program) (p q y g a : ℕ) (pos : 2≤y) (loc : Placed P 0 packetPrimeCode) :
    let xs:=packet p q y g a
    let l:=(serialize xs).length
    let M:=storeCap l
    ∃ z t, t≤(5*l+36)+(4*y+9*(binaryDigits y).length+9)+(5+(y-1)*(10+6*y)) ∧
      run P ⟨0,inputMemory xs⟩ t=some ⟨76,z⟩ ∧ PrimePacket z xs y ∧
      (∀j≤t,∀u,run P ⟨0,inputMemory xs⟩ j=some u → StoreBound (M+y) u.memory) ∧
      (∀j≤t,∀u,run P ⟨0,inputMemory xs⟩ j=some u → StoreBound (2*M*(j+1)) u.memory) ∧ y≤M*(t+1) := by
  intro xs l M
  obtain ⟨entry,rest⟩:=placed_append (xs:=inputCapture) loc
  obtain ⟨decode,pr⟩:=placed_append (xs:=parameterCode 40) rest
  obtain ⟨m,boot,edge,saved,words,raw,free⟩:=packet_input_run P p q y g a entry
  obtain ⟨u,n,t1,read,scalar,table,ports,keep,fr,all,dyn,capY⟩:=
    decode_parameter P 40 p q y g a (M+y) m decode edge saved words (boundedPath_final boot)
      (Nat.le_add_right ..) (Nat.le_add_left ..)
  obtain ⟨k,t0,start,b0⟩:=boot
  obtain ⟨z,sieve,ptr,val,base,rows,high⟩:=build_primes P 60 y M (M+y) u pr pos
    (by dsimp [M,storeCap];omega) le_rfl scalar table (all n le_rfl _ read)
  obtain ⟨h,t2,stop,b2⟩:=sieve
  have old (j : ℕ) (lo : 29 ≤ j) (sm : j<M) : z j=u j := high _ lo (.inl sm)
  have loB : 8192≤archive (serialize xs).length := by dsimp [archive];omega
  have Mbig : 8192≤M := by dsimp [M,storeCap];omega
  have resume (j : ℕ) : run P ⟨0,inputMemory xs⟩ (k+j)=run P ⟨40,m⟩ j := by
    rw [SEFParameterSetup.setupRun_add,start];rfl
  have after (j : ℕ) : run P ⟨0,inputMemory xs⟩ (k+n+j)=run P ⟨60,u⟩ j := by
    rw [Nat.add_assoc,resume,SEFParameterSetup.setupRun_add,read];rfl
  change k≤5*l+36 at t0
  change n≤4*y+9*(binaryDigits y).length+9 at t1
  change h≤5+(y-1)*(10+6*y) at t2
  change y≤M*(n+1) at capY
  refine ⟨z,k+n+h,by omega,by rw [after];exact stop,?_,?_,?_,by nlinarith⟩
  · refine ⟨ports.frame (fun i lo hi=>old _ (by omega) (by change i<230+2*5 at hi;omega)),
      keep.frame (fun i hi lt=>old _ (by change archive (serialize xs).length ≤ i at hi;omega) lt),?_,(old _ (by decide) (by omega)).trans scalar,(old _ (by decide) (by omega)).trans table,val,base,ptr,rows,?_⟩
    · intro j min max
      have inside : archive l+j<M := by dsimp [M,storeCap,archive];omega
      change z (archive l+j)=_
      have hi : 259≤archive l+j := by dsimp [archive];omega
      exact (old _ (by omega) inside).trans ((fr _ hi).trans (raw j min max))
    · intro j hj
      change M+_ ≤ j at hj
      exact (high _ (by omega) (.inr hj)).trans ((fr _ (by omega)).trans (free _ (show M≤j by omega)))
  · intro j hj v got
    by_cases initial : j≤k
    · exact fun i=>(b0 _ initial v got i).trans (Nat.le_add_right ..)
    by_cases middle : j≤k+n
    · rw [show j=k+(j-k) by omega,resume] at got
      exact all _ (by omega) v got
    · rw [show j=k+n+(j-(k+n)) by omega,after] at got
      exact b2 _ (by omega) v got
  · intro j hj v got
    by_cases initial : j≤k
    · exact fun i=>(b0 _ initial v got i).trans (by nlinarith)
    by_cases middle : j≤k+n
    · rw [show j=k+(j-k) by omega,resume] at got
      exact fun i=>(dyn _ (by omega) v got i).trans (by
        have lower:=Nat.mul_le_mul_left M (show j-k+1≤j+1 by omega);nlinarith)
    · rw [show j=k+n+(j-(k+n)) by omega,after] at got
      exact fun i=>(b2 _ (by omega) v got i).trans (by
        have lower:=Nat.mul_le_mul_left M (show n+1≤j+1 by omega);nlinarith)

end ANTLocal.Ch15.SEDLPacket
