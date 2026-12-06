/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLPacketDescriptors
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLPacketRoom
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEDLPacket
open ANTLocal.IntRAM AKS.IntProgram SEDLInput SEDLRowPack
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine

set_option maxRecDepth 8192

def entryCode : Program := packetPrimeCode ++ (allocationCode 76 ++ installDescriptors)
theorem entry_length : entryCode.length=237 := rfl

def entryCost (p q y g a : ℕ) :=
  let n:=(serialize (packet p q y g a)).length
  let l:=layout p q y g a
  ((5*n+36)+(4*y+9*width y+9)+(5+(y-1)*(10+6*y)))+(26+6*(l.s+l.w))+125

/-- The geometry can be bounded at every prefix after the parameter has become
available. Before that point the unary decoder already has its own prefix bound. -/
theorem allocation_bound (p q y g a j : ℕ) (qSmall : q ≤ p)
    (cutoff : y ≤ (layout p q y g a).T*(j+1)) :
    let T:=(layout p q y g a).T
    (layout p q y g a).bound y ≤ 2048*(2*T*(j+1)+1)^3 := by
  let l:=layout p q y g a
  let xs:=packet p q y g a
  let T:=l.T
  have n:=packet_width p q y g a
  have vp : l.v ≤ T := by dsimp [l,T,layout,storeCap];omega
  have sq : l.s ≤ l.v := width_le qSmall
  have kk : l.k ≤ y+1 := by
    change (orderedPrimes y).length ≤ y+1
    simpa only [orderedPrimes,List.length_ofFn,ANTLocal.SmoothRelations.primeBase,Finset.card_range] using
      (@Finset.card_filter_le ℕ (Finset.range (y+1)) Nat.Prime _)
  have cap:=l.cap_polynomial y vp (sq.trans vp) kk
  change y ≤ T*(j+1) at cutoff
  have tl : T ≤ T*(j+1) := by nlinarith
  apply cap.trans
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by change T+y+1 ≤ _;nlinarith) _)

def storeCoefficient : ℕ := 2048*16385^3

theorem dynamic_envelope (n j : ℕ) : 2048*(2*storeCap n*(j+1)+1)^3 ≤ storeCoefficient*(n+j+1)^6 := by
  let X:=n+j+1
  have cap : 2*storeCap n ≤ 16384*X := by dsimp [storeCap,X];omega
  have step : j+1 ≤ X := by dsimp [X];omega
  have prod:=Nat.mul_le_mul cap step
  have one : 1 ≤ X^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have arg : 2*storeCap n*(j+1)+1 ≤ 16385*X^2 := by nlinarith
  calc
    _ ≤ 2048*(16385*X^2)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left arg _)
    _ = _ := by dsimp [X,storeCoefficient];ring

theorem run_entry (P : Program) (p q y g a : ℕ) (cut : 2 ≤ y) (qSmall : q ≤ p) (loc : Placed P 0 entryCode) :
    let xs:=packet p q y g a
    let l:=layout p q y g a
    ∃ m z t, t ≤ entryCost p q y g a ∧ run P ⟨0,inputMemory xs⟩ t=some ⟨237,z⟩ ∧
      Allocated m p q y g a ∧ Installed z m p q y g a ∧ StoreBound (l.bound y) z ∧
      (∀j ≤ t,∀u,run P ⟨0,inputMemory xs⟩ j=some u → StoreBound (2048*(2*l.T*(j+1)+1)^3) u.memory) ∧
      l.bound y ≤ 2048*(2*l.T*(t+1)+1)^3 := by
  intro xs l
  obtain ⟨prime,later⟩:=placed_append (xs:=packetPrimeCode) loc
  obtain ⟨alloc,desc⟩:=placed_append (xs:=allocationCode 76) later
  obtain ⟨u,t0,c0,w0,pkt,small,early,ys⟩:=packet_primes_run P p q y g a cut prime
  have room : l.T+y ≤ l.bound y := by dsimp [Geometry.bound];omega
  obtain ⟨m,path1,all⟩:=allocate P 76 p q y g a u alloc pkt qSmall (fun i=>(small t0 le_rfl _ w0 i).trans room)
  obtain ⟨z,path2,done_⟩:=install P 112 p q y g a m desc all (boundedPath_final path1)
  have final:=boundedPath_final path2
  obtain ⟨t1,c1,w1,b1⟩:=path1
  obtain ⟨t2,c2,w2,b2⟩:=path2
  change y ≤ l.T*(t0+1) at ys
  have upto (t : ℕ) (h : t0 ≤ t) : l.bound y ≤ 2048*(2*l.T*(t+1)+1)^3 :=
    allocation_bound p q y g a t qSmall (ys.trans (Nat.mul_le_mul_left _ (by omega)))
  have rest (i : ℕ) : run P ⟨0,inputMemory xs⟩ (t0+i)=run P ⟨76,u⟩ i := by
    rw [SEFParameterSetup.setupRun_add,w0];rfl
  have last (i : ℕ) : run P ⟨0,inputMemory xs⟩ (t0+t1+i)=run P ⟨112,m⟩ i := by
    rw [Nat.add_assoc,rest,SEFParameterSetup.setupRun_add,w1];rfl
  refine ⟨m,z,t0+t1+t2,by dsimp [entryCost,width];omega,by rw [last];exact w2,all,done_,final,?_,upto _ (by omega)⟩
  intro j hj u hit
  by_cases h0 : j ≤ t0
  · have b:=early j h0 u hit
    have exp : 2*l.T*(j+1) ≤ 2048*(2*l.T*(j+1)+1)^3 := by
      set x:=2*l.T*(j+1);ring_nf;omega
    exact fun i=>(b i).trans exp
  by_cases h1 : j ≤ t0+t1
  · rw [show j=t0+(j-t0) by omega,rest] at hit
    exact fun i=>(b1 _ (by omega) u hit i).trans (upto _ (by omega))
  · rw [show j=t0+t1+(j-(t0+t1)) by omega,last] at hit
    exact fun i=>(b2 _ (by omega) u hit i).trans (upto _ (by omega))
end ANTLocal.Ch15.SEDLPacket
