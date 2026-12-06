/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLPacketPrimes
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLPowerKernel
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEDLPacket
open ANTLocal.IntRAM SEDLInput SEDLTrialMachine
open CRT.BitRAM (NaturalWord)
open ANT.Ch4.AdaptiveDivision (binaryDigits_width)

def width (n : ℕ) := (binaryDigits n).length

theorem width_le {n d : ℕ} (bound : n≤d) : width n≤width d := by
  simp only [width,binaryDigits_width];exact max_le_max le_rfl (Nat.size_le_size bound)

theorem word_fits (n : ℕ) : n<2^(width n) := by
  apply (Nat.lt_size_self _).trans_le
  exact Nat.pow_le_pow_right (by decide) (by rw [width,binaryDigits_width];omega)

theorem packet_width (p q y g a : ℕ) : width p ≤ (serialize (packet p q y g a)).length := by
  simp [width,packet,serialize,serializeInteger];omega

theorem archive_above (p q y g a : ℕ) :
    stop (width p+1) ≤ archive (serialize (packet p q y g a)).length := by
  have small:=packet_width p q y g a
  dsimp [stop,archive];omega

/-- Borrow one zero sign cell from the next nonnegative field without changing the archived packet. -/
theorem padded_modulus {m : Memory} {p q y g a : ℕ} (pkt : PrimePacket m (packet p q y g a) y) :
    let xs:=packet p q y g a
    NaturalWord m (payloadAddress xs []) (width p+1) p := by
  let xs:=packet p q y g a
  let l:=(serialize xs).length
  change NaturalWord m (payloadAddress xs []) (width p+1) p
  have raw:=pkt.raw
  have base:NaturalWord m (payloadAddress xs []) (width p) p := (pkt.words [] [q,y,g,a] p rfl).2
  apply base.pad (Nat.le_succ _)
  intro i ge lt
  have ieq : i=width p := by omega
  subst i
  have at_ : payloadAddress xs []+width p=archive l+(3+width p) := by
    simp [payloadAddress,headerOffset,xs,l,Nat.add_assoc]
  have valid : 3+width p<l := by simp [l,xs,packet,width,serialize,serializeInteger];omega
  rw [at_,raw _ (by omega) valid]
  rw [show 3+width p=(2+width p)+1 by omega]
  change (serializeInteger (p:ℤ)++([q,y,g,a] : List ℤ).flatMap serializeInteger).getD (2+width p) 0=0
  have pos : 2+width p=(serializeInteger (p:ℤ)).length := by simp [serializeInteger,width];omega
  rw [pos,List.getD_eq_getElem?_getD,List.getElem?_append_right le_rfl,Nat.sub_self]
  simp [serializeInteger]

structure WordPorts (m : Memory) (p q y g a : ℕ) : Prop where
  pPtr : m 230=(payloadAddress (packet p q y g a) []:ℤ)
  pSize : m 231=(width p:ℤ)
  qPtr : m 232=(payloadAddress (packet p q y g a) [p]:ℤ)
  qSize : m 233=(width q:ℤ)
  yPtr : m 234=(payloadAddress (packet p q y g a) [p,q]:ℤ)
  ySize : m 235=(width y:ℤ)
  gPtr : m 236=(payloadAddress (packet p q y g a) [p,q,y]:ℤ)
  gSize : m 237=(width g:ℤ)
  aPtr : m 238=(payloadAddress (packet p q y g a) [p,q,y,g]:ℤ)
  aSize : m 239=(width a:ℤ)

set_option maxRecDepth 8192 in
theorem word_ports {m : Memory} {p q y g a : ℕ} (pkt : PrimePacket m (packet p q y g a) y) : WordPorts m p q y g a := by
  let xs:=packet p q y g a
  let sign:=packetSign xs
  have data : Saved m 230 sign [width p,width q,width y,width g,width a] := by
    simpa only [widths,packet,List.map_cons,List.map_nil,Int.natAbs_natCast,width,xs,sign] using pkt.ports
  rcases data with ⟨pp,wp,pq,wq,py,wy,pg,wg,pa,wa,_⟩
  refine ⟨pp.trans ?_,wp,pq.trans ?_,wq,py.trans ?_,wy,pg.trans ?_,wg,pa.trans ?_,wa⟩
  all_goals apply congrArg Int.ofNat
  all_goals simp [payloadAddress,sign,packetSign,headerOffset,serializeInteger,xs,width] <;> omega

end ANTLocal.Ch15.SEDLPacket
