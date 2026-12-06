/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLPacketGeometry
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEDLPacket
open ANTLocal.IntRAM AKS.IntProgram SEDLInput SEDLTrialMachine
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Timing (Occurs)
open CRT.BitRAM (NaturalWord)

def layout (p q y g a : ℕ) : Geometry :=
  ⟨storeCap (serialize (packet p q y g a)).length,(SEDLRowPack.orderedPrimes y).length,width p,width q⟩

def allocationCode (pc : ℕ) : Program := geometryCode ++
  RandomIntRAM.deterministicCode ((paddedCopy 232 241 233 242).emit (pc+18))

structure Allocated (m : Memory) (p q y g a : ℕ) : Prop where
  input : WordPorts m p q y g a
  geometry : GeomPorts m (layout p q y g a)
  table : m 240=((layout p q y g a).T:ℤ)
  scalar : m 220=(y:ℤ)
  qword : NaturalWord m (layout p q y g a).Q (layout p q y g a).w q
  pword : NaturalWord m (payloadAddress (packet p q y g a) []) (layout p q y g a).w p
  words : ArchivedFields m (archive (serialize (packet p q y g a)).length) (packet p q y g a)
  primes : ∀i<(SEDLRowPack.orderedPrimes y).length, m ((layout p q y g a).T+i)=((SEDLRowPack.orderedPrimes y).getD i 0:ℤ)
  blank : ∀i, (layout p q y g a).zero ≤ i → m i=0

theorem allocate (P : Program) (pc p q y g a : ℕ) (m : Memory) (loc : Placed P pc (allocationCode pc))
    (pkt : PrimePacket m (packet p q y g a) y) (qSmall : q ≤ p) (safe : StoreBound ((layout p q y g a).bound y) m) :
    let l:=layout p q y g a
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+36,z⟩ (26+6*(l.s+l.w)) (l.bound y) ∧ Allocated z p q y g a := by
  let l:=layout p q y g a
  let xs:=packet p q y g a
  let pp:=payloadAddress xs []
  let qp:=payloadAddress xs [p]
  obtain ⟨geo,copy⟩:=placed_append (xs:=geometryCode) loc
  have wp:=word_ports pkt
  obtain ⟨u,start,ports,keep⟩:=geometry_run P pc y l m geo pkt.finish wp.pSize wp.qSize pkt.savedTable safe
  have geoLen : geometryCode.length=18 := rfl
  rw [geoLen] at copy
  have placed : Occurs P (pc+18) (paddedCopy 232 241 233 242) := fun i=>copy i.val (by change i.val<18;exact i.isLt)
  have dest : 259 ≤ l.T := by dsimp [l,layout,storeCap];omega
  have floor : 8192 ≤ archive (serialize xs).length := by dsimp [archive];omega
  have before : qp+l.s ≤ l.T := payload_room [p] [y,g,a] q
  have source : 259 ≤ qp := by dsimp [qp,payloadAddress];omega
  have arrive : l.Q+l.w ≤ l.bound y := by
    dsimp [Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero];omega
  have read : NaturalWord u qp l.s q := ((pkt.words [p] [y,g,a] q rfl).2).transport
    (fun i _=>keep _ (.inr (show 250 < qp+i by omega)))
  obtain ⟨z,walk,padded,frame⟩:=padded_copy_run P (pc+18) (l.bound y) qp l.Q l.s l.w q 232 241 233 242 u placed
    (by intro i hi;simp at hi;rcases hi with h|h|h|h <;> subst i <;> decide)
    ((keep _ (.inl (by decide))).trans wp.qPtr) ports.qdest ((keep _ (.inl (by decide))).trans wp.qSize) ports.width
    source (dest.trans (Nat.le_add_right ..)) (before.trans ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans arrive))) arrive
    ((width_le qSmall).trans (Nat.le_succ _)) (.inl (before.trans (Nat.le_add_right ..))) read (boundedPath_final start)
  have lowPorts (i : ℕ) (hi : 128 ≤ i) (lt : i ≤ 250) : z i=u i := frame _ hi (.inl (by dsimp [Geometry.Q];omega))
  have old (i : ℕ) (hi : 259 ≤ i) (off : i<l.Q ∨ l.Q+l.w ≤ i) : z i=m i :=
    (frame _ (by omega) off).trans (keep _ (.inr (by omega)))
  have oldPorts (i : ℕ) (hi : 128 ≤ i) (lt : i ≤ 240) : z i=m i :=
    (lowPorts _ hi (by omega)).trans (keep _ (.inl (by omega)))
  have srcP : 259 ≤ pp := by dsimp [pp,payloadAddress];omega
  have pend : pp+l.w ≤ l.T := by
    have qend := before
    have plast : pp+l.w ≤ qp := by
      dsimp [pp,qp,payloadAddress,headerOffset,l,layout,Geometry.w,width];simp [serializeInteger];omega
    omega
  have geom : GeomPorts z l := ⟨(lowPorts _ (by decide) (by decide)).trans ports.qdest,
    (lowPorts _ (by decide) (by decide)).trans ports.width,(lowPorts _ (by decide) (by decide)).trans ports.zeros,
    (lowPorts _ (by decide) (by decide)).trans ports.sample,(lowPorts _ (by decide) (by decide)).trans ports.heap,
    (lowPorts _ (by decide) (by decide)).trans ports.raw,(lowPorts _ (by decide) (by decide)).trans ports.count,
    (lowPorts _ (by decide) (by decide)).trans ports.matrix,(lowPorts _ (by decide) (by decide)).trans ports.flags,
    (lowPorts _ (by decide) (by decide)).trans ports.endFlags⟩
  have allWords : WordPorts z p q y g a := by
    rcases wp with ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10⟩
    constructor <;> first | exact (oldPorts _ (by decide) (by decide)).trans p1 | exact (oldPorts _ (by decide) (by decide)).trans p2 |
      exact (oldPorts _ (by decide) (by decide)).trans p3 | exact (oldPorts _ (by decide) (by decide)).trans p4 |
      exact (oldPorts _ (by decide) (by decide)).trans p5 | exact (oldPorts _ (by decide) (by decide)).trans p6 |
      exact (oldPorts _ (by decide) (by decide)).trans p7 | exact (oldPorts _ (by decide) (by decide)).trans p8 |
      exact (oldPorts _ (by decide) (by decide)).trans p9 | exact (oldPorts _ (by decide) (by decide)).trans p10
  have baseQ : l.T ≤ l.Q := Nat.le_add_right ..
  refine ⟨z,boundedPath_mono (boundedPath_trans start walk) (by change 18+(8+6*(l.s+l.w)) ≤ 26+6*(l.s+l.w);omega),
    allWords,geom,(oldPorts _ (by decide) (by decide)).trans pkt.savedTable,(oldPorts _ (by decide) (by decide)).trans pkt.savedScalar,
    padded,(padded_modulus pkt).transport (fun i hi=>old _ (show 259 ≤ pp+i by omega) (.inl (show pp+i<l.Q by change i<l.w at hi;omega))),
    pkt.words.frame (fun i above below=>old _ (by change archive (serialize xs).length ≤ i at above;omega) (.inl (by change i<l.T at below;omega))),
    fun i hi=>(old _ (by omega) (.inl (Nat.add_lt_add_left hi _))).trans (pkt.primes _ hi),?_⟩
  intro i hi
  exact (old _ (by change l.Q+l.w ≤ i at hi;omega) (.inr hi)).trans (pkt.fresh _ (show l.Q ≤ i by change l.Q+l.w ≤ i at hi;omega))

end ANTLocal.Ch15.SEDLPacket
