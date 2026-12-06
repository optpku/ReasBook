/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLCollectionState
import Mathlib.Tactic

/-! Shared external data for every iteration, with concrete disjoint
register assignments for the three modular powers. -/
@[expose] public section
noncomputable section
namespace ANTLocal.Ch15.SEDLRowPack
open ANTLocal.IntRAM AKS.IntProgram ANTLocal.SmoothRelations
open ANTLocal.Ch15.SEDLElim (rowBase)
open ANTLocal.Ch15.SEDLTrialMachine
open CRT.BitRAM (NaturalWord)

def gammaJob : PowerInput := ⟨205,206,207,208⟩
def alphaJob : PowerInput := ⟨209,210,211,212⟩
def unitJob : PowerInput := ⟨213,214,215,216⟩

def paperRegisters (S s v qp g ga a al : ℕ) : List (ℕ × ℕ) :=
  [(205,g),(206,ga),(207,S),(208,s),(209,a),(210,al),(211,S+s),(212,s),
   (213,S+s+s),(214,v),(215,qp),(216,s)]

def rowRegisters (w k S s pp qp r : ℕ) : List (ℕ × ℕ) :=
  [(232,k),(233,r),(243,2*w),(244,qp),(245,w),(247,pp),(235,S),(236,s),(237,S+s),(238,s)]

structure FrozenWord (m : Memory) (w S ptr len value : ℕ) : Prop where
  bits : NaturalWord m ptr len value
  low : stop w≤ptr
  high : ptr+len≤S

structure Inventory {p q : ℕ} (template : Memory) (B H w y r tab flags S s v T pp qp g a gl al : ℕ)
    (γ α : (ZMod p)ˣ) : Prop where
  row : ∀ z∈rowRegisters w (primeBase y).card S s pp qp r, template (H+z.1)=(z.2:ℤ)
  jobs : ∀ z∈paperRegisters S s v qp g gl a al, template (H+260+z.1)=(z.2:ℤ)
  power : ∀ z∈powerRegisters w, template (H+260+z.1)=z.2
  buffers : ProductBuffers (image template H) w
  primes : FactorBase (image template H) w B T r y (orderedPrimes y)
  primeEnd : T+(orderedPrimes y).length≤S
  pWord : FrozenWord template w S pp w p
  qWord : FrozenWord template w S qp w q
  gammaWord : FrozenWord template w S g gl γ.val.val
  alphaWord : FrozenWord template w S a al α.val.val
  short : s≤w
  wide : v≤2*w
  gammaSize : gl≤2*w
  alphaSize : al≤2*w
  qFits : q<2^s
  endFlag : template (H+255)=((flags+((primeBase y).card+1):ℕ):ℤ)

theorem Collecting.word {p q w y H S len r tab flags count ptr n value : ℕ} [Fact q.Prime] {γ α : (ZMod p)ˣ}
    {t : SEDLUnits.Rows y → Trial p q} {template m : Memory}
    (st : Collecting w y H S len r tab flags count γ α t template m) (h : FrozenWord template w S ptr n value)
    (sample : S+len≤H) (before : H≤r) : NaturalWord m ptr n value :=
  h.bits.transport fun j hj => st.fixed _ (by have := h.low; have := h.high; unfold FixedAddress; omega)

theorem materialize {p q B H w y r tab flags S s v T pp qp g a gl al : ℕ}
    [Fact p.Prime] [Fact q.Prime] {γ α : (ZMod p)ˣ} {i : SEDLUnits.Rows y} {t : SEDLUnits.Rows y → Trial p q}
    {template m : Memory}
    (stock : Inventory (q:=q) template B H w y r tab flags S s v T pp qp g a gl al γ α)
    (ready : Collecting w y H S (s+(s+v)) r tab flags i.val γ α t template m)
    (afterS : S+(s+(s+v))≤H) (before : H+771≤r) (room : H+770≤B)
    (drawAbove : stop w≤S) (uBits : NaturalWord m S s (t i).1.val) (vBits : NaturalWord m (S+s) s (t i).2.1.val)
    (hBits : NaturalWord m (S+s+s) v (t i).2.2.val.val) :
    ColdInput m H w B pp T r y gl al v s s s gammaJob alphaJob unitJob γ α (t i) ∧
    Archived m B H (primeBase y).card w q r (rowBase tab w ((primeBase y).card+2) i) (flags+i.val) qp S (S+s) s s
      (t i).1.val (t i).2.1.val := by
  have fixed (j : ℕ) (lo : j<771) (n1 : j≠234) (n2 : j≠239) : m (H+j)=template (H+j) :=
    ready.fixed _ (by unfold FixedAddress; omega)
  have R (id val : ℕ) (mx : id≤247) (n1 : id≠234) (n2 : id≠239)
      (mem : (id,val)∈rowRegisters w (primeBase y).card S s pp qp r) : m (H+id)=(val:ℤ) :=
    (fixed _ (by omega) n1 n2).trans (stock.row _ mem)
  have J (id val : ℕ) (lo : id≤216) (mem : (id,val)∈paperRegisters S s v qp g gl a al) : image m H id=(val:ℤ) := by
    simp only [image,if_pos (by omega : id<259)]
    rw [Nat.add_assoc,(fixed (260+id) (by omega) (by omega) (by omega)),←Nat.add_assoc]
    exact stock.jobs _ mem
  have fmap (j : ℕ) (lo : 205≤j) (hi : j<254) : image m H j=image template H j := by
    simp only [image,if_pos (by omega : j<259),Nat.add_assoc]
    exact fixed _ (by omega) (by omega) (by omega)
  have before' : H≤r := by omega
  have wP := ready.word stock.pWord afterS before'
  have wQ := ready.word stock.qWord afterS before'
  have wG := ready.word stock.gammaWord afterS before'
  have wA := ready.word stock.alphaWord afterS before'
  have qShort : NaturalWord m qp s q := ⟨stock.qFits,fun j hj=>wQ.digits j (hj.trans_le stock.short)⟩
  have img {x n z : ℕ} (hi : stop w≤x) (bits : NaturalWord m x n z) : NaturalWord (image m H) x n z :=
    bits.transport (fun j _=>by simp [image,show ¬x+j<259 by dsimp [stop] at hi; omega])
  have rowImg {x n z : ℕ} (hi : stop w≤x) (bits : NaturalWord m x n z) : NaturalWord (fromHeap m H) x n z :=
    bits.transport (fun j _=>by simp [fromHeap,show ¬x+j<259 by dsimp [stop] at hi; omega])
  have hGa := stock.gammaWord.low
  have hAl := stock.alphaWord.low
  have hQ := stock.qWord.low
  have tGa := stock.gammaWord.high
  have tAl := stock.alphaWord.high
  have tQ := stock.qWord.high
  have su : Sample (image m H) 207 208 S s (2*w) (t i).1.val B :=
    ⟨J _ _ (by decide) (by simp [paperRegisters]),J _ _ (by decide) (by simp [paperRegisters]),
      img drawAbove uBits,by omega,by dsimp [stop] at drawAbove; omega,by have := stock.short; omega⟩
  have sv : Sample (image m H) 211 212 (S+s) s (2*w) (t i).2.1.val B :=
    ⟨J _ _ (by decide) (by simp [paperRegisters]),J _ _ (by decide) (by simp [paperRegisters]),
      img (by omega) vBits,by omega,by dsimp [stop] at drawAbove; omega,by have := stock.short; omega⟩
  have sh : Sample (image m H) 213 214 (S+s+s) v (2*w) (t i).2.2.val.val B :=
    ⟨J _ _ (by decide) (by simp [paperRegisters]),J _ _ (by decide) (by simp [paperRegisters]),
      img (by omega) hBits,by omega,by dsimp [stop] at drawAbove; omega,stock.wide⟩
  have sg : Sample (image m H) 205 206 g gl (2*w) γ.val.val B :=
    ⟨J _ _ (by decide) (by simp [paperRegisters]),J _ _ (by decide) (by simp [paperRegisters]),img hGa wG,
      by omega,by dsimp [stop] at hGa; omega,stock.gammaSize⟩
  have sa : Sample (image m H) 209 210 a al (2*w) α.val.val B :=
    ⟨J _ _ (by decide) (by simp [paperRegisters]),J _ _ (by decide) (by simp [paperRegisters]),img hAl wA,
      by omega,by dsimp [stop] at hAl; omega,stock.alphaSize⟩
  have sq : Sample (image m H) 215 216 qp s (2*w) q B :=
    ⟨J _ _ (by decide) (by simp [paperRegisters]),J _ _ (by decide) (by simp [paperRegisters]),img hQ qShort,
      by have := stock.short; omega,by dsimp [stop] at hQ; omega,by have := stock.short; omega⟩
  have primeStatic : FactorBase (image m H) w B T r y (orderedPrimes y) := by
    have ps := stock.primes
    refine {ps with
      tablePtr := (fmap _ (by decide) (by decide)).trans ps.tablePtr
      endPtr := (fmap _ (by decide) (by decide)).trans ps.endPtr
      rowPtr := (fmap _ (by decide) (by decide)).trans ps.rowPtr
      primes := ?_ }
    intro j hj
    have hi := ps.tableHigh
    have end_ := stock.primeEnd
    have eq := ready.fixed (T+j) (by unfold FixedAddress; omega)
    simpa [image,show ¬T+j<259 by dsimp [stop] at hi; omega,eq] using ps.primes j hj
  refine ⟨⟨wP,stock.pWord.low,by have := stock.pWord.high; omega,R _ _ (by decide) (by decide) (by decide) (by simp [rowRegisters]),
    ?_,⟨fun j hj=>(fmap _ (by omega) (by omega)).trans (stock.buffers.addr j hj)⟩,primeStatic,
    ⟨by decide,by decide,by decide,by decide,⟨_,_,sg,su,hGa,drawAbove⟩,stock.short⟩,
    ⟨by decide,by decide,by decide,by decide,⟨_,_,sa,sv,hAl,by omega⟩,stock.short⟩,
    ⟨by decide,by decide,by decide,by decide,⟨_,_,sh,sq,by omega,hQ⟩,stock.short⟩⟩,?_⟩
  · intro z hz
    have upper : z.1≤242 := by
      simp only [powerRegisters,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    rw [Nat.add_assoc,(fixed _ (by omega) (by omega) (by omega)),←Nat.add_assoc]
    exact stock.power z hz
  · refine ⟨?_,?_,ready.row,?_,?_,?_,wQ,ready.flag,?_,?_⟩
    all_goals first | exact R _ _ (by decide) (by decide) (by decide) (by simp [rowRegisters]) | skip
    · exact ⟨R _ _ (by decide) (by decide) (by decide) (by simp [rowRegisters]),R _ _ (by decide) (by decide) (by decide) (by simp [rowRegisters]),
        rowImg drawAbove uBits,su.room,su.high,su.fits⟩
    · exact ⟨R _ _ (by decide) (by decide) (by decide) (by simp [rowRegisters]),R _ _ (by decide) (by decide) (by decide) (by simp [rowRegisters]),
        rowImg (by omega) vBits,sv.room,sv.high,sv.fits⟩

end ANTLocal.Ch15.SEDLRowPack
