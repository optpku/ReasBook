/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLCycleCertificate
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLPacketDescriptors
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLPacketRoom
import Mathlib.Tactic

@[expose] public section
namespace ANTLocal.Ch15.SEDLPacket
open ANTLocal.IntRAM AKS.IntProgram SEDLInput SEDLRowPack SEDLTrialMachine SEDLElim SEDLSampler
open ANTLocal.SmoothRelations
open CRT.BitRAM (NaturalWord)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem initial_environment {p q y : ℕ} [Fact p.Prime] [Fact q.Prime] (γ α : (ZMod p)ˣ)
    (m z : Memory) (small : q ≤ p) (cfg : Allocated m p q y γ.val.val α.val.val)
    (st : Installed z m p q y γ.val.val α.val.val) :
    let l := layout p q y γ.val.val α.val.val
    let xs := packet p q y γ.val.val α.val.val
    let pp := payloadAddress xs []
    let gp := payloadAddress xs [p,q,y]
    let ap := payloadAddress xs [p,q,y,γ.val.val]
    Environment (q:=q) z (l.bound y) l.H l.w y l.r l.tab l.flags l.S l.s l.v l.T pp l.Q gp ap
      (width γ.val.val) (width α.val.val) l.Q pp l.zero γ α ∧
    ∀ t, Collecting (q:=q) l.w y l.H l.S (l.s+(l.s+l.v)) l.r l.tab l.flags 0 γ α t z z := by
  let g := γ.val.val
  let a := α.val.val
  let l := layout p q y g a
  let xs := packet p q y g a
  let pp := payloadAddress xs []
  let gp := payloadAddress xs [p,q,y]
  let ap := payloadAddress xs [p,q,y,g]
  change Environment (q:=q) z (l.bound y) l.H l.w y l.r l.tab l.flags l.S l.s l.v l.T pp l.Q gp ap
    (width g) (width a) l.Q pp l.zero γ α ∧ _
  have card : l.k = (primeBase y).card := by simp [l,layout,orderedPrimes]
  have arch : stop l.w ≤ archive (serialize xs).length := archive_above p q y g a
  have floor : stop l.w ≤ l.T := arch.trans (by change archive (serialize xs).length ≤ storeCap (serialize xs).length;dsimp [archive,storeCap];omega)
  have minAddr : 259 ≤ stop l.w := by unfold stop; omega
  have posS : l.T ≤ l.S := by dsimp [Geometry.S,Geometry.zero,Geometry.Q]; omega
  have ps : l.S ≤ l.H := by dsimp [Geometry.H];omega
  have hlim : l.H + 770 ≤ l.bound y := by
    dsimp [Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r]; omega
  have tQ : l.T ≤ l.Q := Nat.le_add_right _ _
  have qEnd : l.Q+l.w ≤ l.S := Nat.le_add_right _ _
  have zEnd : l.zero+l.v=l.S := rfl
  have w : l.w = l.v+1 := rfl
  have short : l.s ≤ l.v := width_le small
  have start (pre : List ℤ) : stop l.w ≤ payloadAddress xs pre := by
    apply arch.trans; unfold payloadAddress; omega
  have gEnd : gp+width g ≤ l.T := payload_room [p,q,y] [a] g
  have aEnd : ap+width a ≤ l.T := payload_room [p,q,y,g] [] a
  have pEnd : pp+l.v ≤ l.T := payload_room [] [q,y,g,a] p
  have pPad : pp+l.w ≤ l.S := by omega
  have frame (j : ℕ) (lo : 259 ≤ j) (hi : j < l.H) : z j=m j := st.preserved _ lo hi
  have blank (j : ℕ) (lo : l.zero ≤ j) : m j=0 := cfg.blank _ lo
  have copy {ptr n x : ℕ} (lo : stop l.w ≤ ptr) (hi : ptr+n ≤ l.S)
      (old : NaturalWord m ptr n x) : FrozenWord z l.w l.S ptr n x :=
    ⟨old.transport (fun j hj => frame _ (by omega) (by omega)),lo,hi⟩
  have pf := copy (start []) pPad cfg.pword
  have qf := copy (floor.trans tQ) qEnd cfg.qword
  have gf := copy (start [p,q,y]) (gEnd.trans posS) ((cfg.words [p,q,y] [a] g rfl).2)
  have af := copy (start [p,q,y,g]) (aEnd.trans posS) ((cfg.words [p,q,y,g] [] a rfl).2)
  have zf : NaturalWord z l.zero l.v 0 := by
    constructor
    · positivity
    · intro i hi
      rw [frame _ (by dsimp [Geometry.zero]; omega) (by omega)]
      simp [blank _ (Nat.le_add_right _ _),CRT.BitRAM.bit]
  have cell (i j : ℕ) (mem : (i,j) ∈ descriptorPairs) :
      z (l.H+i)=(port p q y g a j : ℤ) := st.cells (i,j) mem
  have core (i j : ℕ) (mem : (260+i,j) ∈ descriptorPairs) :
      z (l.H+260+i)=(port p q y g a j : ℤ) := by rw [Nat.add_assoc]; exact cell _ _ mem
  have len : (orderedPrimes y).length = l.k := rfl
  have baseEnd : l.r+l.k ≤ l.bound y := by
    dsimp [Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab]; omega
  have rHigh : l.H ≤ l.r := Nat.le_add_right _ _
  have pspec := SEFProduct.primeList_spec y
  rw [ordered_prime_list] at pspec
  have base : FactorBase (image z l.H) l.w (l.bound y) l.T l.r y (orderedPrimes y) := by
    refine ⟨?_,?_,?_,floor,by omega,by rw [len];dsimp [Geometry.Q] at tQ qEnd;omega,
      by rw [len];exact baseEnd,.inl (by rw [len];change l.Q ≤ l.r;omega),pspec.2,pspec.1,?_,?_⟩
    · exact cell 511 240 (by decide)
    · exact cell 512 241 (by decide)
    · exact cell 513 246 (by decide)
    · intro b mem
      have le := (pspec.2 b).1 mem
      dsimp [Geometry.bound];omega
    · intro i hi
      have block : l.T+i < l.Q := by change _ < l.T+l.k;omega
      calc image z l.H (l.T+i) = z (l.T+i) := if_neg (by omega)
           _ = m (l.T+i) := frame _ (by omega) (by omega)
           _ = _ := cfg.primes _ hi
  have row : ∀ t ∈ rowRegisters l.w l.k l.S l.s pp l.Q l.r,
      z (l.H+t.1)=(t.2:ℤ) := by
    intro t ht
    simp only [rowRegisters,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact cell 232 247 (by decide)
    · exact cell 233 246 (by decide)
    · exact cell 243 203 (by decide)
    · exact cell 244 241 (by decide)
    · exact cell 245 242 (by decide)
    · exact cell 247 230 (by decide)
    · exact cell 235 244 (by decide)
    · exact cell 236 233 (by decide)
    · exact cell 237 200 (by decide)
    · exact cell 238 233 (by decide)
  have jobs : ∀ t ∈ paperRegisters l.S l.s l.v l.Q gp (width g) ap (width a),
      z (l.H+260+t.1)=(t.2:ℤ) := by
    intro t ht
    simp only [paperRegisters,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact core 205 236 (by decide)
    · exact core 206 237 (by decide)
    · exact core 207 244 (by decide)
    · exact core 208 233 (by decide)
    · exact core 209 238 (by decide)
    · exact core 210 239 (by decide)
    · exact core 211 200 (by decide)
    · exact core 212 233 (by decide)
    · exact core 213 201 (by decide)
    · exact core 214 231 (by decide)
    · exact core 215 241 (by decide)
    · exact core 216 233 (by decide)
  have power : ∀ t ∈ powerRegisters l.w, z (l.H+260+t.1)=t.2 := by
    intro t ht
    simp only [powerRegisters,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact core 227 205 (by decide)
    · exact core 228 206 (by decide)
    · exact core 229 207 (by decide)
    · exact core 230 208 (by decide)
    · exact core 223 204 (by decide)
    · exact core 231 242 (by decide)
    · exact core 232 203 (by decide)
    · exact core 240 219 (by decide)
    · exact core 241 218 (by decide)
    · exact core 242 204 (by decide)
  have buf : ProductBuffers (image z l.H) l.w := by
    constructor
    intro i hi
    interval_cases i
    · exact cell 495 210 (by decide)
    · exact cell 496 211 (by decide)
    · exact cell 497 212 (by decide)
    · exact cell 498 213 (by decide)
    · exact cell 499 214 (by decide)
  have gw : width g ≤ l.v := width_le (ZMod.val_lt γ.val).le
  have aw : width a ≤ l.v := width_le (ZMod.val_lt α.val).le
  have stock : Inventory (q:=q) z (l.bound y) l.H l.w y l.r l.tab l.flags l.S l.s l.v l.T pp l.Q gp ap
      (width g) (width a) γ α := by
    refine ⟨by rwa [← card],jobs,power,buf,base,by rw [len]; change l.Q ≤ l.S;omega,
      pf,qf,gf,af,by omega,by omega,by omega,by omega,word_fits q,?_⟩
    rw [← card];change z (l.H+255)=((l.flags+(l.k+1):ℕ):ℤ)
    rw [← Nat.add_assoc];exact cell 255 250 (by decide)
  have lifted {ptr n x : ℕ} (lo : stop l.w ≤ ptr) (hi : ptr+n ≤ l.S)
      (word : NaturalWord z ptr n x) : LimitWord (gateImage z l.H) (l.bound y) l.S (l.s+(l.s+l.v)) ptr n x :=
    ⟨by omega,by omega,.inl hi,word.transport (fun j _ => if_neg (by omega))⟩
  have gate : GateArchive z (l.bound y) l.H p q l.S l.s l.v l.Q pp l.zero := by
    refine ⟨cell 520 244 (by decide),?_,?_⟩
    · simpa [port,Geometry.H,Nat.add_assoc,l] using cell 521 202 (by decide)
    · refine ⟨by omega,by dsimp [Geometry.H] at hlim;omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · exact cell 763 244 (by decide)
      · exact cell 764 200 (by decide)
      · exact cell 765 201 (by decide)
      · exact cell 766 241 (by decide)
      · exact cell 767 230 (by decide)
      · exact cell 768 243 (by decide)
      · exact cell 769 233 (by decide)
      · exact cell 770 231 (by decide)
      · exact lifted (floor.trans tQ) (by omega) ⟨word_fits q,fun j hj=>qf.bits.digits _ (by omega)⟩
      · exact lifted (start []) (pEnd.trans posS) ⟨word_fits p,fun j hj=>pf.bits.digits _ (by omega)⟩
      · exact lifted (by dsimp [Geometry.zero];omega) zEnd.le zf
  constructor
  · refine ⟨stock,gate,by rw [←card];exact l.table_layout y floor,?_,by rw [←card];exact l.external floor,
      by dsimp [Geometry.H];omega,le_rfl,hlim,⟨floor.trans tQ,by omega⟩,
      ⟨start [],pEnd.trans posS⟩,⟨by dsimp [Geometry.zero];omega,zEnd.le⟩,?_,by omega⟩
    · intro i
      simpa only [card] using l.row_layout y i.val floor (by simpa only [card] using i.isLt)
    · have fit := word_fits p
      change 2*p ≤ 2^(width p+1)
      rw [pow_succ];omega
  · intro t
    refine ⟨st.anchor,?_,?_,fun _ _=>rfl,prefix_empty _ _⟩
    · change z (l.H+234)=(rowBase l.tab l.w ((primeBase y).card+2) 0:ℤ)
      simp only [rowBase,Nat.zero_mul,Nat.add_zero];exact cell 234 248 (by decide)
    · change z (l.H+239)=((l.flags+0:ℕ):ℤ)
      have f : z (l.H+239)=(l.flags:ℤ) := cell 239 249 (by decide)
      exact f.trans (congrArg Int.ofNat (Nat.add_zero l.flags).symm)

end ANTLocal.Ch15.SEDLPacket
end
