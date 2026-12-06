/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLPackedColumns
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLPackedSamples
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! The complete machine writer for an accepted SEDL relation. The division
tester returns ordinary scalar valuations; elimination reads padded field
entries, two exponent words, and an active-row marker. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLRowPack
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final)
open CRT.BitRAM (NaturalWord)

def rowCode (pc : ℕ) : Program := capCode pc ++
  (columnsCode (pc+11) (pc+30) ++ samplesCode (pc+30))
def ticks (k w l h : ℕ) : ℕ := 4+8*w + (1+k*(12+8*(2*w))) + (18+6*(l+2*w)+6*(h+2*w))

structure RowInputs (m : Memory) (B k w q r d f base a b l h u v : ℕ) (value : ℕ → ℕ) : Prop where
  length_ : m 232=(k:ℤ)
  rawPtr : m 233=(r:ℤ)
  rowPtr : m 234=(d:ℤ)
  stride : m 243=((2*w:ℕ):ℤ)
  qPtr : m 244=(base:ℤ)
  width : m 245=(w:ℤ)
  qWord : NaturalWord m base w q
  flagPtr : m 239=(f:ℤ)
  raw : ∀ j, j<k → m (r+j)=(value j:ℤ)
  one : Sample m 235 236 a l (2*w) u B
  two : Sample m 237 238 b h (2*w) v B

structure RowLayout (B k w r d f base a b l h : ℕ) : Prop where
  high : 259≤r ∧ 259≤d ∧ 259≤f ∧ 259≤base
  room : r+k≤B ∧ d+k*(2*w)+2*w+2*w≤B ∧ f≤B ∧ base+w≤B ∧ 2*(w+1)+1≤B
  rawAway : r+k≤d ∨ d+k*(2*w)≤r
  sourceU : a+l≤d ∨ d+k*(2*w)+2*w≤a
  sourceV : b+h≤d ∨ d+k*(2*w)+2*w+2*w≤b
  flagAway : f<d ∨ d+k*(2*w)+2*w+2*w≤f

theorem row_run {P : Program} {pc B k w q r d f base a b l h u v : ℕ}
    {value : ℕ → ℕ} (m : Memory) (loc : Placed P pc (rowCode pc))
    (L : RowLayout B k w r d f base a b l h) (input : RowInputs m B k w q r d f base a b l h u v value)
    (hq : 0<q) (small : ∀ j, j<k → value j≤w) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+68,z⟩ (ticks k w l h) B ∧
      (∀ j, j<k → NaturalWord z (d+j*(2*w)) (2*w) (value j%q)) ∧
      NaturalWord z (d+k*(2*w)) (2*w) u ∧ NaturalWord z (d+k*(2*w)+2*w) (2*w) v ∧ z f=1 ∧
      ∀ j, 251≤j → j≠f → (j<d ∨ d+k*(2*w)+2*w+2*w≤j) → z j=m j := by
  have p := placed_append (xs:=capCode pc) loc
  have s := placed_append (xs:=columnsCode (pc+11) (pc+30)) p.2
  obtain ⟨m1,p1,modulus,fr1⟩ := cap_run m p.1 input.qPtr input.width input.qWord L.high.2.2.2 L.room.2.2.2.1 L.room.2.2.2.2 safe
  have reg1 (j : ℕ) (lo : j<246) : m1 j=m j := fr1 _ (.inl lo)
  have big := L.high
  have bd := L.room
  have qfit : q≤2^(2*w) := input.qWord.fits.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨m2,p2,dest,bits,fr2⟩ := columns_run s.1 hq qfit k r d value m1
    ((reg1 _ (by decide)).trans input.length_) ((reg1 _ (by decide)).trans input.rawPtr)
    ((reg1 _ (by decide)).trans input.rowPtr) ((reg1 _ (by decide)).trans input.stride) modulus
    (fun j hj=>(fr1 _ (.inr (by omega))).trans (input.raw j hj)) small (by omega) (by omega) L.rawAway
    (boundedPath_final p1)
  have reg2 (j : ℕ) (lo : 234<j) (hi : j<246) : m2 j=m j :=
    (fr2 _ (by unfold PackFixed; omega) (.inl (by omega))).trans (reg1 _ hi)
  have sampleFrame (x n : ℕ) (up : 259≤x) (apart : x+n≤d ∨ d+k*(2*w)≤x) :
      ∀ t, t<n → m2 (x+t)=m (x+t) := fun t ht =>
    (fr2 _ (by unfold PackFixed; omega) (by omega)).trans (fr1 _ (.inr (by omega)))
  have au := L.sourceU
  have av := L.sourceV
  have fg := L.flagAway
  have su := input.one.keep (reg2 _ (by decide) (by decide)) (reg2 _ (by decide) (by decide))
    (sampleFrame _ _ input.one.high (by omega))
  have sv := input.two.keep (reg2 _ (by decide) (by decide)) (reg2 _ (by decide) (by decide))
    (sampleFrame _ _ input.two.high (by omega))
  obtain ⟨z,p3,zu,zv,zf,fr3⟩ := samples_run m2 s.2 dest ((reg2 _ (by decide) (by decide)).trans input.stride)
    ((reg2 _ (by decide) (by decide)).trans input.flagPtr) su sv (by omega) (by omega) (by omega) (by omega) (by omega)
    (boundedPath_final p2)
  refine ⟨z,boundedPath_mono (boundedPath_trans p1 (boundedPath_trans p2 p3)) (by unfold ticks; omega),?_,zu,zv,zf,?_⟩
  · intro j hj
    have room : (j+1)*(2*w)≤k*(2*w) := Nat.mul_le_mul_right _ hj
    rw [Nat.succ_mul j] at room
    exact (bits j hj).transport fun t ht=>fr3 _ (by omega) (by omega) (by omega) (.inl (by omega))
  · intro j high nf far
    exact (fr3 j (by omega) (by omega) nf (by omega)).trans ((fr2 j (by unfold PackFixed; omega) (by omega)).trans (fr1 j (.inr (by omega))))

theorem valuation_fits {x p w : ℕ} (pos : 0<x) (word : x<2^w) (prime : p.Prime) :
    x.factorization p≤w := by
  have lower := Nat.pow_le_pow_left prime.two_le (x.factorization p)
  have upper : p^(x.factorization p)≤x := Nat.le_of_dvd pos (Nat.ordProj_dvd x p)
  by_contra! h
  exact (Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide : 1≤2) h.le)) ((lower.trans upper).trans_lt word)

theorem ticks_bound {k w l h : ℕ} (hl : l≤2*w) (hh : h≤2*w) :
    ticks k w l h ≤ 80*(k+1)*(w+1) := by
  unfold ticks
  nlinarith

end ANTLocal.Ch15.SEDLRowPack
