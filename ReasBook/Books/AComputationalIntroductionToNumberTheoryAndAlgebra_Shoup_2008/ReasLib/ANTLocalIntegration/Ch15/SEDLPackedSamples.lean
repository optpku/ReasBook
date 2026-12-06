/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLPaddedCopy
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLPackedValuation
import Mathlib.Tactic

/-! Append the sampled exponents to their relation row and mark the row free. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLRowPack
open ANTLocal.IntRAM AKS.IntProgram AKS.IntProgram.Cyclic
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final registerWrite_path)
open ANT.Ch4.TwoSquaresMachine.Timing (Occurs)
open CRT.BitRAM (NaturalWord)
open ANTLocal.Ch15.SEDLTrialMachine (Stable paddedCopy padded_copy_run)

def cpTape (pc src len : ℕ) : Program :=
  ANTLocal.RandomIntRAM.deterministicCode ((paddedCopy src 234 len 243).emit pc)

def samplesCode (pc : ℕ) : Program := cpTape pc 235 236 ++
    (([.arithmetic .add (reg 234) (reg 243) (dst 234)] : Program) ++
      (cpTape (pc+19) 237 238 ++ [.arithmetic .add (imm 1) (imm 0) (.indirect 239)]))

structure Sample (m : Memory) (regAt regLen a l n x B : ℕ) : Prop where
  pointer : m regAt=(a:ℤ)
  width : m regLen=(l:ℤ)
  bits : NaturalWord m a l x
  room : a+l≤B
  high : 259≤a
  fits : l≤n

theorem Sample.keep {m z : Memory} {i j a l n x B : ℕ} (s : Sample m i j a l n x B)
    (hi : z i=m i) (hj : z j=m j) (word : ∀ k, k<l → z (a+k)=m (a+k)) : Sample z i j a l n x B :=
  ⟨hi.trans s.pointer,hj.trans s.width,s.bits.transport word,s.room,s.high,s.fits⟩

set_option maxRecDepth 5000 in
theorem samples_run {P : Program} {pc B d n f a b l h u v : ℕ} (m : Memory)
    (loc : Placed P pc (samplesCode pc)) (ptr : m 234=(d:ℤ)) (wide : m 243=(n:ℤ)) (flag : m 239=(f:ℤ))
    (su : Sample m 235 236 a l n u B) (sv : Sample m 237 238 b h n v B)
    (high : 259≤d ∧ 259≤f) (caps : d+n+n≤B ∧ f≤B)
    (ua : a+l≤d ∨ d+n≤a) (vb : b+h≤d ∨ d+n+n≤b)
    (flagAway : f<d ∨ d+n+n≤f) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+38,z⟩ (18+6*(l+n)+6*(h+n)) B ∧
      NaturalWord z d n u ∧ NaturalWord z (d+n) n v ∧ z f=1 ∧
      ∀ j, 128≤j → j≠234 → j≠f → (j<d ∨ d+n+n≤j) → z j=m j := by
  have p := placed_append (xs:=cpTape pc 235 236) loc
  have t := placed_append (xs:=([.arithmetic .add (reg 234) (reg 243) (dst 234)] : Program)) p.2
  have s := placed_append (xs:=cpTape (pc+19) 237 238) t.2
  have o1 : Occurs P pc (paddedCopy 235 234 236 243) := fun i=>p.1 i.val (by exact i.isLt)
  have o2 : Occurs P (pc+19) (paddedCopy 237 234 238 243) := fun i=>s.1 i.val (by exact i.isLt)
  obtain ⟨m1,p1,wordU,fr1⟩ := padded_copy_run P pc B a d l n u 235 234 236 243 m o1 (by intro i hi; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; rcases hi with rfl|rfl|rfl|rfl <;> decide)
    su.pointer ptr su.width wide su.high high.1 su.room (by omega) su.fits ua su.bits safe
  let m2 := Function.update m1 234 ((d+n:ℕ):ℤ)
  have reg1 (r : ℕ) (lo : 128≤r) (hi : r<259) : m1 r=m r := fr1 r lo (.inl (by omega))
  have step : BoundedPath P ⟨pc+18,m1⟩ ⟨pc+19,m2⟩ 1 B :=
    registerWrite_path (t.1 0 (by decide)) (congrArg some ((reg1 _ (by decide) (by decide)).trans ptr))
      (congrArg some ((reg1 _ (by decide) (by decide)).trans wide)) (by simp [arithmetic]) rfl
      (boundedPath_final p1) (by change d+n≤B; omega)
  have reg2 (r : ℕ) (lo : 128≤r) (hi : r<259) (ne : r≠234) : m2 r=m r :=
    (Function.update_of_ne ne _ _).trans (reg1 r lo hi)
  have wv : NaturalWord m2 b h v := sv.bits.transport fun k hk =>
    (Function.update_of_ne (by have := sv.high; omega : b+k≠234) _ _).trans (fr1 _ (by have := sv.high; omega) (by omega))
  obtain ⟨m3,p3,wordV,fr3⟩ := padded_copy_run P (pc+19) B b (d+n) h n v 237 234 238 243 m2 o2
    (by intro i hi; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi; rcases hi with rfl|rfl|rfl|rfl <;> decide) ((reg2 _ (by decide) (by decide) (by decide)).trans sv.pointer) (Function.update_self ..)
    ((reg2 _ (by decide) (by decide) (by decide)).trans sv.width) ((reg2 _ (by decide) (by decide) (by decide)).trans wide)
    sv.high (by omega) sv.room caps.1 sv.fits (by rcases vb with H|H; exact .inl (by omega); exact .inr H) wv (boundedPath_final step)
  let z := Function.update m3 f (1:ℤ)
  have ff : m3 239=(f:ℤ) := (fr3 _ (by decide) (.inl (by omega))).trans ((reg2 _ (by decide) (by decide) (by decide)).trans flag)
  have mark : BoundedPath P ⟨pc+37,m3⟩ ⟨pc+38,z⟩ 1 B :=
    registerWrite_path (s.2 0 (by decide)) (x:=1) rfl (y:=0) rfl (by simp [arithmetic]) (by simp [address,ff])
      (boundedPath_final p3) (by change 1≤B; omega)
  exact ⟨z,boundedPath_mono (boundedPath_trans p1 (boundedPath_trans step (boundedPath_trans p3 mark))) (by omega),
    wordU.transport (fun k hk => (Function.update_of_ne (by omega : d+k≠f) _ _).trans
      ((fr3 _ (by omega) (.inl (by omega))).trans (Function.update_of_ne (by omega : d+k≠234) _ _))),
    wordV.transport (fun k hk=>Function.update_of_ne (by omega : d+n+k≠f) _ _),Function.update_self ..,
    fun j lo ne nf far=>(Function.update_of_ne nf _ _).trans ((fr3 j lo (by omega)).trans
      ((Function.update_of_ne ne _ _).trans (fr1 j lo (by omega))))⟩

end ANTLocal.Ch15.SEDLRowPack
