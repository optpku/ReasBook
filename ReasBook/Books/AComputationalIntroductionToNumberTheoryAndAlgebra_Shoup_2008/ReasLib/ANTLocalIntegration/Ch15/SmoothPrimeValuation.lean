/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SmoothTrialDivision
import Mathlib.Tactic

/-! Strip one factor-base prime from a binary representative. A failed
division writes only the scratch buffer; an exact division commits its
quotient by swapping the two buffer pointers. -/
@[expose] public section
namespace ANTLocal.Ch15.SmoothTrialDivision
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open CRT.BitRAM (NaturalWord)

def valuationCode (pc : ℕ) : Program :=
  [.arithmetic .add (.direct 6) (.direct 8) (.direct 0),
   .arithmetic .add (.direct 7) (.direct 8) (.direct 1),
   .arithmetic .add (.direct 6) (.constant 0) (.direct 2),
   .arithmetic .add (.constant 0) (.constant 0) (.direct 4)] ++ trialCode (pc+4) ++
  [.branch .ne (.direct 4) (.constant 0) (pc+20),
   .arithmetic .add (.direct 6) (.constant 0) (.direct 10),
   .arithmetic .add (.direct 7) (.constant 0) (.direct 6),
   .arithmetic .add (.direct 10) (.constant 0) (.direct 7),
   .arithmetic .add (.direct 9) (.constant 1) (.direct 9),
   .branch .eq (.constant 0) (.constant 0) pc]

def valuation : Block := ⟨20,fun pc => (valuationCode pc).map ANTLocal.RandomIntRAM.Instr.deterministic⟩

private theorem divideAt {P : Program} {pc : ℕ} (loc : Occurs P pc valuation) : Occurs P (pc+4) trialBlock := by
  intro i
  have b : i.val<10 := i.isLt
  have h := loc ⟨4+i.val,by change 4+i.val<20;omega⟩
  rw [show pc+4+i.val=pc+(4+i.val) by omega];convert h using 1;fin_cases i <;> rfl

structure ValuationPorts (m : Memory) (s d w p count : ℕ) : Prop where
  divisor : m 3=(p:ℤ)
  src : m 6=(s:ℤ)
  dst : m 7=(d:ℤ)
  width : m 8=(w:ℤ)
  exponent : m 9=(count:ℤ)

private theorem oneTrial (P : Program) (pc B s d w p count a : ℕ) (m : Memory)
    (loc : Occurs P pc valuation) (safe : StoreBound B m) (ports : ValuationPorts m s d w p count)
    (hp : 0<p) (cap : 2*p ≤ B) (sl : 11 ≤ s) (dl : 11 ≤ d) (sb : s+w ≤ B) (db : d+w ≤ B)
    (separate : s+w ≤ d ∨ d+w ≤ s) (input : NaturalWord m s w a) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+14,z⟩ (10*w+5) B ∧ z 4=((a%p:ℕ):ℤ) ∧
      ValuationPorts z s d w p count ∧ NaturalWord z d w (a/p) ∧ NaturalWord z s w a ∧
      ∀ j, 11 ≤ j → (j<d ∨ d+w ≤ j) → z j=m j := by
  have i0 : P.getD pc .halt=.arithmetic .add (.direct 6) (.direct 8) (.direct 0) := loc ⟨0,by decide⟩
  have i1 : P.getD (pc+1) .halt=.arithmetic .add (.direct 7) (.direct 8) (.direct 1) := loc ⟨1,by decide⟩
  have i2 : P.getD (pc+2) .halt=.arithmetic .add (.direct 6) (.constant 0) (.direct 2) := loc ⟨2,by decide⟩
  have i3 : P.getD (pc+3) .halt=.arithmetic .add (.constant 0) (.constant 0) (.direct 4) := loc ⟨3,by decide⟩
  let u:=Function.update m 0 ((s+w:ℕ):ℤ)
  let v:=Function.update u 1 ((d+w:ℕ):ℤ)
  let b:=Function.update v 2 (s:ℤ)
  let h:=Function.update b 4 (0:ℤ)
  have p0 : BoundedPath P ⟨pc,m⟩ ⟨pc+1,u⟩ 1 B := registerWrite_path i0 (congrArg some ports.src)
    (congrArg some ports.width) (by simp [arithmetic]) rfl safe sb
  have ud : u 7=(d:ℤ) := by simpa [u] using ports.dst
  have uw : u 8=(w:ℤ) := by simpa [u] using ports.width
  have p1 : BoundedPath P ⟨pc+1,u⟩ ⟨pc+2,v⟩ 1 B := registerWrite_path i1 (congrArg some ud)
    (congrArg some uw) (by simp [arithmetic]) rfl (boundedPath_final p0) db
  have vs : v 6=(s:ℤ) := by simpa [v,u] using ports.src
  have p2 : BoundedPath P ⟨pc+2,v⟩ ⟨pc+3,b⟩ 1 B := registerWrite_path i2 (congrArg some vs)
    (y:=0) rfl (by simp [arithmetic]) rfl (boundedPath_final p1) (by change s ≤ B;omega)
  have p3 : BoundedPath P ⟨pc+3,b⟩ ⟨pc+4,h⟩ 1 B := registerWrite_path i3 (x:=0) (y:=0) rfl rfl rfl rfl
    (boundedPath_final p2) (Nat.zero_le _)
  have frame (j : ℕ) (n0 : j ≠ 0) (n1 : j ≠ 1) (n2 : j ≠ 2) (n4 : j ≠ 4) : h j=m j := by
    simp [h,b,v,u,Function.update_of_ne n0,Function.update_of_ne n1,Function.update_of_ne n2,Function.update_of_ne n4]
  have old : NaturalWord h s w a :=
    ⟨input.fits,fun j hj => (frame _ (by omega) (by omega) (by omega) (by omega)).trans (input.digits j hj)⟩
  obtain ⟨z,run,r,word,preserved,fr⟩ := trialDivision_run P (pc+4) B s d p a w h (divideAt loc)
    (boundedPath_final p3) hp cap (by omega) (by omega) sb db separate
    (by simp [h,b,v,u]) (by simp [h,b,v]) (by simp [h,b]) ((frame 3 (by decide) (by decide) (by decide) (by decide)).trans ports.divisor)
    (Function.update_self ..) old
  have saved (j : ℕ) (n0 : j ≠ 0) (n1 : j ≠ 1) (n2 : j ≠ 2) (n4 : j ≠ 4) (n5 : j ≠ 5)
      (off : j<d ∨ d+w ≤ j) : z j=m j := (fr _ n0 n1 n4 n5 off).trans (frame _ n0 n1 n2 n4)
  refine ⟨z,boundedPath_mono (boundedPath_trans p0 (boundedPath_trans p1 (boundedPath_trans p2 (boundedPath_trans p3 run)))) (by omega),
    r,⟨?_,?_,?_,?_,?_⟩,word,preserved,fun j hj off => saved j (by omega) (by omega) (by omega) (by omega) (by omega) off⟩
  all_goals apply (saved _ (by decide) (by decide) (by decide) (by decide) (by decide) (.inl (by omega))).trans
  all_goals first | exact ports.divisor | exact ports.src | exact ports.dst | exact ports.width | exact ports.exponent

private theorem swap (P : Program) (pc B s d w p count : ℕ) (m : Memory)
    (loc : Occurs P pc valuation) (safe : StoreBound B m) (h : ValuationPorts m s d w p count)
    (zero : m 4=0) (cost : count+1 ≤ B) :
    ∃ z, BoundedPath P ⟨pc+14,m⟩ ⟨pc,z⟩ 6 B ∧ ValuationPorts z d s w p (count+1) ∧
      ∀ j, 11 ≤ j → z j=m j := by
  have i14 : P.getD (pc+14) .halt=.branch .ne (.direct 4) (.constant 0) (pc+20) := loc ⟨14,by decide⟩
  have i15 : P.getD (pc+15) .halt=.arithmetic .add (.direct 6) (.constant 0) (.direct 10) := loc ⟨15,by decide⟩
  have i16 : P.getD (pc+16) .halt=.arithmetic .add (.direct 7) (.constant 0) (.direct 6) := loc ⟨16,by decide⟩
  have i17 : P.getD (pc+17) .halt=.arithmetic .add (.direct 10) (.constant 0) (.direct 7) := loc ⟨17,by decide⟩
  have i18 : P.getD (pc+18) .halt=.arithmetic .add (.direct 9) (.constant 1) (.direct 9) := loc ⟨18,by decide⟩
  have i19 : P.getD (pc+19) .halt=.branch .eq (.constant 0) (.constant 0) pc := loc ⟨19,by decide⟩
  have st : step P ⟨pc+14,m⟩=some ⟨pc+15,m⟩ := by unfold step;rw [i14];simp [ANTLocal.IntRAM.read,comparison,zero]
  let u:=Function.update m 10 (s:ℤ)
  let v:=Function.update u 6 (d:ℤ)
  let b:=Function.update v 7 (s:ℤ)
  let z:=Function.update b 9 ((count+1:ℕ):ℤ)
  have p15 : BoundedPath P ⟨pc+15,m⟩ ⟨pc+16,u⟩ 1 B := registerWrite_path i15 (congrArg some h.src)
    (y:=0) rfl (by simp [arithmetic]) rfl safe (h.src ▸ safe 6)
  have ud : u 7=(d:ℤ) := by simpa [u] using h.dst
  have p16 : BoundedPath P ⟨pc+16,u⟩ ⟨pc+17,v⟩ 1 B := registerWrite_path i16 (congrArg some ud)
    (y:=0) rfl (by simp [arithmetic]) rfl (boundedPath_final p15) (h.dst ▸ safe 7)
  have vs : v 10=(s:ℤ) := by simp [v,u]
  have p17 : BoundedPath P ⟨pc+17,v⟩ ⟨pc+18,b⟩ 1 B := registerWrite_path i17 (congrArg some vs)
    (y:=0) rfl (by simp [arithmetic]) rfl (boundedPath_final p16) (h.src ▸ safe 6)
  have bc : b 9=(count:ℤ) := by simpa [b,v,u] using h.exponent
  have p18 : BoundedPath P ⟨pc+18,b⟩ ⟨pc+19,z⟩ 1 B := registerWrite_path i18 (congrArg some bc)
    (y:=1) rfl (by simp [arithmetic]) rfl (boundedPath_final p17) cost
  have back : step P ⟨pc+19,z⟩=some ⟨pc,z⟩ := by unfold step;rw [i19];rfl
  refine ⟨z,boundedPath_trans (unchangedStep st safe) (boundedPath_trans p15 (boundedPath_trans p16
    (boundedPath_trans p17 (boundedPath_trans p18 (unchangedStep back (boundedPath_final p18)))))),⟨?_,?_,?_,?_,?_⟩,?_⟩
  · simpa [z,b,v,u] using h.divisor
  · simp [z,b,v]
  · simp [z,b]
  · simpa [z,b,v,u] using h.width
  · simp [z]
  · intro j hj
    simp [z,b,v,u,Function.update_of_ne (show j ≠ 9 by omega),Function.update_of_ne (show j ≠ 7 by omega),
      Function.update_of_ne (show j ≠ 6 by omega),Function.update_of_ne (show j ≠ 10 by omega)]

/-- Repeated exact division by p, ending at the first nonzero remainder.
All exponents are computed by instruction 18. The parameter e in the
specification is a correctness witness and is never supplied to the RAM. -/
theorem valuation_run (P : Program) (pc B s d w p count e b : ℕ) (m : Memory)
    (loc : Occurs P pc valuation) (safe : StoreBound B m) (ports : ValuationPorts m s d w p count)
    (hp : 0<p) (nondvd : ¬ p∣b) (cap : 2*p ≤ B) (sl : 11 ≤ s) (dl : 11 ≤ d)
    (sb : s+w ≤ B) (db : d+w ≤ B) (separate : s+w ≤ d ∨ d+w ≤ s) (cc : count+e ≤ B)
    (input : NaturalWord m s w (p^e*b)) :
    ∃ z out tmp, BoundedPath P ⟨pc,m⟩ ⟨pc+20,z⟩ ((10*w+11)*(e+1)) B ∧
      ((out=s ∧ tmp=d) ∨ (out=d ∧ tmp=s)) ∧ ValuationPorts z out tmp w p (count+e) ∧
      NaturalWord z out w b ∧ ∀ j, 11 ≤ j → (j<s ∨ s+w ≤ j) → (j<d ∨ d+w ≤ j) → z j=m j := by
  induction e generalizing s d count m with
  | zero =>
    obtain ⟨z,path,rem,ctrl,_,word,fr⟩ := oneTrial P pc B s d w p count b m loc safe ports hp cap sl dl sb db
      separate (by simpa using input)
    have hit : P.getD (pc+14) .halt=.branch .ne (.direct 4) (.constant 0) (pc+20) := loc ⟨14,by decide⟩
    have nonzero : b%p ≠ 0 := fun h => nondvd (Nat.dvd_of_mod_eq_zero h)
    have stop : step P ⟨pc+14,z⟩=some ⟨pc+20,z⟩ := by
      unfold step;rw [hit];simp [ANTLocal.IntRAM.read,comparison,rem]; exact_mod_cast nondvd
    exact ⟨z,s,d,boundedPath_mono (boundedPath_trans path (unchangedStep stop (boundedPath_final path))) (by omega),
      .inl ⟨rfl,rfl⟩,ctrl,word,fun j hj _ off => fr _ hj off⟩
  | succ e ih =>
    let x:=p^e*b
    have eq : p^(e+1)*b=x*p := by dsimp [x];rw [pow_succ];ring
    obtain ⟨u,head,rem,uc,quot,_,uf⟩ := oneTrial P pc B s d w p count (x*p) m loc safe ports hp cap sl dl sb db
      separate (eq ▸ input)
    have qeq : (x*p)/p=x := Nat.mul_div_cancel _ hp
    have zero : u 4=0 := by simpa using rem
    obtain ⟨v,move,vc,vf⟩ := swap P pc B s d w p count u loc (boundedPath_final head) uc zero (by omega)
    have word : NaturalWord v d w x := by
      rw [qeq] at quot
      exact ⟨quot.fits,fun j hj => (vf _ (by omega)).trans (quot.digits j hj)⟩
    have front := boundedPath_trans head move
    obtain ⟨z,out,tmp,tail,alt,ctrl,zw,zf⟩ := ih d s (count+1) v (boundedPath_final front) vc
      dl sl db sb separate.symm (by omega) word
    exact ⟨z,out,tmp,boundedPath_mono (boundedPath_trans front tail) (by simp only [Nat.mul_succ];omega),
      alt.symm,by simpa [Nat.add_assoc,Nat.add_comm 1] using ctrl,zw,
      fun j hj os od => (zf j hj od os).trans ((vf j hj).trans (uf j hj od))⟩
end ANTLocal.Ch15.SmoothTrialDivision
