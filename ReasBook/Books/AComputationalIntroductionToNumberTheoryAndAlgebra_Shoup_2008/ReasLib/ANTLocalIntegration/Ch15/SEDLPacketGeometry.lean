/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLPacketWords
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLControl
import Mathlib.Tactic

/-! Calculate nonoverlapping addresses for sampling, trial descriptors, the valuation
row, its rectangular matrix and flags. These are computed from the true prime count. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLPacket
open ANTLocal.IntRAM AKS.IntProgram SEDLInput
open ANT.Ch4.AdaptiveDivision.StoreSafety ANT.Ch4.InverseMachine
open ANT.Ch4.TwoSquaresMachine.Timing (Occurs)

structure Geometry where
  T : ℕ
  k : ℕ
  v : ℕ
  s : ℕ

def Geometry.Q (l : Geometry) := l.T+l.k
def Geometry.w (l : Geometry) := l.v+1
def Geometry.zero (l : Geometry) := l.Q+l.w
def Geometry.S (l : Geometry) := l.zero+l.v
def Geometry.H (l : Geometry) := l.S+l.s+l.s+l.v
def Geometry.r (l : Geometry) := l.H+771
def Geometry.tab (l : Geometry) := l.r+l.k
def Geometry.flags (l : Geometry) := l.tab+(l.k+1)*(l.k+2)*(2*l.w)
def Geometry.finish (l : Geometry) := l.flags+l.k+1
def Geometry.bound (l : Geometry) (y : ℕ) := l.finish+(l.k+2)*(2*l.w)+l.T+2*y

structure GeomPorts (m : Memory) (l : Geometry) : Prop where
  qdest : m 241=(l.Q:ℤ)
  width : m 242=(l.w:ℤ)
  zeros : m 243=(l.zero:ℤ)
  sample : m 244=(l.S:ℤ)
  heap : m 245=(l.H:ℤ)
  raw : m 246=(l.r:ℤ)
  count : m 247=(l.k:ℤ)
  matrix : m 248=(l.tab:ℤ)
  flags : m 249=(l.flags:ℤ)
  endFlags : m 250=(l.finish:ℤ)

open SEDLElim.Control

def geometryWrites : List Cmd := [cp 26 241,offset 231 242 1,SEDLElim.Control.plus 241 242 243,
  SEDLElim.Control.plus 243 231 244,SEDLElim.Control.plus 244 233 245,SEDLElim.Control.plus 245 233 245,SEDLElim.Control.plus 245 231 245,offset 245 246 771,
  dec 241 240 247,SEDLElim.Control.plus 246 247 248,offset 247 249 1,offset 247 250 2,times 249 250 249,
  times 249 242 249,SEDLElim.Control.plus 249 249 249,SEDLElim.Control.plus 248 249 249,SEDLElim.Control.plus 249 247 250,offset 250 250 1]
def geometryCode : Program := tape geometryWrites

set_option linter.unusedSimpArgs false in
set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem geometry_run (P : Program) (pc y : ℕ) (l : Geometry) (m : Memory) (loc : Placed P pc geometryCode)
    (endP : m 26=(l.Q:ℤ)) (pSize : m 231=(l.v:ℤ)) (qSize : m 233=(l.s:ℤ)) (table : m 240=(l.T:ℤ))
    (safe : StoreBound (l.bound y) m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+18,z⟩ 18 (l.bound y) ∧ GeomPorts z l ∧
      ∀i, i<241 ∨ 250 < i → z i=m i := by
  let z1 : Memory := Function.update m 241 ((l.Q : ℕ) : ℤ)
  have v1 : (cp 26 241).value m = ((l.Q : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,endP,Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]; ring
  have change1 : (cp 26 241).apply m = z1 := congrArg (Function.update m 241) v1
  have bound1 : l.Q ≤ l.bound y := by dsimp only [Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q]; ring_nf; omega
  have set1 : z1 241 = ((l.Q : ℕ) : ℤ) := Function.update_self ..
  let z2 : Memory := Function.update z1 242 ((l.w : ℕ) : ℤ)
  have val1_231 : z1 231 = ((l.v : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (231 : ℕ) ≠ 241) _ _).trans pSize)
  have v2 : (offset 231 242 1).value z1 = ((l.w : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,val1_231,Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]; ring
  have change2 : (offset 231 242 1).apply z1 = z2 := congrArg (Function.update z1 242) v2
  have bound2 : l.w ≤ l.bound y := by dsimp only [Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q]; ring_nf; omega
  have set2 : z2 242 = ((l.w : ℕ) : ℤ) := Function.update_self ..
  let z3 : Memory := Function.update z2 243 ((l.zero : ℕ) : ℤ)
  have val2_241 : z2 241 = ((l.Q : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (241 : ℕ) ≠ 242) _ _).trans set1)
  have v3 : (SEDLElim.Control.plus 241 242 243).value z2 = ((l.zero : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,val2_241, set2,Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> ring
  have change3 : (SEDLElim.Control.plus 241 242 243).apply z2 = z3 := congrArg (Function.update z2 243) v3
  have bound3 : l.zero ≤ l.bound y := by dsimp only [Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q]; ring_nf; omega
  have set3 : z3 243 = ((l.zero : ℕ) : ℤ) := Function.update_self ..
  let z4 : Memory := Function.update z3 244 ((l.S : ℕ) : ℤ)
  have val3_231 : z3 231 = ((l.v : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (231 : ℕ) ≠ 243) _ _).trans ((Function.update_of_ne (by decide : (231 : ℕ) ≠ 242) _ _).trans val1_231))
  have v4 : (   SEDLElim.Control.plus 243 231 244).value z3 = ((l.S : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,set3, val3_231,Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> ring
  have change4 : (   SEDLElim.Control.plus 243 231 244).apply z3 = z4 := congrArg (Function.update z3 244) v4
  have bound4 : l.S ≤ l.bound y := by dsimp only [Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q]; ring_nf; omega
  have set4 : z4 244 = ((l.S : ℕ) : ℤ) := Function.update_self ..
  let z5 : Memory := Function.update z4 245 ((l.S+l.s : ℕ) : ℤ)
  have val4_233 : z4 233 = ((l.s : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (233 : ℕ) ≠ 244) _ _).trans ((Function.update_of_ne (by decide : (233 : ℕ) ≠ 243) _ _).trans ((Function.update_of_ne (by decide : (233 : ℕ) ≠ 242) _ _).trans ((Function.update_of_ne (by decide : (233 : ℕ) ≠ 241) _ _).trans qSize))))
  have v5 : (SEDLElim.Control.plus 244 233 245).value z4 = ((l.S+l.s : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,set4, val4_233,Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> ring
  have change5 : (SEDLElim.Control.plus 244 233 245).apply z4 = z5 := congrArg (Function.update z4 245) v5
  have bound5 : l.S+l.s ≤ l.bound y := by dsimp only [Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q]; ring_nf; omega
  have set5 : z5 245 = ((l.S+l.s : ℕ) : ℤ) := Function.update_self ..
  let z6 : Memory := Function.update z5 245 ((l.S+l.s+l.s : ℕ) : ℤ)
  have val5_233 : z5 233 = ((l.s : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (233 : ℕ) ≠ 245) _ _).trans val4_233)
  have v6 : (SEDLElim.Control.plus 245 233 245).value z5 = ((l.S+l.s+l.s : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,set5, val5_233,Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> ring
  have change6 : (SEDLElim.Control.plus 245 233 245).apply z5 = z6 := congrArg (Function.update z5 245) v6
  have bound6 : l.S+l.s+l.s ≤ l.bound y := by dsimp only [Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q]; ring_nf; omega
  have set6 : z6 245 = ((l.S+l.s+l.s : ℕ) : ℤ) := Function.update_self ..
  let z7 : Memory := Function.update z6 245 ((l.H : ℕ) : ℤ)
  have val6_231 : z6 231 = ((l.v : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (231 : ℕ) ≠ 245) _ _).trans ((Function.update_of_ne (by decide : (231 : ℕ) ≠ 245) _ _).trans ((Function.update_of_ne (by decide : (231 : ℕ) ≠ 244) _ _).trans val3_231)))
  have v7 : (SEDLElim.Control.plus 245 231 245).value z6 = ((l.H : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,set6, val6_231,Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> ring
  have change7 : (SEDLElim.Control.plus 245 231 245).apply z6 = z7 := congrArg (Function.update z6 245) v7
  have bound7 : l.H ≤ l.bound y := by dsimp only [Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q]; ring_nf; omega
  have set7 : z7 245 = ((l.H : ℕ) : ℤ) := Function.update_self ..
  let z8 : Memory := Function.update z7 246 ((l.r : ℕ) : ℤ)
  have v8 : (offset 245 246 771).value z7 = ((l.r : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,set7,Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> ring
  have change8 : (offset 245 246 771).apply z7 = z8 := congrArg (Function.update z7 246) v8
  have bound8 : l.r ≤ l.bound y := by dsimp only [Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q]; ring_nf; omega
  have set8 : z8 246 = ((l.r : ℕ) : ℤ) := Function.update_self ..
  let z9 : Memory := Function.update z8 247 ((l.k : ℕ) : ℤ)
  have val8_240 : z8 240 = ((l.T : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (240 : ℕ) ≠ 246) _ _).trans ((Function.update_of_ne (by decide : (240 : ℕ) ≠ 245) _ _).trans ((Function.update_of_ne (by decide : (240 : ℕ) ≠ 245) _ _).trans ((Function.update_of_ne (by decide : (240 : ℕ) ≠ 245) _ _).trans ((Function.update_of_ne (by decide : (240 : ℕ) ≠ 244) _ _).trans ((Function.update_of_ne (by decide : (240 : ℕ) ≠ 243) _ _).trans ((Function.update_of_ne (by decide : (240 : ℕ) ≠ 242) _ _).trans ((Function.update_of_ne (by decide : (240 : ℕ) ≠ 241) _ _).trans table))))))))
  have val8_241 : z8 241 = ((l.Q : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (241 : ℕ) ≠ 246) _ _).trans ((Function.update_of_ne (by decide : (241 : ℕ) ≠ 245) _ _).trans ((Function.update_of_ne (by decide : (241 : ℕ) ≠ 245) _ _).trans ((Function.update_of_ne (by decide : (241 : ℕ) ≠ 245) _ _).trans ((Function.update_of_ne (by decide : (241 : ℕ) ≠ 244) _ _).trans ((Function.update_of_ne (by decide : (241 : ℕ) ≠ 243) _ _).trans val2_241))))))
  have v9 : (   dec 241 240 247).value z8 = ((l.k : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,val8_241, val8_240,Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]; ring
  have change9 : (   dec 241 240 247).apply z8 = z9 := congrArg (Function.update z8 247) v9
  have bound9 : l.k ≤ l.bound y := by dsimp only [Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q]; ring_nf; omega
  have set9 : z9 247 = ((l.k : ℕ) : ℤ) := Function.update_self ..
  let z10 : Memory := Function.update z9 248 ((l.tab : ℕ) : ℤ)
  have val9_246 : z9 246 = ((l.r : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (246 : ℕ) ≠ 247) _ _).trans set8)
  have v10 : (SEDLElim.Control.plus 246 247 248).value z9 = ((l.tab : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,val9_246, set9,Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> ring
  have change10 : (SEDLElim.Control.plus 246 247 248).apply z9 = z10 := congrArg (Function.update z9 248) v10
  have bound10 : l.tab ≤ l.bound y := by dsimp only [Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q]; ring_nf; omega
  have set10 : z10 248 = ((l.tab : ℕ) : ℤ) := Function.update_self ..
  let z11 : Memory := Function.update z10 249 ((l.k+1 : ℕ) : ℤ)
  have val10_247 : z10 247 = ((l.k : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (247 : ℕ) ≠ 248) _ _).trans set9)
  have v11 : (offset 247 249 1).value z10 = ((l.k+1 : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,val10_247,Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]; ring
  have change11 : (offset 247 249 1).apply z10 = z11 := congrArg (Function.update z10 249) v11
  have bound11 : l.k+1 ≤ l.bound y := by dsimp only [Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q]; ring_nf; omega
  have set11 : z11 249 = ((l.k+1 : ℕ) : ℤ) := Function.update_self ..
  let z12 : Memory := Function.update z11 250 ((l.k+2 : ℕ) : ℤ)
  have val11_247 : z11 247 = ((l.k : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (247 : ℕ) ≠ 249) _ _).trans val10_247)
  have v12 : (offset 247 250 2).value z11 = ((l.k+2 : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,val11_247,Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> ring
  have change12 : (offset 247 250 2).apply z11 = z12 := congrArg (Function.update z11 250) v12
  have bound12 : l.k+2 ≤ l.bound y := by dsimp only [Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q]; ring_nf; omega
  have set12 : z12 250 = ((l.k+2 : ℕ) : ℤ) := Function.update_self ..
  let z13 : Memory := Function.update z12 249 (((l.k+1)*(l.k+2) : ℕ) : ℤ)
  have val12_249 : z12 249 = ((l.k+1 : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (249 : ℕ) ≠ 250) _ _).trans set11)
  have v13 : (times 249 250 249).value z12 = (((l.k+1)*(l.k+2) : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,val12_249, set12,Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> ring
  have change13 : (times 249 250 249).apply z12 = z13 := congrArg (Function.update z12 249) v13
  have bound13 : (l.k+1)*(l.k+2) ≤ l.bound y := by dsimp only [Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q]; ring_nf; omega
  have set13 : z13 249 = (((l.k+1)*(l.k+2) : ℕ) : ℤ) := Function.update_self ..
  let z14 : Memory := Function.update z13 249 (((l.k+1)*(l.k+2)*l.w : ℕ) : ℤ)
  have val13_242 : z13 242 = ((l.w : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (242 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (242 : ℕ) ≠ 250) _ _).trans ((Function.update_of_ne (by decide : (242 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (242 : ℕ) ≠ 248) _ _).trans ((Function.update_of_ne (by decide : (242 : ℕ) ≠ 247) _ _).trans ((Function.update_of_ne (by decide : (242 : ℕ) ≠ 246) _ _).trans ((Function.update_of_ne (by decide : (242 : ℕ) ≠ 245) _ _).trans ((Function.update_of_ne (by decide : (242 : ℕ) ≠ 245) _ _).trans ((Function.update_of_ne (by decide : (242 : ℕ) ≠ 245) _ _).trans ((Function.update_of_ne (by decide : (242 : ℕ) ≠ 244) _ _).trans ((Function.update_of_ne (by decide : (242 : ℕ) ≠ 243) _ _).trans set2)))))))))))
  have v14 : (   times 249 242 249).value z13 = (((l.k+1)*(l.k+2)*l.w : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,set13, val13_242,Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> ring
  have change14 : (   times 249 242 249).apply z13 = z14 := congrArg (Function.update z13 249) v14
  have bound14 : (l.k+1)*(l.k+2)*l.w ≤ l.bound y := by dsimp only [Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q]; ring_nf; omega
  have set14 : z14 249 = (((l.k+1)*(l.k+2)*l.w : ℕ) : ℤ) := Function.update_self ..
  let z15 : Memory := Function.update z14 249 (((l.k+1)*(l.k+2)*(2*l.w) : ℕ) : ℤ)
  have v15 : (SEDLElim.Control.plus 249 249 249).value z14 = (((l.k+1)*(l.k+2)*(2*l.w) : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,set14,Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]; ring
  have change15 : (SEDLElim.Control.plus 249 249 249).apply z14 = z15 := congrArg (Function.update z14 249) v15
  have bound15 : (l.k+1)*(l.k+2)*(2*l.w) ≤ l.bound y := by dsimp only [Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q]; ring_nf; omega
  have set15 : z15 249 = (((l.k+1)*(l.k+2)*(2*l.w) : ℕ) : ℤ) := Function.update_self ..
  let z16 : Memory := Function.update z15 249 ((l.flags : ℕ) : ℤ)
  have val15_248 : z15 248 = ((l.tab : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (248 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (248 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (248 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (248 : ℕ) ≠ 250) _ _).trans ((Function.update_of_ne (by decide : (248 : ℕ) ≠ 249) _ _).trans set10)))))
  have v16 : (SEDLElim.Control.plus 248 249 249).value z15 = ((l.flags : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,val15_248, set15,Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> ring
  have change16 : (SEDLElim.Control.plus 248 249 249).apply z15 = z16 := congrArg (Function.update z15 249) v16
  have bound16 : l.flags ≤ l.bound y := by dsimp only [Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q]; ring_nf; omega
  have set16 : z16 249 = ((l.flags : ℕ) : ℤ) := Function.update_self ..
  let z17 : Memory := Function.update z16 250 ((l.flags+l.k : ℕ) : ℤ)
  have val16_247 : z16 247 = ((l.k : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (247 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (247 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (247 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (247 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (247 : ℕ) ≠ 250) _ _).trans val11_247)))))
  have v17 : (SEDLElim.Control.plus 249 247 250).value z16 = ((l.flags+l.k : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,set16, val16_247,Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> ring
  have change17 : (SEDLElim.Control.plus 249 247 250).apply z16 = z17 := congrArg (Function.update z16 250) v17
  have bound17 : l.flags+l.k ≤ l.bound y := by dsimp only [Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q]; ring_nf; omega
  have set17 : z17 250 = ((l.flags+l.k : ℕ) : ℤ) := Function.update_self ..
  let z18 : Memory := Function.update z17 250 ((l.finish : ℕ) : ℤ)
  have v18 : (offset 250 250 1).value z17 = ((l.finish : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,set17,Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]; ring
  have change18 : (offset 250 250 1).apply z17 = z18 := congrArg (Function.update z17 250) v18
  have bound18 : l.finish ≤ l.bound y := by dsimp only [Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r,Geometry.H,Geometry.S,Geometry.zero,Geometry.w,Geometry.Q]; ring_nf; omega
  have set18 : z18 250 = ((l.finish : ℕ) : ℤ) := Function.update_self ..
  have cert : Fits (l.bound y) geometryWrites m := by
    simp only [geometryWrites,Fits,v1,change1,v2,change2,v3,change3,v4,change4,v5,change5,v6,change6,v7,change7,v8,change8,v9,change9,v10,change10,v11,change11,v12,change12,v13,change13,v14,change14,v15,change15,v16,change16,v17,change17,v18,change18,Int.natAbs_natCast]
    exact ⟨bound1,bound2,bound3,bound4,bound5,bound6,bound7,bound8,bound9,bound10,bound11,bound12,bound13,bound14,bound15,bound16,bound17,bound18,trivial⟩
  have result : eval geometryWrites m = z18 := by
    simp only [geometryWrites,eval,change1,change2,change3,change4,change5,change6,change7,change8,change9,change10,change11,change12,change13,change14,change15,change16,change17,change18]
  have port241 : z18 241 = ((l.Q : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (241 : ℕ) ≠ 250) _ _).trans ((Function.update_of_ne (by decide : (241 : ℕ) ≠ 250) _ _).trans ((Function.update_of_ne (by decide : (241 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (241 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (241 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (241 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (241 : ℕ) ≠ 250) _ _).trans ((Function.update_of_ne (by decide : (241 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (241 : ℕ) ≠ 248) _ _).trans ((Function.update_of_ne (by decide : (241 : ℕ) ≠ 247) _ _).trans val8_241))))))))))
  have port242 : z18 242 = ((l.w : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (242 : ℕ) ≠ 250) _ _).trans ((Function.update_of_ne (by decide : (242 : ℕ) ≠ 250) _ _).trans ((Function.update_of_ne (by decide : (242 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (242 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (242 : ℕ) ≠ 249) _ _).trans val13_242)))))
  have port243 : z18 243 = ((l.zero : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (243 : ℕ) ≠ 250) _ _).trans ((Function.update_of_ne (by decide : (243 : ℕ) ≠ 250) _ _).trans ((Function.update_of_ne (by decide : (243 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (243 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (243 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (243 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (243 : ℕ) ≠ 250) _ _).trans ((Function.update_of_ne (by decide : (243 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (243 : ℕ) ≠ 248) _ _).trans ((Function.update_of_ne (by decide : (243 : ℕ) ≠ 247) _ _).trans ((Function.update_of_ne (by decide : (243 : ℕ) ≠ 246) _ _).trans ((Function.update_of_ne (by decide : (243 : ℕ) ≠ 245) _ _).trans ((Function.update_of_ne (by decide : (243 : ℕ) ≠ 245) _ _).trans ((Function.update_of_ne (by decide : (243 : ℕ) ≠ 245) _ _).trans ((Function.update_of_ne (by decide : (243 : ℕ) ≠ 244) _ _).trans set3)))))))))))))))
  have port244 : z18 244 = ((l.S : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (244 : ℕ) ≠ 250) _ _).trans ((Function.update_of_ne (by decide : (244 : ℕ) ≠ 250) _ _).trans ((Function.update_of_ne (by decide : (244 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (244 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (244 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (244 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (244 : ℕ) ≠ 250) _ _).trans ((Function.update_of_ne (by decide : (244 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (244 : ℕ) ≠ 248) _ _).trans ((Function.update_of_ne (by decide : (244 : ℕ) ≠ 247) _ _).trans ((Function.update_of_ne (by decide : (244 : ℕ) ≠ 246) _ _).trans ((Function.update_of_ne (by decide : (244 : ℕ) ≠ 245) _ _).trans ((Function.update_of_ne (by decide : (244 : ℕ) ≠ 245) _ _).trans ((Function.update_of_ne (by decide : (244 : ℕ) ≠ 245) _ _).trans set4))))))))))))))
  have port245 : z18 245 = ((l.H : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (245 : ℕ) ≠ 250) _ _).trans ((Function.update_of_ne (by decide : (245 : ℕ) ≠ 250) _ _).trans ((Function.update_of_ne (by decide : (245 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (245 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (245 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (245 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (245 : ℕ) ≠ 250) _ _).trans ((Function.update_of_ne (by decide : (245 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (245 : ℕ) ≠ 248) _ _).trans ((Function.update_of_ne (by decide : (245 : ℕ) ≠ 247) _ _).trans ((Function.update_of_ne (by decide : (245 : ℕ) ≠ 246) _ _).trans set7)))))))))))
  have port246 : z18 246 = ((l.r : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (246 : ℕ) ≠ 250) _ _).trans ((Function.update_of_ne (by decide : (246 : ℕ) ≠ 250) _ _).trans ((Function.update_of_ne (by decide : (246 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (246 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (246 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (246 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (246 : ℕ) ≠ 250) _ _).trans ((Function.update_of_ne (by decide : (246 : ℕ) ≠ 249) _ _).trans ((Function.update_of_ne (by decide : (246 : ℕ) ≠ 248) _ _).trans val9_246)))))))))
  have port247 : z18 247 = ((l.k : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (247 : ℕ) ≠ 250) _ _).trans ((Function.update_of_ne (by decide : (247 : ℕ) ≠ 250) _ _).trans val16_247))
  have port248 : z18 248 = ((l.tab : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (248 : ℕ) ≠ 250) _ _).trans ((Function.update_of_ne (by decide : (248 : ℕ) ≠ 250) _ _).trans ((Function.update_of_ne (by decide : (248 : ℕ) ≠ 249) _ _).trans val15_248)))
  have port249 : z18 249 = ((l.flags : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (249 : ℕ) ≠ 250) _ _).trans ((Function.update_of_ne (by decide : (249 : ℕ) ≠ 250) _ _).trans set16))
  have port250 : z18 250 = ((l.finish : ℕ) : ℤ) := set18
  refine ⟨_,execute P pc _ m geometryWrites loc cert safe,?_,?_⟩
  · rw [result]
    exact ⟨port241,port242,port243,port244,port245,port246,port247,port248,port249,port250⟩
  · intro i disj
    apply SEDLElim.Control.frame
    intro c hc
    simp only [geometryWrites,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst c <;>
      simp only [cp,offset,SEDLElim.Control.plus,times,dec] <;> omega

end ANTLocal.Ch15.SEDLPacket
