/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLPacketAllocate
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLDescriptorMap
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch15.SEDLPacket
open ANTLocal.IntRAM AKS.IntProgram SEDLInput SEDLRowPack
open ANT.Ch4.AdaptiveDivision.StoreSafety (StoreBound BoundedPath boundedPath_trans)
open ANT.Ch4.InverseMachine (boundedPath_final)
open SEDLElim.Control
def port (p q y g a : ℕ) (n : ℕ) : ℕ :=
  let l := layout p q y g a
  let xs := packet p q y g a
  match n with
  | 200 => l.S+l.s
  | 201 => l.S+l.s+l.s
  | 202 => l.H
  | 203 => 2*l.w
  | 204 => 260
  | 205 => 260+20*l.w
  | 206 => 260+22*l.w
  | 207 => 260+24*l.w
  | 208 => 260+26*l.w
  | 209 => 260+28*l.w
  | 210 => 260+30*l.w
  | 211 => 260+32*l.w
  | 212 => 260+34*l.w
  | 213 => 260+36*l.w
  | 214 => 260+38*l.w
  | 218 => 1
  | 219 => 0
  | 230 => payloadAddress xs []
  | 231 => l.v
  | 232 => payloadAddress xs [p]
  | 233 => l.s
  | 234 => payloadAddress xs [p,q]
  | 235 => width y
  | 236 => payloadAddress xs [p,q,y]
  | 237 => width g
  | 238 => payloadAddress xs [p,q,y,g]
  | 239 => width a
  | 240 => l.T
  | 241 => l.Q
  | 242 => l.w
  | 243 => l.zero
  | 244 => l.S
  | 245 => l.H
  | 246 => l.r
  | 247 => l.k
  | 248 => l.tab
  | 249 => l.flags
  | 250 => l.finish
  | 258 => l.H
  | _ => 0
structure Installed (m old : Memory) (p q y g a : ℕ) : Prop where
  anchor : m 258=((layout p q y g a).H:ℤ)
  cells : ∀ pair∈descriptorPairs, m ((layout p q y g a).H+pair.1)=(port p q y g a pair.2:ℤ)
  preserved : ∀ j, 259 ≤ j → j < (layout p q y g a).H → m j=old j

set_option linter.unusedSimpArgs false in
set_option linter.unnecessarySeqFocus false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem install (P : Program) (pc p q y g a : ℕ) (m : Memory) (loc : Placed P pc installDescriptors)
    (cfg : Allocated m p q y g a) (safe : StoreBound ((layout p q y g a).bound y) m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+125,z⟩ 125 ((layout p q y g a).bound y) ∧ Installed z m p q y g a := by
  let l:=layout p q y g a
  let xs:=packet p q y g a
  obtain ⟨math,store⟩:=placed_append (xs:=tape descriptorMath) loc
  let u:=eval descriptorMath m
  have heap : m 245=(l.H:ℤ) := cfg.geometry.heap
  have sample : m 244=(l.S:ℤ) := cfg.geometry.sample
  have sWidth : m 233=(l.s:ℤ) := cfg.input.qSize
  have pWidth : m 231=(l.v:ℤ) := cfg.input.pSize
  have width : m 242=(l.w:ℤ) := cfg.geometry.width
  have floor : SEDLTrialMachine.stop l.w ≤ l.T := (archive_above p q y g a).trans (by dsimp [l,layout,archive,storeCap]; omega)
  have high : 259 ≤ l.H := by dsimp [SEDLTrialMachine.stop] at floor; dsimp [Geometry.H,Geometry.S,Geometry.zero,Geometry.Q];omega
  have upper : l.H+771 ≤ l.bound y := by dsimp [Geometry.bound,Geometry.finish,Geometry.flags,Geometry.tab,Geometry.r];omega
  have lim : 260+38*l.w ≤ l.bound y := by dsimp [SEDLTrialMachine.stop] at floor; dsimp [Geometry.bound]; omega
  have hs : l.S+l.s+l.s+l.v=l.H := rfl
  let z1 : Memory := Function.update m 258 ((l.H : ℕ) : ℤ)
  have v1 : (cp 245 258).value m = ((l.H : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,heap,Geometry.H,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> ring
  have change1 : (cp 245 258).apply m = z1 := congrArg (Function.update m 258) v1
  have bound1 : l.H ≤ l.bound y := by omega
  have set1 : z1 258 = ((l.H : ℕ) : ℤ) := Function.update_self ..
  let z2 : Memory := Function.update z1 200 ((l.S+l.s : ℕ) : ℤ)
  have val1_233 : z1 233 = ((l.s : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (233 : ℕ) ≠ 258) _ _).trans sWidth)
  have val1_244 : z1 244 = ((l.S : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (244 : ℕ) ≠ 258) _ _).trans sample)
  have v2 : (plus 244 233 200).value z1 = ((l.S+l.s : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,val1_244, val1_233,Geometry.H,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> ring
  have change2 : (plus 244 233 200).apply z1 = z2 := congrArg (Function.update z1 200) v2
  have bound2 : l.S+l.s ≤ l.bound y := by omega
  have set2 : z2 200 = ((l.S+l.s : ℕ) : ℤ) := Function.update_self ..
  let z3 : Memory := Function.update z2 201 ((l.S+l.s+l.s : ℕ) : ℤ)
  have val2_233 : z2 233 = ((l.s : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (233 : ℕ) ≠ 200) _ _).trans val1_233)
  have v3 : (plus 200 233 201).value z2 = ((l.S+l.s+l.s : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,set2, val2_233,Geometry.H,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> ring
  have change3 : (plus 200 233 201).apply z2 = z3 := congrArg (Function.update z2 201) v3
  have bound3 : l.S+l.s+l.s ≤ l.bound y := by omega
  have set3 : z3 201 = ((l.S+l.s+l.s : ℕ) : ℤ) := Function.update_self ..
  let z4 : Memory := Function.update z3 202 ((l.H : ℕ) : ℤ)
  have val3_231 : z3 231 = ((l.v : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (231 : ℕ) ≠ 201) _ _).trans ((Function.update_of_ne (by decide : (231 : ℕ) ≠ 200) _ _).trans ((Function.update_of_ne (by decide : (231 : ℕ) ≠ 258) _ _).trans pWidth)))
  have v4 : (plus 201 231 202).value z3 = ((l.H : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,set3, val3_231,Geometry.H,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> ring
  have change4 : (plus 201 231 202).apply z3 = z4 := congrArg (Function.update z3 202) v4
  have bound4 : l.H ≤ l.bound y := by omega
  have set4 : z4 202 = ((l.H : ℕ) : ℤ) := Function.update_self ..
  let z5 : Memory := Function.update z4 203 ((2*l.w : ℕ) : ℤ)
  have val4_242 : z4 242 = ((l.w : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (242 : ℕ) ≠ 202) _ _).trans ((Function.update_of_ne (by decide : (242 : ℕ) ≠ 201) _ _).trans ((Function.update_of_ne (by decide : (242 : ℕ) ≠ 200) _ _).trans ((Function.update_of_ne (by decide : (242 : ℕ) ≠ 258) _ _).trans width))))
  have v5 : ((⟨203,.mul,.lit 2,.adr 242⟩ : Cmd)).value z4 = ((2*l.w : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,val4_242,Geometry.H,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> ring
  have change5 : ((⟨203,.mul,.lit 2,.adr 242⟩ : Cmd)).apply z4 = z5 := congrArg (Function.update z4 203) v5
  have bound5 : 2*l.w ≤ l.bound y := by omega
  have set5 : z5 203 = ((2*l.w : ℕ) : ℤ) := Function.update_self ..
  let z6 : Memory := Function.update z5 204 ((260 : ℕ) : ℤ)
  have v6 : (put 204 260).value z5 = ((260 : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,Geometry.H,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> ring
  have change6 : (put 204 260).apply z5 = z6 := congrArg (Function.update z5 204) v6
  have bound6 : 260 ≤ l.bound y := by omega
  have set6 : z6 204 = ((260 : ℕ) : ℤ) := Function.update_self ..
  let z7 : Memory := Function.update z6 205 ((20*l.w : ℕ) : ℤ)
  have val6_242 : z6 242 = ((l.w : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (242 : ℕ) ≠ 204) _ _).trans ((Function.update_of_ne (by decide : (242 : ℕ) ≠ 203) _ _).trans val4_242))
  have v7 : ((⟨205,.mul,.lit 20,.adr 242⟩ : Cmd)).value z6 = ((20*l.w : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,val6_242,Geometry.H,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> ring
  have change7 : ((⟨205,.mul,.lit 20,.adr 242⟩ : Cmd)).apply z6 = z7 := congrArg (Function.update z6 205) v7
  have bound7 : 20*l.w ≤ l.bound y := by omega
  have set7 : z7 205 = ((20*l.w : ℕ) : ℤ) := Function.update_self ..
  let z8 : Memory := Function.update z7 205 ((260+20*l.w : ℕ) : ℤ)
  have v8 : (offset 205 205 260).value z7 = ((260+20*l.w : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,set7,Geometry.H,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> ring
  have change8 : (offset 205 205 260).apply z7 = z8 := congrArg (Function.update z7 205) v8
  have bound8 : 260+20*l.w ≤ l.bound y := by omega
  have set8 : z8 205 = ((260+20*l.w : ℕ) : ℤ) := Function.update_self ..
  let z9 : Memory := Function.update z8 206 ((260+22*l.w : ℕ) : ℤ)
  have val8_203 : z8 203 = ((2*l.w : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (203 : ℕ) ≠ 205) _ _).trans ((Function.update_of_ne (by decide : (203 : ℕ) ≠ 205) _ _).trans ((Function.update_of_ne (by decide : (203 : ℕ) ≠ 204) _ _).trans set5)))
  have v9 : (plus 205 203 206).value z8 = ((260+22*l.w : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,set8, val8_203,Geometry.H,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> ring
  have change9 : (plus 205 203 206).apply z8 = z9 := congrArg (Function.update z8 206) v9
  have bound9 : 260+22*l.w ≤ l.bound y := by omega
  have set9 : z9 206 = ((260+22*l.w : ℕ) : ℤ) := Function.update_self ..
  let z10 : Memory := Function.update z9 207 ((260+24*l.w : ℕ) : ℤ)
  have val9_203 : z9 203 = ((2*l.w : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (203 : ℕ) ≠ 206) _ _).trans val8_203)
  have v10 : (plus 206 203 207).value z9 = ((260+24*l.w : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,set9, val9_203,Geometry.H,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> ring
  have change10 : (plus 206 203 207).apply z9 = z10 := congrArg (Function.update z9 207) v10
  have bound10 : 260+24*l.w ≤ l.bound y := by omega
  have set10 : z10 207 = ((260+24*l.w : ℕ) : ℤ) := Function.update_self ..
  let z11 : Memory := Function.update z10 208 ((260+26*l.w : ℕ) : ℤ)
  have val10_203 : z10 203 = ((2*l.w : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (203 : ℕ) ≠ 207) _ _).trans val9_203)
  have v11 : (plus 207 203 208).value z10 = ((260+26*l.w : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,set10, val10_203,Geometry.H,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> ring
  have change11 : (plus 207 203 208).apply z10 = z11 := congrArg (Function.update z10 208) v11
  have bound11 : 260+26*l.w ≤ l.bound y := by omega
  have set11 : z11 208 = ((260+26*l.w : ℕ) : ℤ) := Function.update_self ..
  let z12 : Memory := Function.update z11 209 ((260+28*l.w : ℕ) : ℤ)
  have val11_203 : z11 203 = ((2*l.w : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (203 : ℕ) ≠ 208) _ _).trans val10_203)
  have v12 : (plus 208 203 209).value z11 = ((260+28*l.w : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,set11, val11_203,Geometry.H,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> ring
  have change12 : (plus 208 203 209).apply z11 = z12 := congrArg (Function.update z11 209) v12
  have bound12 : 260+28*l.w ≤ l.bound y := by omega
  have set12 : z12 209 = ((260+28*l.w : ℕ) : ℤ) := Function.update_self ..
  let z13 : Memory := Function.update z12 210 ((260+30*l.w : ℕ) : ℤ)
  have val12_203 : z12 203 = ((2*l.w : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (203 : ℕ) ≠ 209) _ _).trans val11_203)
  have v13 : (plus 209 203 210).value z12 = ((260+30*l.w : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,set12, val12_203,Geometry.H,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> ring
  have change13 : (plus 209 203 210).apply z12 = z13 := congrArg (Function.update z12 210) v13
  have bound13 : 260+30*l.w ≤ l.bound y := by omega
  have set13 : z13 210 = ((260+30*l.w : ℕ) : ℤ) := Function.update_self ..
  let z14 : Memory := Function.update z13 211 ((260+32*l.w : ℕ) : ℤ)
  have val13_203 : z13 203 = ((2*l.w : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (203 : ℕ) ≠ 210) _ _).trans val12_203)
  have v14 : (plus 210 203 211).value z13 = ((260+32*l.w : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,set13, val13_203,Geometry.H,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> ring
  have change14 : (plus 210 203 211).apply z13 = z14 := congrArg (Function.update z13 211) v14
  have bound14 : 260+32*l.w ≤ l.bound y := by omega
  have set14 : z14 211 = ((260+32*l.w : ℕ) : ℤ) := Function.update_self ..
  let z15 : Memory := Function.update z14 212 ((260+34*l.w : ℕ) : ℤ)
  have val14_203 : z14 203 = ((2*l.w : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (203 : ℕ) ≠ 211) _ _).trans val13_203)
  have v15 : (plus 211 203 212).value z14 = ((260+34*l.w : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,set14, val14_203,Geometry.H,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> ring
  have change15 : (plus 211 203 212).apply z14 = z15 := congrArg (Function.update z14 212) v15
  have bound15 : 260+34*l.w ≤ l.bound y := by omega
  have set15 : z15 212 = ((260+34*l.w : ℕ) : ℤ) := Function.update_self ..
  let z16 : Memory := Function.update z15 213 ((260+36*l.w : ℕ) : ℤ)
  have val15_203 : z15 203 = ((2*l.w : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (203 : ℕ) ≠ 212) _ _).trans val14_203)
  have v16 : (plus 212 203 213).value z15 = ((260+36*l.w : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,set15, val15_203,Geometry.H,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> ring
  have change16 : (plus 212 203 213).apply z15 = z16 := congrArg (Function.update z15 213) v16
  have bound16 : 260+36*l.w ≤ l.bound y := by omega
  have set16 : z16 213 = ((260+36*l.w : ℕ) : ℤ) := Function.update_self ..
  let z17 : Memory := Function.update z16 214 ((260+38*l.w : ℕ) : ℤ)
  have val16_203 : z16 203 = ((2*l.w : ℕ) : ℤ) := ((Function.update_of_ne (by decide : (203 : ℕ) ≠ 213) _ _).trans val15_203)
  have v17 : (plus 213 203 214).value z16 = ((260+38*l.w : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,set16, val16_203,Geometry.H,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> ring
  have change17 : (plus 213 203 214).apply z16 = z17 := congrArg (Function.update z16 214) v17
  have bound17 : 260+38*l.w ≤ l.bound y := by omega
  have set17 : z17 214 = ((260+38*l.w : ℕ) : ℤ) := Function.update_self ..
  let z18 : Memory := Function.update z17 218 ((1 : ℕ) : ℤ)
  have v18 : (put 218 1).value z17 = ((1 : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,Geometry.H,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> ring
  have change18 : (put 218 1).apply z17 = z18 := congrArg (Function.update z17 218) v18
  have bound18 : 1 ≤ l.bound y := by omega
  have set18 : z18 218 = ((1 : ℕ) : ℤ) := Function.update_self ..
  let z19 : Memory := Function.update z18 219 ((0 : ℕ) : ℤ)
  have v19 : (put 219 0).value z18 = ((0 : ℕ) : ℤ) := by
    simp only [Cmd.value,Op.apply,Arg.read,cp,offset,SEDLElim.Control.plus,dec,times,put,Geometry.H,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] <;> ring
  have change19 : (put 219 0).apply z18 = z19 := congrArg (Function.update z18 219) v19
  have bound19 : 0 ≤ l.bound y := by omega
  have set19 : z19 219 = ((0 : ℕ) : ℤ) := Function.update_self ..
  have cert : Fits (l.bound y) descriptorMath m := by
    simp only [descriptorMath,Fits,v1,change1,v2,change2,v3,change3,v4,change4,v5,change5,v6,change6,v7,change7,v8,change8,v9,change9,v10,change10,v11,change11,v12,change12,v13,change13,v14,change14,v15,change15,v16,change16,v17,change17,v18,change18,v19,change19,Int.natAbs_natCast]
    exact ⟨bound1,bound2,bound3,bound4,bound5,bound6,bound7,bound8,bound9,bound10,bound11,bound12,bound13,bound14,bound15,bound16,bound17,bound18,bound19,trivial⟩
  have path:=execute P pc (l.bound y) m descriptorMath math cert safe
  have new_ (n : ℕ) (id : n∈[200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,218,219,258]) :
      u n=(port p q y g a n:ℤ) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at id
    rcases id with id|id|id|id|id|id|id|id|id|id|id|id|id|id|id|id|id|id <;> subst n <;>
      simp [u,descriptorMath,eval,Cmd.value,Cmd.apply,Op.apply,Arg.read,cp,plus,times,offset,put,sample,heap,sWidth,pWidth,width,port,l,Geometry.H] <;> ring
  have keep (i : ℕ) (h : 219 < i) (avoid : i≠258) : u i=m i := by
    apply SEDLElim.Control.frame
    intro c hc; simp only [descriptorMath,List.mem_cons,List.not_mem_nil,or_false] at hc
    rcases hc with hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc|hc <;> subst c <;> simp only [cp,put,plus,offset] <;> omega
  have old_ (n : ℕ) (id : n∈[230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250]) :
      u n=(port p q y g a n:ℤ) := by
    have nq : n≠258 ∧ 219 < n := by simp at id;omega
    rw [keep _ nq.2 nq.1]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at id
    rcases id with id|id|id|id|id|id|id|id|id|id|id|id|id|id|id|id|id|id|id|id|id <;> subst n
    all_goals first | exact cfg.input.pPtr | exact cfg.input.pSize | exact cfg.input.qPtr | exact cfg.input.qSize | exact cfg.input.yPtr | exact cfg.input.ySize | exact cfg.input.gPtr | exact cfg.input.gSize | exact cfg.input.aPtr | exact cfg.input.aSize | exact cfg.table | exact cfg.geometry.qdest | exact cfg.geometry.width | exact cfg.geometry.zeros | exact cfg.geometry.sample | exact cfg.geometry.heap | exact cfg.geometry.raw | exact cfg.geometry.count | exact cfg.geometry.matrix | exact cfg.geometry.flags | exact cfg.geometry.endFlags
  have all (x : ℕ × ℕ) (mem : x∈descriptorPairs) : u x.2=(port p q y g a x.2:ℤ) := by
    have vals : ∀ x∈descriptorPairs, x.2∈[200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,218,219,258] ∨
        x.2∈[230,231,232,233,234,235,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250] := by decide
    exact (vals x mem).elim (new_ _) (old_ _)
  have anc : u 258=(l.H:ℤ) := new_ 258 (by decide)
  obtain ⟨z,walk,hits,frame⟩:=store_pairs_run descriptorPairs (pc+19) u store anc high
    (fun x h=>(descriptor_range x h).2) (fun x h=>by have := (descriptor_range x h).1;omega) descriptor_keys (boundedPath_final path)
  refine ⟨z,boundedPath_trans path walk,?_,fun x h=>(hits x h).trans (all x h),?_⟩
  · exact (frame 258 (by decide) (fun _ _=>by omega)).trans anc
  · intro j lo hi;change j < l.H at hi;exact (frame _ (by omega) (fun _ _=>by omega)).trans (keep _ (by omega) (by omega))
end ANTLocal.Ch15.SEDLPacket
