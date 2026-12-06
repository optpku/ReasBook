/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEDLCappedModulus
import Mathlib.Tactic

/-! Reduce a scalar valuation modulo the true order, then store it in the
canonical padded binary word consumed by the matrix eliminator. -/
@[expose] public section
namespace ANTLocal.Ch15.SEDLRowPack
open ANTLocal.IntRAM AKS.IntProgram
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.InverseMachine (boundedPath_final registerWrite_path)
open CRT.BitRAM (NaturalWord)

def valuationPrep : Program :=
  [assign (ind 233) encodeValue,
   .arithmetic .div (reg encodeValue) (reg 250) (dst encodeHalf),
   .arithmetic .mul (reg encodeHalf) (reg 250) (dst encodeHalf),
   .arithmetic .sub (reg encodeValue) (reg encodeHalf) (dst encodeValue),
   assign (reg 234) encodeAt,assign (reg 243) encodeRemaining]

def valuationCode (pc : ℕ) : Program := valuationPrep ++ encodeWordCode (pc+6) (pc+14)

private theorem same_mod {w q e : ℕ} (le : e≤w) :
    e % min (w+1) q=e%q := by
  by_cases h : q≤w+1
  · rw [min_eq_right h]
  · rw [min_eq_left (by omega),Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem valuation_run {P : Program} {pc w q e B r dest : ℕ} (m : Memory)
    (loc : Placed P pc (valuationCode pc)) (ptr : m 233=(r:ℤ)) (src : m r=(e:ℤ))
    (toWord : m 234=(dest:ℤ)) (wide : m 243=((2*w:ℕ):ℤ)) (modulus : m 250=(min (w+1) q:ℕ))
    (hq : 0<q) (small : e≤w) (fit : q≤2^(2*w)) (big : 259≤dest)
    (cap : dest+2*w≤B) (safe : StoreBound B m) :
    ∃ z, BoundedPath P ⟨pc,m⟩ ⟨pc+14,z⟩ (7+8*(2*w)) B ∧
      NaturalWord z dest (2*w) (e%q) ∧
      ∀ j, (j<210 ∨ 214<j) → (j<dest ∨ dest+2*w≤j) → z j=m j := by
  let p := min (w+1) q
  have hp : 0<p := by dsimp [p]; omega
  have eb : e≤B := by omega
  have mul : (e/p)*p≤e := Nat.div_mul_le_self e p
  have div : e/p≤B := (Nat.div_le_self e p).trans eb
  let a := Function.update m encodeValue (e:ℤ)
  let b := Function.update a encodeHalf ((e/p : ℕ):ℤ)
  let c := Function.update b encodeHalf (((e/p)*p : ℕ):ℤ)
  let d := Function.update c encodeValue ((e%q:ℕ):ℤ)
  let f := Function.update d encodeAt (dest:ℤ)
  let g := Function.update f encodeRemaining ((2*w:ℕ):ℤ)
  have parts := placed_append (xs:=valuationPrep) loc
  have z1 : BoundedPath P ⟨pc,m⟩ ⟨pc+1,a⟩ 1 B :=
    assign_path (parts.1 0 (by decide)) ((indirect_read ptr).trans (congrArg some src)) safe (by change e≤B; exact eb)
  have lv : a 250=(p:ℤ) := (Function.update_of_ne (by decide : (250:ℕ)≠encodeValue) _ _).trans modulus
  have z2 : BoundedPath P ⟨pc+1,a⟩ ⟨pc+2,b⟩ 1 B :=
    registerWrite_path (parts.1 1 (by decide)) (congrArg some (show a encodeValue=(e:ℤ) from Function.update_self ..))
      (congrArg some lv) (by simp [arithmetic,hp.ne',Int.natCast_ediv,Int.fdiv_eq_ediv_of_nonneg]) rfl (boundedPath_final z1)
      (by change e/p≤B; exact div)
  have lv' : b 250=(p:ℤ) := (Function.update_of_ne (by decide : (250:ℕ)≠encodeHalf) _ _).trans lv
  have z3 : BoundedPath P ⟨pc+2,b⟩ ⟨pc+3,c⟩ 1 B :=
    registerWrite_path (parts.1 2 (by decide)) (congrArg some (show b encodeHalf=((e/p:ℕ):ℤ) from Function.update_self ..))
      (congrArg some lv') (by simp [arithmetic]) rfl (boundedPath_final z2)
      (by change (e/p)*p≤B; omega)
  have ev : c encodeValue=(e:ℤ) := by simp [c,b,a,encodeValue,encodeHalf]
  have reduce : (e:ℤ)-(((e/p)*p : ℕ):ℤ)=((e%q:ℕ):ℤ) := by
    rw [←Nat.cast_sub mul,←same_mod (q:=q) small]
    have h := Nat.mod_add_div e p
    dsimp [p] at *
    exact_mod_cast (by rw [Nat.mul_comm] at h; omega : e-e/min (w+1) q*min (w+1) q=e%min (w+1) q)
  have z4 : BoundedPath P ⟨pc+3,c⟩ ⟨pc+4,d⟩ 1 B :=
    registerWrite_path (parts.1 3 (by decide)) (congrArg some ev)
      (congrArg some (show c encodeHalf=(((e/p)*p:ℕ):ℤ) from Function.update_self ..))
      (by simp only [arithmetic,Option.some.injEq]; exact reduce) rfl (boundedPath_final z3)
      (by change e%q≤B; exact (Nat.mod_le _ _).trans eb)
  have dp : d 234=(dest:ℤ) := by simpa [d,c,b,a,encodeHalf,encodeValue] using toWord
  have z5 : BoundedPath P ⟨pc+4,d⟩ ⟨pc+5,f⟩ 1 B :=
    assign_path (parts.1 4 (by decide)) (congrArg some dp) (boundedPath_final z4) (by change dest≤B; omega)
  have dw : f 243=((2*w:ℕ):ℤ) := by simpa [f,d,c,b,a,encodeHalf,encodeValue,encodeAt] using wide
  have z6 : BoundedPath P ⟨pc+5,f⟩ ⟨pc+6,g⟩ 1 B :=
    assign_path (parts.1 5 (by decide)) (congrArg some dw) (boundedPath_final z5) (by change 2*w≤B; omega)
  have kept (j : ℕ) (h : j<210 ∨ 214<j) : g j=m j := by
    simp [g,f,d,c,b,a,encodeValue,encodeRemaining,encodeAt,encodeHalf,
      Function.update_of_ne (by omega : j≠210),Function.update_of_ne (by omega : j≠211),
      Function.update_of_ne (by omega : j≠212),Function.update_of_ne (by omega : j≠213)]
  obtain ⟨z,loop,bits,frame⟩ := encodeWord_run P (pc+6) (pc+14) dest (2*w) (e%q) B g parts.2 big cap
    (by simp [g,f,encodeAt,encodeRemaining]) (Function.update_self ..)
    (by simp [g,f,d,encodeRemaining,encodeAt,encodeValue]) (boundedPath_final z6)
  have joined := boundedPath_trans z1 (boundedPath_trans z2 (boundedPath_trans z3 (boundedPath_trans z4
    (boundedPath_trans z5 (boundedPath_trans z6 loop)))))
  exact ⟨z,boundedPath_mono joined (by omega),⟨(Nat.mod_lt _ hq).trans_le fit,bits⟩,
    fun j fixed apart => (frame j fixed apart).trans (kept j fixed)⟩

end ANTLocal.Ch15.SEDLRowPack
