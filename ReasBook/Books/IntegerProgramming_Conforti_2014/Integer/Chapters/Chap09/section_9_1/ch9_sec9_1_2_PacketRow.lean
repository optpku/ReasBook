/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_OperandBundle

/-! The loader emits a single packet. Read its first three frames in
sequence and use the remaining word as the addend. -/
namespace FlatnessBits.PacketRow
attribute [local irreducible] OperandBundle.routine OperandBundle.evaluate
open Binary OperandBundle OperandPad Polynomial
open WordShear (width)

theorem scan (bs tail acc : Bits) (t : ℕ) :
    RowDigits.scan (frame bs ++ tail) acc t =
      some (acc.reverse ++ bs,tail,t+3*bs.length+2) := by
  induction bs generalizing acc t with
  | nil => simp [frame,RowDigits.scan,Nat.add_comm]
  | cons b bs ih =>
    change RowDigits.scan (frame bs ++ tail) (b::acc) (t+3) = _
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    rw [show t+3+3*bs.length+2 = t+3*(bs.length+1)+2 by omega]

theorem field_read (w : ℕ) (z : ℤ) (xs : Bits) :
    RowDigits.scan (frame (word w z) ++ xs) [] 0 = some (word w z,xs,3*w+2) := by
  simp only [scan,List.reverse_nil,List.nil_append,word_length,Nat.zero_add]

def calculate (xs : Bits) : Option (Bits × ℕ) := do
  let (m,ys,t) ← RowDigits.scan xs [] 0
  let (v,zs,u) ← RowDigits.scan ys [] 0
  let (b,f,s) ← RowDigits.scan zs [] 0
  let (p,r) ← StackProduct.run m v
  let (z,c) ← StackProduct.run p b
  let (g,e) ← StackProduct.plus f z
  return (g,t+u+s+r+c+e)

def price (w : ℕ) := 9*w+6 + StackProduct.cost w + StackProduct.cost w + StackProduct.addCost w

theorem calculated (w : ℕ) (x y a : ℤ) :
    calculate (words w x y a) = some (word w (x + -a*y),price w) := by
  simp only [calculate,words,field_read,Option.bind_eq_bind,Option.bind_some,
    StackProduct.execution,neg_one_mul,StackProduct.plus_word,Option.pure_def,price]
  rw [show 3*w+2+(3*w+2)+(3*w+2) = 9*w+6 by omega]

def compute (xs : Bits) : Option (Bits × ℕ) := do
  let (ys,u) ← evaluate xs
  let (zs,v) ← calculate ys
  return (zs,u+v)

variable (x y a : ℤ)

theorem loaded : ∃ t, evaluate (input x y a) = some (words (width x y a) x y a,t) ∧
    t ≤ routine.fuel (2*width x y a) := by
  obtain ⟨t,h,_,ht⟩ := BitRoutine.measured (produces x y a)
  rw [size] at ht
  exact ⟨t,by rw [evaluate,IndexedCode.compute,IndexedCode.exact_run]; exact h,ht⟩

def timeOf (o : Option (Bits × ℕ)) {v : Bits} {l : ℕ}
    (h : ∃ t, o = some (v,t) ∧ t ≤ l) := (o.get (by
  obtain ⟨_,h,_⟩ := h
  rw [h]; rfl)).2

theorem recorded (o : Option (Bits × ℕ)) {v : Bits} {l : ℕ}
    (h : ∃ t, o = some (v,t) ∧ t ≤ l) :
    o = some (v,timeOf o h) ∧ timeOf o h ≤ l := by
  obtain ⟨t,e,hb⟩ := h
  simpa only [timeOf,Option.get_of_eq_some _ e] using And.intro e hb

def loadTicks := timeOf _ (loaded x y a)

theorem counted : evaluate (input x y a) =
    some (words (width x y a) x y a,loadTicks x y a) ∧
    loadTicks x y a ≤ routine.fuel (2*width x y a) := by
  exact recorded _ (loaded x y a)

theorem computed : compute (input x y a) =
    some (word (width x y a) (x + -a*y),loadTicks x y a+price (width x y a)) := by
  simp only [compute,(counted x y a).1,calculated,Option.bind_eq_bind,Option.bind_some,Option.pure_def]

def factor (t : ℕ) := 16*t + 15 + routine.fuel (2*t)
def cap (t : ℕ) := t*factor t

theorem factor_mono {s t : ℕ} (h : s ≤ t) : factor s ≤ factor t := by
  obtain ⟨p,hp⟩ := routine.polynomial
  simp only [factor,← hp]
  exact Nat.add_le_add (by omega) (evalMono p (by omega))

theorem cap_id (t : ℕ) : t ≤ cap t :=
  Nat.le_mul_of_pos_right t (by unfold factor; omega)

theorem cap_add (s t : ℕ) : cap s + cap t ≤ cap (s+t) := by
  simp only [cap,Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left s (factor_mono (Nat.le_add_right _ _)))
    (Nat.mul_le_mul_left t (factor_mono (Nat.le_add_left _ _)))

theorem cap_poly : ∃ p : Polynomial ℕ, ∀ t : ℕ, p.eval t = cap t := by
  obtain ⟨q,hq⟩ := routine.polynomial
  exact ⟨X*(16*X+15+q.comp (2*X)),fun t ↦ by
    simp only [cap,factor,eval_mul,eval_X,eval_add,eval_ofNat,eval_comp,hq]⟩

theorem charge_bound :
    loadTicks x y a + price (width x y a) ≤
    LoadedShear.ticks x y a + routine.fuel (2*width x y a) + 9*width x y a+6 := by
  have h := (counted x y a).2
  simp only [price,LoadedShear.ticks]
  omega

theorem absorb {t w : ℕ} (hw : w ≤ t) (ht : 1 ≤ t) :
    LoadedShear.cap t + routine.fuel (2*w) + 9*w + 6 ≤ cap t := by
  obtain ⟨p,hp⟩ := routine.polynomial
  have hle : routine.fuel (2*w) ≤ routine.fuel (2*t) := by
    rw [← hp,← hp]
    exact evalMono _ (by omega)
  have hx := Nat.mul_le_mul_right (routine.fuel (2*t)) ht
  rw [Nat.one_mul] at hx
  rw [cap,factor,Nat.mul_add,Nat.mul_add,LoadedShear.cap,
    show t*(16*t) = 16*t*t by ring]
  omega

end FlatnessBits.PacketRow
