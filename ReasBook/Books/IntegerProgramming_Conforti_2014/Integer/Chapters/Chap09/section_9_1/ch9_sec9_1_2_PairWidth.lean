/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PairPadding

/-! Exact execution of the width preparation program. The shared width
is used only in the specification of its output. -/
namespace FlatnessBits.PairPadding
open Binary Polynomial
open ProgramChain (Steps step stop join)

theorem begin_left (b : Bool) (x : Bits) :
    Steps code ⟨0,b::x,[],[]⟩ ⟨5,x,[],[b,true]⟩ 3 := by
  cases b
  · exact step (i := .pop false 47 1 2) rfl rfl
      (step (i := .emit true 3) rfl rfl
      (step (i := .emit false 5) rfl rfl (stop)))
  · exact step (i := .pop false 47 1 2) rfl rfl
      (step (i := .emit true 4) rfl rfl
      (step (i := .emit true 5) rfl rfl (stop)))

theorem begin_right (b : Bool) (y r acc : Bits) :
    Steps code ⟨15,b::y,r,acc⟩ ⟨19,y,false::b::r,acc⟩ 3 := by
  cases b
  · exact step (i := .pop false 47 16 17) rfl rfl
      (step (i := .push true false 18) rfl rfl
      (step (i := .push true false 19) rfl rfl (stop)))
  · exact step (i := .pop false 47 16 17) rfl rfl
      (step (i := .push true true 18) rfl rfl
      (step (i := .push true false 19) rfl rfl (stop)))

theorem emit_sign (b : Bool) (l r acc : Bits) :
    Steps code ⟨36,l,b::r,acc⟩ ⟨39,l,r,b::acc⟩ 2 := by
  cases b
  · exact step (i := .pop true 47 37 38) rfl rfl
      (step (i := .emit false 39) rfl rfl (stop))
  · exact step (i := .pop true 47 37 38) rfl rfl
      (step (i := .emit true 39) rfl rfl (stop))

theorem tags_length (xs : Bits) : (tags xs).length = 2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [show tags (x::xs) = true::x::tags xs from rfl]
    simp only [List.length_cons,ih]
    omega

def time (m n : ℕ) := 9*m+14*n+24

theorem bits_execution (a b : Bool) (x y : Bits) :
    let t := time x.length y.length
    run code ((a :: frame x) ++ (b :: frame y)) t =
      some (frame ((a :: frame x) ++ List.replicate (y.length+2) false) ++
        ((b :: frame y) ++ List.replicate (x.length+2) false),t) := by
  let r := List.replicate x.length false
  let acc := (tags (frame x)).reverse ++ [a,true]
  let out := false :: ((tags (List.replicate (y.length+2) false)).reverse ++ acc)
  have h₀ := begin_left a (frame x ++ b :: frame y)
  have h₁ := first x (b :: frame y) [] [a,true]
  rw [List.append_nil] at h₁
  have h₂ := begin_right b (frame y) r acc
  have h₃ := second y (false::b::r) acc
  have h₄ := restore y.reverse [] (b::r) out
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at h₄
  have h₅ := emit_sign b (tags y) r out
  have h₆ := copy (tags y) r (b::out)
  have he := h₀ (h₁ (h₂ (h₃ (h₄ (h₅ (h₆ (finish x.length _)))))))
  rw [tags_length,show 2*x.length+2+(2*(2*y.length)+4)+2+(4*y.length+1)+
    (6*y.length+6)+3+(7*x.length+3)+3 = time x.length y.length by unfold time; omega] at he
  have hframe (w : Bits) : frame w = tags w ++ [false] := FramePair.frame_eq w
  have hsign (w : Bits) : tags (a::w) = true::a::tags w := rfl
  rw [show frame ((a :: frame x) ++ List.replicate (y.length+2) false) =
    tags ((a :: frame x) ++ List.replicate (y.length+2) false) ++ [false] from hframe _,
    tags_append,hsign]
  simp only [out,acc,List.reverse_cons,List.reverse_append,List.reverse_reverse,
    List.reverse_nil,List.nil_append,List.append_assoc,List.singleton_append] at he
  rw [hframe y,List.replicate_succ,List.replicate_succ]
  simp only [List.cons_append,List.append_assoc]
  rw [hframe y] at he
  exact he

def width (x y : ℤ) := x.natAbs.size+y.natAbs.size+2
def input (x y : ℤ) := integer x ++ integer y
def padded (x y : ℤ) :=
  frame (WordReader.input (width x y) x) ++ WordReader.input (width x y) y

theorem execution (x y : ℤ) :
    let t := time x.natAbs.size y.natAbs.size
    run code (input x y) t = some (padded x y,t) := by
  have h := bits_execution (decide (x<0)) (decide (y<0)) x.natAbs.bits y.natAbs.bits
  have hx : width x y - x.natAbs.size = y.natAbs.size+2 := by unfold width; omega
  have hy : width x y - y.natAbs.size = x.natAbs.size+2 := by unfold width; omega
  simp only [input,padded,WordReader.input,hx,hy,integer,FramePair.natural_frame]
  simpa only [Nat.size_eq_bits_len] using h

noncomputable def solver : Solver := ⟨code,7*X⟩

theorem produces (x y : ℤ) : solver.Produces (input x y) (padded x y) := by
  refine ⟨_,run_mono (execution x y) ?_⟩
  simp only [solver,eval_mul,eval_ofNat,eval_X,input,List.length_append,integer,List.length_cons,
    natural_length,time]
  omega

end FlatnessBits.PairPadding
