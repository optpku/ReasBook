/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ColumnInput
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BitRoutine

/-! Emit the old constraints of a graph system with a zero prepended to
each row, then two zeros and the old right-hand side. The row count is
read from the input. Only the column count is built into the code. -/
namespace FlatnessBits.GraphTail
open Binary Polynomial
open ProgramChain (Steps step stop join)

def addr (i : ℕ) := 23 + 15*i

def header (d : ℕ) : Program :=
  [.pop false 4 2 1, .push true true 0, .pop false 4 (addr d) 3, .pop false 4 2 2,
   .halt, .pop false 4 6 7, .emit false 5, .emit true 5,
   .emit false 9, .emit false 10, .emit true 11, .emit true 12, .emit false 23,
   .emit false 14, .emit false 15, .emit true 16, .emit true 17, .emit false 18,
   .emit false 19, .emit false 20, .emit true 21, .emit true 22, .emit false 5]

def field (a : ℕ) : ℕ → Instr
  | 0 => .pop false 4 (a+5) (a+1)
  | 1 => .emit true (a+2)
  | 2 => .pop false 4 (a+3) (a+4)
  | 3 => .emit false a
  | 4 => .emit true a
  | _ => .emit false (a+6)

def cell (a : ℕ) : ℕ → Instr
  | 0 => .pop false 4 (a+1) (a+2)
  | 1 => .emit false (a+3)
  | 2 => .emit true (a+3)
  | j+3 => if j < 6 then field (a+3) j else field (a+9) (j-6)

def body (d : ℕ) : Program :=
  List.ofFn fun j : Fin (15*d) ↦ cell (addr (j.val/15)) (j.val%15)

def code (d : ℕ) := header d ++ (body d ++ [.pop true 13 8 8])

variable (d : ℕ)

theorem fetch {j : ℕ} (h : j < d) (k : ℕ) (hk : k < 15) :
    (code d)[addr j + k]? = some (cell (addr j) k) := by
  have hl : (header d).length = 23 := rfl
  have hd : (15*j+k)/15 = j := by omega
  have hm : (15*j+k)%15 = k := by omega
  rw [code,List.getElem?_append_right (by rw [hl]; unfold addr; omega),hl,
    show addr j+k-23 = 15*j+k by unfold addr; omega,body,
    List.getElem?_append_left (by rw [List.length_ofFn]; omega),
    List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega),List.getElem_ofFn,hd,hm]

theorem loop_fetch : (code d)[addr d]? = some (.pop true 13 8 8) := by
  rw [code,← List.append_assoc,List.getElem?_append_right
    (by rw [List.length_append,body,List.length_ofFn]; exact le_rfl)]
  rw [List.length_append,body,List.length_ofFn,show (header d).length = 23 from rfl,addr,
    Nat.sub_self]
  rfl

theorem tokens (m : ℕ) (r tail : Bits) :
    Steps (code d) ⟨0,List.replicate m true ++ false::tail,r,[]⟩
      ⟨2,tail,List.replicate m true ++ r,[]⟩ (2*m+1) := by
  induction m generalizing r with
  | zero => exact step (i := .pop false 4 2 1) rfl rfl stop
  | succ m ih =>
    rw [show 2*(m+1)+1 = 2*m+1+2 by omega,
      show List.replicate (m+1) true ++ r = List.replicate m true ++ true::r by
        rw [List.replicate_succ',List.append_assoc,List.singleton_append]]
    refine step (i := .pop false 4 2 1) rfl rfl ?_
    exact step (i := .push true true 0) rfl rfl (ih _)

theorem skip_header (x r tail : Bits) :
    Steps (code d) ⟨2,frame x ++ tail,r,[]⟩
      ⟨addr d,tail,r,[]⟩ (frame x).length := by
  induction x with
  | nil => exact step (i := .pop false 4 (addr d) 3) rfl rfl stop
  | cons b x ih =>
    rw [frame,List.length_cons,List.length_cons]
    refine step (i := .pop false 4 (addr d) 3) rfl rfl ?_
    cases b <;> exact step (i := .pop false 4 2 2) rfl rfl ih

theorem copy_tail (x acc : Bits) :
    execute (code d) (2*x.length+2) ⟨5,x,[],acc⟩ =
      some (acc.reverse ++ x,2*x.length+2) := by
  induction x generalizing acc with
  | nil => rw [List.append_nil]; rfl
  | cons b x ih =>
    have h : Steps (code d) ⟨5,b::x,[],acc⟩ ⟨5,x,[],b::acc⟩ 2 := by
      cases b <;> refine step (i := .pop false 4 6 7) rfl rfl ?_
      · exact step (i := .emit false 5) rfl rfl stop
      · exact step (i := .emit true 5) rfl rfl stop
    rw [List.length_cons,show 2*(x.length+1)+2 = 2*x.length+2+2 by omega]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using h (ih _)

private theorem framed {a : ℕ}
    (g : ∀ k, k < 6 → (code d)[a + k]? = some (field a k)) (x tail r acc : Bits) :
    Steps (code d) ⟨a,frame x ++ tail,r,acc⟩
      ⟨a+6,tail,r,(frame x).reverse ++ acc⟩ (2*(frame x).length) := by
  induction x generalizing acc with
  | nil =>
    refine step (g 0 (by decide)) rfl ?_
    exact step (g 5 (by decide)) rfl stop
  | cons b x ih =>
    rw [frame,List.length_cons,List.length_cons,
      show 2*((frame x).length+1+1) = 2*(frame x).length+4 by omega]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    refine step (g 0 (by decide)) rfl ?_
    refine step (g 1 (by decide)) rfl ?_
    cases b <;> refine step (g 2 (by decide)) rfl ?_
    · exact step (g 3 (by decide)) rfl (ih _)
    · exact step (g 4 (by decide)) rfl (ih _)

private theorem signed {j : ℕ} (hj : j < d) (b : Bool) (x y tail r acc : Bits) :
    let bits := b :: (frame x ++ frame y)
    Steps (code d) ⟨addr j,bits ++ tail,r,acc⟩
      ⟨addr (j+1),tail,r,bits.reverse ++ acc⟩ (2*bits.length) := by
  have g := fetch d hj
  have num : ∀ k, k < 6 → (code d)[addr j + 3 + k]? = some (field (addr j + 3) k) := by
    intro k hk
    have hf := g (3+k) (by omega)
    rw [Nat.add_assoc]
    interval_cases k <;> exact hf
  have den : ∀ k, k < 6 → (code d)[addr j + 9 + k]? = some (field (addr j + 9) k) := by
    intro k hk
    have hf := g (9+k) (by omega)
    rw [Nat.add_assoc]
    interval_cases k <;> exact hf
  have hab := join (framed d num x (frame y ++ tail) r (b::acc))
    (framed d den y tail r ((frame x).reverse ++ b::acc))
  simp only [List.cons_append,List.append_assoc,List.reverse_cons,List.reverse_append,
    List.length_cons,List.length_append]
  rw [show addr (j+1) = addr j + 9 + 6 by unfold addr; omega,
    show 2*((frame x).length+(frame y).length+1) =
      2*(frame x).length+2*(frame y).length+2 by omega]
  cases b <;> refine step (g 0 (by decide)) rfl ?_
  · exact step (g 1 (by decide)) rfl hab
  · exact step (g 2 (by decide)) rfl hab

private theorem row (xs : List ℚ) (j : ℕ) (hj : j + xs.length = d) (tail r acc : Bits) :
    let u := xs.flatMap rational
    Steps (code d) ⟨addr j,u ++ tail,r,acc⟩ ⟨addr d,tail,r,u.reverse ++ acc⟩
      (2*u.length) := by
  induction xs generalizing j acc with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at hj
    subst j
    exact stop
  | cons q xs ih =>
    rw [List.length_cons] at hj
    have hx : Steps (code d)
        ⟨addr j,rational q ++ (xs.flatMap rational ++ tail),r,acc⟩
        ⟨addr (j+1),xs.flatMap rational ++ tail,r,(rational q).reverse ++ acc⟩
        (2*(rational q).length) := by
      rw [rational,integer,List.cons_append,FramePair.natural_frame,FramePair.natural_frame]
      exact signed d (by omega : j < d) _ _ _ _ _ _
    simp only [List.flatMap_cons,List.append_assoc,List.reverse_append,List.length_append,Nat.mul_add]
    exact join hx (ih (j+1) (by omega) _)

private theorem insert (tail r acc : Bits) :
    Steps (code d) ⟨addr d,tail,true::r,acc⟩ ⟨addr 0,tail,r,(rational 0).reverse ++ acc⟩ 6 := by
  refine step (loop_fetch d) rfl ?_
  refine step (i := .emit false 9) rfl rfl ?_
  refine step (i := .emit false 10) rfl rfl ?_
  refine step (i := .emit true 11) rfl rfl ?_
  refine step (i := .emit true 12) rfl rfl ?_
  exact step (i := .emit false 23) rfl rfl stop

private theorem finish (tail acc : Bits) :
    execute (code d) (2*tail.length+13) ⟨addr d,tail,[],acc⟩ =
      some (acc.reverse ++ (rational 0 ++ rational 0 ++ tail),2*tail.length+13) := by
  have h : Steps (code d) ⟨addr d,tail,[],acc⟩
      ⟨5,tail,[],(rational 0 ++ rational 0).reverse ++ acc⟩ 11 := by
    refine step (loop_fetch d) rfl ?_
    refine step (i := .emit false 14) rfl rfl ?_
    refine step (i := .emit false 15) rfl rfl ?_
    refine step (i := .emit true 16) rfl rfl ?_
    refine step (i := .emit true 17) rfl rfl ?_
    refine step (i := .emit false 18) rfl rfl ?_
    refine step (i := .emit false 19) rfl rfl ?_
    refine step (i := .emit false 20) rfl rfl ?_
    refine step (i := .emit true 21) rfl rfl ?_
    refine step (i := .emit true 22) rfl rfl ?_
    exact step (i := .emit false 5) rfl rfl stop
  have he := h (copy_tail d tail _)
  rw [List.reverse_append,List.reverse_reverse,List.append_assoc] at he
  exact he

def pad (v : Fin d → ℚ) := rational 0 ++ rationals v

private theorem rows (xs : List (Fin d → ℚ)) (tail acc : Bits) :
    Steps (code d)
      ⟨addr d,xs.flatMap rationals ++ tail,List.replicate xs.length true,acc⟩
      ⟨addr d,tail,[],(xs.flatMap (pad d)).reverse ++ acc⟩
      (6*xs.length + 2*(xs.flatMap rationals).length) := by
  induction xs generalizing acc with
  | nil => exact stop
  | cons v xs ih =>
    have h := insert d (rationals v ++ (xs.flatMap rationals ++ tail))
      (List.replicate xs.length true) acc
    have hr := row d (List.ofFn v) 0 (by simp)
      (xs.flatMap rationals ++ tail) (List.replicate xs.length true) ((rational 0).reverse ++ acc)
    have hs := join (join h hr) (ih ((rationals v).reverse ++ ((rational 0).reverse ++ acc)))
    rw [List.flatMap_cons,List.flatMap_cons,List.reverse_append,pad,List.reverse_append,
      List.append_assoc,List.append_assoc,List.append_assoc,List.length_cons,
      List.length_append,List.replicate_succ]
    rw [show 6*(xs.length+1)+2*((rationals v).length+(xs.flatMap rationals).length) =
      6+2*(rationals v).length+(6*xs.length+2*(xs.flatMap rationals).length) by omega]
    exact hs

def input (xs : List (Fin d → ℚ)) (tail : Bits) : Bits :=
  List.replicate xs.length true ++ false :: (natural d ++ (xs.flatMap rationals ++ tail))

def ticks (xs : List (Fin d → ℚ)) (tail : Bits) :=
  2*tail.length+13 + (6*xs.length + 2*(xs.flatMap rationals).length) +
    (natural d).length + (2*xs.length+1)

theorem execution (xs : List (Fin d → ℚ)) (tail : Bits) :
    let t := ticks d xs tail
    run (code d) (input d xs tail) t =
      some (xs.flatMap (pad d) ++ (rational 0 ++ rational 0 ++ tail),t) := by
  have ha := tokens d xs.length [] (natural d ++ (xs.flatMap rationals ++ tail))
  rw [List.append_nil,FramePair.natural_frame] at ha
  have hb := skip_header d d.bits (List.replicate xs.length true) (xs.flatMap rationals ++ tail)
  have hc := rows d xs tail []
  rw [List.append_nil] at hc
  have he := ha (hb (hc (finish d tail (xs.flatMap (pad d)).reverse)))
  rw [List.reverse_reverse] at he
  simpa only [ticks,input,FramePair.natural_frame] using he

def insertZeros (n : ℕ) : BitRoutine :=
  ⟨code n,fun x ↦ 8*x+14,⟨8*X+14,fun x ↦ by simp only [eval_add,eval_mul,eval_X,eval_ofNat]⟩⟩

theorem insertZeros_spec (xs : List (Fin d → ℚ)) (tail : Bits) :
    (insertZeros d).Emits (input d xs tail)
      (xs.flatMap (pad d) ++ (rational 0 ++ rational 0 ++ tail)) := by
  refine ⟨_,run_mono (execution d xs tail) ?_⟩
  simp only [ticks,insertZeros,input,List.length_append,List.length_cons,List.length_replicate]
  omega

def counter : BitRoutine :=
  ⟨ColumnInput.code,fun x ↦ 62*x+24,
    ⟨62*X+24,fun x ↦ by simp only [eval_add,eval_mul,eval_X,eval_ofNat]⟩⟩

theorem count {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    counter.Emits (system A b) (input n (List.ofFn (fun i ↦ A i)) (rationals b)) := by
  let rest := natural n ++ ((List.ofFn (fun i ↦ A i)).flatMap rationals ++ rationals b)
  obtain ⟨u,hu,hb⟩ := UnaryRows.linear m
  obtain ⟨t,ht,hc⟩ := FrameMachine.head_run false rest hu
  have hi : system A b = frame m.bits ++ rest := by
    simp only [system,rest,List.append_assoc,FramePair.natural_frame]
  have ho : input n (List.ofFn (fun i ↦ A i)) (rationals b) =
      FrameMachine.output false (List.replicate m true ++ [false]) ++ rest := by
    rw [input,List.length_ofFn,FrameMachine.output,if_neg (by decide : ¬ false = true),
      List.append_assoc,List.singleton_append]
  rw [hi,ho]
  refine ⟨t,run_mono ht ?_⟩
  have hm : m ≤ rest.length := by
    unfold rest
    rw [List.length_append,List.length_append,rationals_length]
    omega
  simp only [counter,List.length_append,SignedSum.frame_size]
  omega

def routine (n : ℕ) := counter.seq (insertZeros n)

theorem emits {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    (routine n).Emits (system A b)
      ((List.ofFn (fun i ↦ Fin.cons (0 : ℚ) (A i))).flatMap rationals ++
        (rational 0 ++ rational 0 ++ rationals b)) := by
  have hv (v : Fin n → ℚ) : rationals (Fin.cons (0 : ℚ) v) = pad n v := by
    simp only [rationals,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,List.flatMap_cons,pad]
  have hl : List.ofFn (fun i ↦ Fin.cons (0 : ℚ) (A i)) =
      (List.ofFn (fun i ↦ A i)).map (fun v : Fin n → ℚ ↦ (Fin.cons (0 : ℚ) v : Fin (n+1) → ℚ)) := by
    rw [List.map_ofFn]
    rfl
  simp only [hl,List.flatMap_map,hv]
  exact BitRoutine.chain (count A b) (insertZeros_spec n _ _)

end FlatnessBits.GraphTail
