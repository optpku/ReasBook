/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackMeter
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackProduct
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_StackFull

/-! Sequential calls with a persistent binary clock.
The preparation of the data stacks remains separate. -/
namespace FlatnessBits.MeterChain
open StackStop StackTick CounterBits Binary

abbrev Action := Bits → ℕ → Option (Bits × Bits × ℕ)

def Runs (a : Action) (out : Bits) (t : ℕ) :=
  ∀ x c, ∃ y d, a x c = some (out, y, d) ∧ value y = value x + t ∧
    c + 5 * t ≤ d ∧ d + potential y = c + potential x + 9 * t

def call (p : Program) (s : Config) (h : Stops p s) : Action := StackMeter.walk p s h

variable {p : Program} {s : Config} {a : Action} {out z : Bits} {f t u : ℕ}

theorem single (he : execute p f s = some (out, t)) :
    Runs (call p s (simulate he).1) out t := StackMeter.simulate _ he

theorem output (ha : Runs a out t) {x y : Bits} {c d : ℕ}
    (e : a x c = some (z, y, d)) : z = out := by
  obtain ⟨_, _, h, _⟩ := ha x c
  exact (Prod.mk.inj (Option.some.inj (e.symm.trans h))).1

def thenCall (ha : Runs a out t) (p : Program) (init : Bits → Config)
    (h : Stops p (init out)) : Action := fun x c ↦
  match he : a x c with
  | none => none
  | some (v, y, d) => call p (init v) (by rw [output ha he]; exact h) y d

theorem joined (ha : Runs a out t) (init : Bits → Config)
    (he : execute p f (init out) = some (z, u)) :
    Runs (thenCall ha p init (simulate he).1) z (t + u) := by
  intro x c
  obtain ⟨y,d,hy,hv,hc,hp⟩ := ha x c
  obtain ⟨b,j,hb,hv',hc',hp'⟩ := single he y d
  refine ⟨b, j, ?_, by omega, by omega, by omega⟩
  rw [thenCall]
  split
  · rename_i h
    rw [hy] at h
    contradiction
  · rename_i v b' j' h
    cases hy.symm.trans h
    exact hb

theorem fresh (ha : Runs a out t) :
    ∃ y d, a [] 0 = some (out, y, d) ∧ value y = t ∧
      5 * t ≤ d ∧ d + potential y = 9 * t ∧ d ≤ 9 * t := by
  obtain ⟨y,d,he,hv,hc,hp⟩ := ha [] 0
  simp only [value, potential, Nat.zero_add] at hv hc hp
  exact ⟨y,d,he,hv,hc,hp,by omega⟩

def enclose (x : Bits) : Action :=
  call QueueFields.frameCode { left := x } (simulate (QueueFields.frame_run x [])).1

theorem framed (x : Bits) : Runs (enclose x) (frame x) (3 * x.length + 3) :=
  single (QueueFields.frame_run x [])

def assemble (x y : Bits) : Action :=
  thenCall (framed x) QueueFields.code (fun a ↦ ⟨0, a, y, []⟩)
    (simulate (QueueFields.execution (frame x) y [])).1

theorem assembled (x y : Bits) :
    Runs (assemble x y) (frame x ++ y) (7 * x.length + 2 * y.length + 8) := by
  have h := joined (framed x) (fun a ↦ ⟨0, a, y, []⟩) (QueueFields.execution (frame x) y [])
  rw [show 7 * x.length + 2 * y.length + 8 =
    3 * x.length + 3 + (2 * ((frame x).length + y.length) + 3) by
      rw [SystemFrames.frame_length]; omega]
  exact h

def push (x y : Bits) : Action :=
  thenCall (assembled x y) QueuePrepend.routine.code (fun z ↦ { left := z })
    (simulate (QueuePrepend.execution x y)).1

theorem pushed (x y : Bits) :
    Runs (push x y) (x ++ y) (10 * x.length + 4 * y.length + 11) := by
  have h := joined (assembled x y) (fun z ↦ { left := z }) (QueuePrepend.execution x y)
  rw [show 10 * x.length + 4 * y.length + 11 = 7 * x.length + 2 * y.length + 8 +
    (3 * x.length + 2 * y.length + 3) by omega]
  exact h

def add (x y : Bits) : Action :=
  thenCall (assembled x y) FrameAdder.code (fun z ↦ { left := z }) (StackAdd.halts x y)

theorem add_word (w : ℕ) (i j : ℤ) :
    Runs (add (word w i) (word w j)) (word w (i+j)) (StackProduct.addCost w) := by
  have e := FrameAdder.add_word w i j
  unfold FrameAdder.add at e
  rw [word_length] at e
  have h := joined (assembled (word w i) (word w j)) (fun z ↦ { left := z }) e
  unfold StackProduct.addCost
  have hcost : 7 * (word w i).length + 2 * (word w j).length + 8 = 7 * w + 2 * w + 8 := by simp [word_length]
  rw [← hcost]
  exact h

end FlatnessBits.MeterChain
namespace FlatnessBits.MeterMask
open StackTick CounterBits TotalRun
open StackTrace (valid next)
variable {p : Program} {s : Config}

def walk (p : Program) (s : Config) (h : Terminates p s) (x : Bits) (a : ℕ) :
    (Bits × Bits) × Bits × ℕ :=
  let (y,k) := tick x
  match hi : p[s.pc]? with
  | none => (valid h hi).elim
  | some i =>
    match ha : advance s i with
    | none => ((s.written.reverse, s.left), y, a + 1 + k)
    | some u => walk p u (next h hi ha) y (a + 1 + k)
termination_by rank h
decreasing_by exact decrease h hi ha _

theorem simulate {f t : ℕ} {y z : Bits} (h : Terminates p s)
    (he : ReadDigits.trace p f s = some (y, z, t)) (x : Bits) (a : ℕ) :
    ∃ b c, walk p s h x a = ((y, z), b, c) ∧ value b = value x + t ∧
      a + 5*t ≤ c ∧ c + potential b = a + potential x + 9*t := by
  induction f generalizing s t x a with
  | zero => contradiction
  | succ f ih =>
    have hv := value_incr x
    have hp := deposit x
    rw [walk]
    simp only [exact_tick]
    split
    · rename_i bad
      exact (valid h bad).elim
    · rename_i inst hi
      split
      · rename_i ha
        simp only [ReadDigits.trace, hi, Option.bind_eq_bind, Option.bind_some,
          ha, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl,rfl,rfl⟩ := he
        exact ⟨_, _, rfl, hv, by omega, by omega⟩
      · rename_i u ha
        cases hd : ReadDigits.trace p f u with
        | none => simp [ReadDigits.trace, hi, ha, hd] at he
        | some b =>
          obtain ⟨out, left, cost⟩ := b
          simp only [ReadDigits.trace, hi, Option.bind_eq_bind, Option.bind_some, ha, hd,
            Option.pure_def, Option.some.injEq, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          obtain ⟨b,c,hb,hv',hc,hp'⟩ :=
            ih (next h hi ha) hd (incr x) (a + 1 + (4 * carries x + 4))
          exact ⟨b, c, hb, by omega, by omega, by omega⟩

end FlatnessBits.MeterMask
namespace FlatnessBits.MeterProduct
open MeterChain Binary CounterBits StackTick
abbrev Proc (α : Type) := Bits → ℕ → Option (α × Bits × ℕ)
variable {α β : Type}

def Gives (f : Proc α) (out : α) (t : ℕ) :=
  ∀ x c, ∃ y d, f x c = some (out, y, d) ∧ value y = value x + t ∧
    c + 5 * t ≤ d ∧ d + potential y = c + potential x + 9 * t

def seq (f : Proc α) (g : α → Proc β) : Proc β := fun x c ↦ do
  let (v, y, d) ← f x c
  g v y d

theorem series {f : Proc α} {g : α → Proc β} {v : α} {w : β} {t u : ℕ}
    (hf : Gives f v t) (hg : Gives (g v) w u) : Gives (seq f g) w (t+u) := by
  intro x c
  obtain ⟨y,d,hy,hv,hc,hp⟩ := hf x c
  obtain ⟨b,j,hb,hv',hc',hp'⟩ := hg y d
  exact ⟨b,j,by simp [seq,hy,hb],by omega,by omega,by omega⟩

def mask (b : Bool) (v : Bits) : Proc (Bits × Bits) := fun x c ↦
  some (MeterMask.walk (StackMask.code b) { left := v }
    (StackTrace.terminates (StackMask.bounded_spec b v)) x c)

theorem masked (b : Bool) (v : Bits) :
    Gives (mask b v) (StackProduct.pick b v, v) (5*v.length+3) := by
  intro x c
  obtain ⟨a,d,h,hv,hc,hp⟩ := MeterMask.simulate _ (StackMask.bounded_spec b v) x c
  exact ⟨a,d,congrArg some h,hv,hc,hp⟩

def shift (x : Bits) : Action :=
  call doubleCode { left := x } (StackWords.double_stops x)

theorem shifted (w : ℕ) (x : ℤ) :
    Gives (shift (word w x)) (word w (2*x)) (doubleCost w) :=
  single (double_word w x)

def reverse (x : Bits) : Action :=
  call FrameReverse.code { left := x } (StackStop.simulate (FrameReverse.execution x)).1

theorem reversed (x : Bits) : Gives (reverse x) x.reverse (4 * x.length + 3) :=
  single (FrameReverse.execution x)

def done (v : α) : Proc α := fun x c ↦ some (v,x,c)

theorem finished (v : α) : Gives (done v) v 0 := by
  intro x c
  exact ⟨x,c,rfl,by omega,by omega,by omega⟩

def scan (y : Bits) : Bits → Bits → Action
  | [], acc => done acc
  | b :: bs, acc =>
    seq (shift acc) fun a ↦
    seq (mask b y) fun m ↦
    seq (add a m.1) fun v ↦ scan m.2 bs v

def run (x y : Bits) : Action :=
  seq (reverse x) fun xs ↦
  seq (mask false y) fun m ↦ scan m.2 xs m.1

end FlatnessBits.MeterProduct
namespace FlatnessBits.MeterProduct
open MeterChain Binary

theorem addition (w : ℕ) (i j : ℤ) :
    Gives (add (word w i) (word w j)) (word w (i+j)) (StackProduct.addCost w) :=
  add_word w i j

theorem scans (w : ℕ) (y : ℤ) (bs : Bits) (acc : ℤ) (c : ℕ) {z : Bits} {d : ℕ}
    (he : StackProduct.scan (word w y) bs (word w acc) c = some (z,d)) :
    c + bs.length * StackProduct.perBit w = d ∧
      Gives (scan (word w y) bs (word w acc)) z (bs.length * StackProduct.perBit w) := by
  induction bs generalizing acc c with
  | nil =>
    simp only [StackProduct.scan, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    rw [List.length_nil, Nat.zero_mul, Nat.add_zero]
    exact ⟨rfl, finished _⟩
  | cons b bs ih =>
    have hm := masked b (word w y)
    rw [StackProduct.pick_word, word_length] at hm
    simp only [StackProduct.scan, StackProduct.shift_word, StackProduct.kept,
      StackProduct.pick_word, word_length, Option.bind_eq_bind, Option.bind_some,
      StackProduct.plus_word] at he
    obtain ⟨hd,hg⟩ := ih _ _ he
    rw [List.length_cons, Nat.succ_mul]
    unfold StackProduct.perBit at *
    constructor
    · omega
    · rw [scan, show bs.length * (doubleCost w + (5*w+3) + StackProduct.addCost w) +
          (doubleCost w + (5*w+3) + StackProduct.addCost w) =
        doubleCost w + (5*w+3 + (StackProduct.addCost w +
          bs.length * (doubleCost w + (5*w+3) + StackProduct.addCost w))) by omega]
      apply series (shifted w acc)
      apply series hm
      apply series (addition _ _ _)
      exact hg

theorem product (w : ℕ) (x y : ℤ) :
    Gives (run (word w x) (word w y)) (word w (x*y)) (StackProduct.cost w) := by
  have hm := masked false (word w y)
  have hr := reversed (word w x)
  rw [word_length] at hr
  simp only [StackProduct.pick_word, word_length, Bool.false_eq_true, if_false] at hm
  have he := StackProduct.execution w x y
  simp only [StackProduct.run, WireJoin.move_eq, StackProduct.kept, StackProduct.pick_word,
    word_length, List.length_nil, Nat.zero_add, Nat.mul_zero, Nat.add_zero, List.append_nil,
    Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, if_false] at he
  have h := (scans w y _ 0 _ he).2
  rw [List.length_reverse, word_length] at h
  rw [run, StackProduct.cost, Nat.add_assoc]
  apply series hr
  apply series hm
  exact h

end FlatnessBits.MeterProduct
namespace FlatnessBits.MeterEval
open MeterChain MeterProduct Binary FractionExpr StackEval

abbrev Pair := Bits × Bits

def load (w : ℕ) (z : ℤ) : Action :=
  call WordReader.code { left := WordReader.input w z } (StackWords.load_stops w z)

theorem loaded (w : ℕ) (z : ℤ) (h : z.natAbs.size ≤ w) :
    Gives (load w z) (word w z) (FractionOps.loadCost w z) :=
  single (WordReader.exact_execution w z h)

def both (a b : Action) : Proc Pair := seq a fun x ↦ seq b fun y ↦ done (x, y)

theorem paired {a b : Action} {x y : Bits} {t u : ℕ} (ha : Gives a x t) (hb : Gives b y u) :
    Gives (both a b) (x, y) (t+u) := by
  unfold both
  apply series ha
  conv_rhs => rw [← Nat.add_zero u]
  apply series hb
  exact finished _

theorem copied (w : ℕ) (i : ℤ) :
    Gives (mask true (word w i)) (word w i, word w i) (5*w+3) := by
  have h := masked true (word w i)
  rw [word_length] at h
  exact h

def sum (x y : Pair) : Proc Pair :=
  seq (mask true x.2) fun d ↦
  seq (mask true y.2) fun e ↦
  seq (MeterProduct.run x.1 e.1) fun u ↦
  seq (MeterProduct.run y.1 d.1) fun v ↦
  both (add u v) (MeterProduct.run d.2 e.2)

def diff (w : ℕ) (x y : Pair) : Proc Pair :=
  seq (mask true x.2) fun d ↦
  seq (mask true y.2) fun e ↦
  seq (MeterProduct.run x.1 e.1) fun u ↦
  seq (MeterProduct.run y.1 d.1) fun v ↦
  seq (load w (-1)) fun k ↦
  seq (MeterProduct.run v k) fun z ↦
  both (add u z) (MeterProduct.run d.2 e.2)

def times (x y : Pair) : Proc Pair :=
  both (MeterProduct.run x.1 y.1) (MeterProduct.run x.2 y.2)

def pair (w : ℕ) (a b : ℤ) : Pair := (word w a, word w b)

theorem sum_spec (w : ℕ) (a b c d : ℤ) :
    Gives (sum (pair w a b) (pair w c d)) (pair w (a*d+c*b) (b*d)) (sumCost w) := by
  unfold sum sumCost pair
  simp only [Nat.add_assoc]
  rw [← Nat.add_assoc (5*w) 3]
  apply series (copied w b)
  rw [← Nat.add_assoc (5*w) 3]
  apply series (copied w d)
  apply series (product w a d)
  apply series (product w c b)
  exact paired (addition w _ _) (product w b d)

theorem diff_spec (w : ℕ) (a b c d : ℤ) (h : 1 ≤ w) :
    Gives (diff w (pair w a b) (pair w c d)) (pair w (a*d+c*b*(-1)) (b*d)) (diffCost w) := by
  unfold diff diffCost pair
  simp only [Nat.add_assoc]
  rw [← Nat.add_assoc (5*w) 3]
  apply series (copied w b)
  rw [← Nat.add_assoc (5*w) 3]
  apply series (copied w d)
  apply series (product w a d)
  apply series (product w c b)
  apply series (loaded w (-1) (by exact h))
  apply series (product w (c*b) (-1))
  exact paired (addition w _ _) (product w b d)

theorem mul_spec (w : ℕ) (a b c d : ℤ) :
    Gives (times (pair w a b) (pair w c d)) (pair w (a*c) (b*d)) (StackEval.mulCost w) :=
  paired (product w a c) (product w b d)

def eval (w : ℕ) : Expr → Proc Pair
  | .lit q => both (load w q.num) (load w q.den)
  | .add x y => seq (eval w x) fun a ↦ seq (eval w y) fun b ↦ sum a b
  | .sub x y => seq (eval w x) fun a ↦ seq (eval w y) fun b ↦ diff w a b
  | .mul x y => seq (eval w x) fun a ↦ seq (eval w y) fun b ↦ times a b

theorem execution (e : Expr) (w : ℕ) (h : weight e ≤ w) :
    Gives (eval w e) (pair w (num e) (den e)) (charge w e) := by
  induction e with
  | lit q =>
    rw [weight, EncodingSize.rational_eq] at h
    exact paired (loaded w q.num (by omega))
      (loaded w q.den (by rw [Int.natAbs_natCast]; omega))
  | add x y hx hy =>
    rw [weight] at h
    rw [eval, charge, Nat.add_assoc, num, den]
    apply series (hx (by omega))
    apply series (hy (by omega))
    exact sum_spec _ _ _ _ _
  | sub x y hx hy =>
    rw [weight] at h
    rw [eval, charge, Nat.add_assoc, num, den]
    apply series (hx (by omega))
    apply series (hy (by omega))
    exact diff_spec _ _ _ _ _ (by omega)
  | mul x y hx hy =>
    rw [weight] at h
    rw [eval, charge, Nat.add_assoc, num, den]
    apply series (hx (by omega))
    apply series (hy (by omega))
    exact mul_spec _ _ _ _ _

def sign (x : Bits) : Action :=
  call SignBit.code { left := x } (StackWords.sign_stops x)

def test (e : Expr) : Action := seq (eval (weight e) e) fun x ↦ sign x.1

theorem test_spec (e : Expr) :
    Gives (test e) [decide (0 ≤ val e)] (steps e) := by
  have h := single (SignBit.test_word _ _ (fits e).1)
  simp only [FractionEval.nonneg] at h
  unfold test steps
  apply series (execution e _ le_rfl)
  exact h

end FlatnessBits.MeterEval

namespace FlatnessBits.MeterEval
open MeterProduct FractionExpr StackTick CounterBits

def all : List Expr → Proc Bool
  | [] => done true
  | e :: es => seq (test e) fun bit ↦ seq (all es) fun rest ↦ done (bit.headD false && rest)

theorem all_spec (es : List Expr) :
    Gives (all es) (es.all fun e ↦ decide (0 ≤ val e)) (es.map StackEval.steps).sum := by
  induction es with
  | nil => exact finished _
  | cons e es ih =>
    rw [all, List.map_cons, List.sum_cons, List.all_cons]
    apply series (test_spec e)
    conv_rhs => rw [← Nat.add_zero (es.map StackEval.steps).sum]
    apply series ih
    exact finished _

theorem all_meter (es : List Expr) :
    ∃ ok t b c, StackEval.all es = some (ok,t) ∧ all es [] 0 = some (ok,b,c) ∧
      value b = t ∧ ok = (es.all fun e ↦ decide (0 ≤ val e)) ∧
      c + potential b = 9*t ∧ 5*t ≤ c ∧ c ≤ 9*t ∧
      c ≤ 27 * (es.map FractionEval.steps).sum := by
  obtain ⟨b,c,h,hv,hc,hp⟩ := all_spec es [] 0
  have le := (StackEval.sums (fun e ↦ (StackEval.stages e).2) es).2
  simp only [potential, CounterBits.value, Nat.zero_add] at hp hv hc
  exact ⟨_,_,b,c,StackEval.all_spec es,h,hv,rfl,hp,hc,by omega,by omega⟩

end FlatnessBits.MeterEval

namespace FlatnessBits.MeterOuter
open DetRows FractionExpr MeterProduct
open Columns (Shape)
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
  (C : Shape n) (a : Fin n → ℚ) (r : Fin n → Fin m)

def nonzero (e : Expr) : Proc Bool :=
  seq (MeterEval.test e) fun p ↦ seq (MeterEval.test (.sub (.lit 0) e)) fun q ↦
    done (!(p.headD false && q.headD false))

theorem nonzero_spec (e : Expr) :
    Gives (nonzero e) (decide (val e ≠ 0)) (StackSign.subtotal e) := by
  rw [nonzero, StackSign.subtotal]
  apply series (MeterEval.test_spec e)
  conv_rhs => rw [← Nat.add_zero (StackEval.steps _)]
  apply series (MeterEval.test_spec _)
  have ht := StackSign.execution e
  simp only [StackSign.test, StackEval.test_spec, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq] at ht
  rw [← ht.1]
  exact finished _

def row : Proc Bool :=
  seq (nonzero (denom A r)) fun ok ↦
    if !ok then done true else
    seq (MeterEval.all (rows A b r)) fun feas ↦
      if !feas then done true else
      seq (MeterEval.test (gap A b C a r)) fun p ↦ done (p.headD false)

theorem row_spec :
    Gives (row A b C a r) (VertexTest.testRow A b C a r) (StackOuter.charge A b C a r) := by
  have h := StackOuter.row_spec A b C a r
  simp only [StackOuter.row, StackSign.execution, StackEval.all_spec, StackEval.test_spec,
    Option.bind_eq_bind, Option.bind_some] at h
  rw [row]
  generalize h₁ : decide (val (denom A r) ≠ 0) = p at h
  have ht := nonzero_spec (denom A r)
  rw [h₁] at ht
  cases p
  · simp only [Bool.not_false, if_true, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2]
    conv_rhs => rw [← Nat.add_zero (StackSign.subtotal _)]
    apply series ht
    exact finished _
  · simp only [Bool.not_true, Bool.false_eq_true, if_false] at h
    have hf := MeterEval.all_spec (rows A b r)
    generalize h₂ : (rows A b r).all (fun e ↦ decide (0 ≤ val e)) = q at h hf
    cases q
    · simp only [Bool.not_false, if_true, Option.pure_def, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, ← h.2]
      apply series ht
      simp only [Bool.not_true, Bool.false_eq_true, if_false]
      conv_rhs => rw [← Nat.add_zero (List.sum _)]
      apply series hf
      exact finished _
    · simp only [Bool.not_true, Bool.false_eq_true, if_false, Option.pure_def, Option.bind_some,
        Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, ← h.2, Nat.add_assoc]
      apply series ht
      simp only [Bool.not_true, Bool.false_eq_true, if_false]
      apply series hf
      simp only [Bool.not_true, Bool.false_eq_true, if_false]
      conv_rhs => rw [← Nat.add_zero (StackEval.steps _)]
      apply series (MeterEval.test_spec _)
      exact finished _

def scan : List (Fin n → Fin m) → Proc Bool
  | [] => done true
  | i :: is => seq (row A b C a i) fun p ↦ seq (scan is) fun q ↦ done (p && q)

theorem scan_spec (rs : List (Fin n → Fin m)) :
    Gives (scan A b C a rs) (rs.all (VertexTest.testRow A b C a))
      (rs.map (StackOuter.charge A b C a)).sum := by
  induction rs with
  | nil => exact finished _
  | cons i is ih =>
    rw [scan, List.map_cons, List.sum_cons, List.all_cons]
    apply series (row_spec A b C a i)
    conv_rhs => rw [← Nat.add_zero (List.sum _)]
    apply series ih
    exact finished _

def test := scan A b C a (VertexTest.tuples m n)

theorem execution :
    Gives (test A b C a) (VertexTest.check A b C a) (StackOuter.subtotal A b C a) :=
  scan_spec A b C a _

end FlatnessBits.MeterOuter

namespace FlatnessBits.MeterScan
open FlatnessGeometry RationalGrid MeterProduct StackTick
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

/-- Return the scale computation's own charge separately. The binary
counter is carried through the determinant, inner and outer tests. -/
def inspect (p : Data n) : Proc (Option (Data n) × ℕ) :=
  seq (MeterOuter.nonzero (DetExpr.expr p.1)) fun unit ↦
    if !unit then done (none, 0) else
    let q := (StackScale.run p.1).get (by rw [StackScale.execution]; rfl)
    seq (MeterEval.all (DetInner.rows A b q.1 p.2)) fun inner ↦
      if !inner then done (none, q.2) else
      seq (MeterOuter.test A b p.1 p.2) fun outer ↦
        done ((if outer then some (q.1,p.2) else none),q.2)

theorem single (p : Data n) :
    ∃ r s t, StackScan.inspect A b p = (r,t+s) ∧ Gives (inspect A b p) (r,s) t := by
  suffices ∃ r s t, StackScan.test A b p = some (r,t+s) ∧ Gives (inspect A b p) (r,s) t by
    obtain ⟨r,s,t,he,hg⟩ := this
    exact ⟨r,s,t,by simp [StackScan.inspect, he],hg⟩
  have hn := MeterOuter.nonzero_spec (DetExpr.expr p.1)
  have hi := MeterEval.all_spec (DetInner.rows A b (innerMatrix p.1) p.2)
  have ho := MeterOuter.execution A b p.1 p.2
  simp only [StackScan.test, StackSign.execution, StackScale.execution,
    StackEval.all_spec, StackOuter.execution, Option.bind_eq_bind, Option.bind_some,
    inspect, Option.get_some]
  generalize decide (FractionExpr.val (DetExpr.expr p.1) ≠ 0) = unit at hn ⊢
  cases unit
  · simp only [Bool.not_false, if_true, Option.pure_def]
    refine ⟨none,0,StackSign.subtotal (DetExpr.expr p.1),rfl,?_⟩
    conv_rhs => rw [← Nat.add_zero (StackSign.subtotal _)]
    apply series hn
    exact finished _
  · simp only [Bool.not_true, Bool.false_eq_true, if_false, Option.pure_def, Option.bind_some]
    generalize (DetInner.rows A b (innerMatrix p.1) p.2).all
      (fun e ↦ decide (0 ≤ FractionExpr.val e)) = ok at hi ⊢
    cases ok
    · simp only [Bool.not_false, if_true]
      refine ⟨none,_,_,rfl,?_⟩
      apply series hn
      simp only [Bool.not_true, Bool.false_eq_true, if_false]
      conv_rhs => rw [← Nat.add_zero (List.sum _)]
      apply series hi
      exact finished _
    · simp only [Bool.not_true, Bool.false_eq_true, if_false]
      refine ⟨_,_,_,rfl,?_⟩
      rw [Nat.add_assoc]
      apply series hn
      simp only [Bool.not_true, Bool.false_eq_true, if_false]
      apply series hi
      simp only [Bool.not_true, Bool.false_eq_true, if_false]
      conv_rhs => rw [← Nat.add_zero (StackOuter.subtotal _ _ _ _)]
      apply series ho
      exact finished _

def scan : List (Data n) → Proc ((Option (Data n) × ℕ) × ℕ)
  | [] => done ((none,0),0)
  | p :: ps => seq (inspect A b p) fun z ↦
    match z.1 with
    | some q => done ((some q,1),z.2)
    | none => seq (scan ps) fun w ↦ done ((w.1.1, w.1.2+1),z.2+w.2)

theorem scans (xs : List (Data n)) :
    ∃ r s t, StackScan.scan A b xs = (r, t+s) ∧ Gives (scan A b xs) (r,s) t := by
  induction xs with
  | nil => exact ⟨(none,0),0,0,rfl,finished _⟩
  | cons p ps ih =>
    obtain ⟨r,s,t,he,hg⟩ := single A b p
    rw [StackScan.scan, he, scan]
    cases r with
    | some q =>
      refine ⟨(some q,1),s,t,rfl,?_⟩
      conv_rhs => rw [← Nat.add_zero t]
      apply series hg
      exact finished _
    | none =>
      obtain ⟨⟨r,j⟩,u,v,hr,hv⟩ := ih
      refine ⟨(r,j+1),s+u,t+v,?_,?_⟩
      · simp only [hr, Prod.mk.injEq, true_and]
        omega
      · apply series hg
        conv_rhs => rw [← Nat.add_zero v]
        apply series hv
        exact finished _

theorem grid (xs : List (Data n)) :
    ∃ r s y d, scan A b xs [] 0 = some ((r,s),y,d) ∧
      StackScan.scan A b xs = (r,CounterBits.value y + s) ∧
      d + potential y = 9 * CounterBits.value y ∧
      (StackScan.scan A b xs).2 ≤ d+s ∧ d+s ≤ 9 * (StackScan.scan A b xs).2 ∧
      r = (ReducedScan.scan A b xs).1 ∧ d+s ≤ 27 * (ReducedScan.scan A b xs).2 := by
  obtain ⟨r,s,t,he,hg⟩ := scans A b xs
  obtain ⟨y,d,hy,hv,hc,hp⟩ := hg [] 0
  obtain ⟨hr,_,hu⟩ := StackScan.simulate A b xs
  simp only [he, potential, CounterBits.value, Nat.zero_add] at hv hc hp hr hu
  rw [he, ← hv]
  exact ⟨r,s,y,d,hy,rfl,by omega,by dsimp; omega,by dsimp; omega,hr,by omega⟩

end FlatnessBits.MeterScan

namespace FlatnessBits.MeterLoop
open RationalGrid RoundingSearch
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def Compared (a b : ℕ) := a ≤ b ∧ b ≤ 9*a

theorem total (xs : List (Data n)) : (MeterScan.scan A b xs [] 0).isSome = true := by
  obtain ⟨_,_,_,_,h,_⟩ := MeterScan.grid A b xs
  rw [h]
  rfl

def stage (k : ℕ) : (Option (Data n) × ℕ) × ℕ :=
  let (xs, t) := ReducedGrid.table n k
  let ((r, s), _, d) := (MeterScan.scan A b xs [] 0).get (total A b xs)
  (r, t + (d+s))

theorem stage_spec (k : ℕ) :
    (stage A b k).1 = (StackLoop.stage A b k).1 ∧
    Compared (StackLoop.stage A b k).2 (stage A b k).2 := by
  obtain ⟨r,s,y,d,h,he,_,hl,hu,_⟩ := MeterScan.grid A b (ReducedGrid.table n k).1
  simp only [he] at hl hu
  simp only [stage, StackLoop.stage, h, he, Option.get_some, Compared]
  exact ⟨True.intro, by omega, by omega⟩
variable (hi : (interior (rational_matrix_polyhedron A b)).Nonempty)
    (hk : IsCompact (rational_matrix_polyhedron A b))

include hi hk in
theorem next {k : ℕ} (h : k ≤ level A b hi hk)
    (he : (stage A b k).1.1 = none) : k + 1 ≤ level A b hi hk :=
  StackLoop.next A b hi hk h (by rw [← (stage_spec A b k).1, he])

def loop (k : ℕ) (h : k ≤ level A b hi hk) : (Data n × ℕ) × ℕ :=
  match he : stage A b k with
  | ((some p, c), t) => ((p, c), t)
  | ((none, c), t) =>
    let z := loop (k+1) (next A b hi hk h (by rw [he]))
    ((z.1.1, c + z.1.2), t + z.2)
termination_by level A b hi hk - k
decreasing_by
  have := next A b hi hk h (by rw [he])
  omega

theorem simulate (k : ℕ) (h : k ≤ level A b hi hk) :
    (loop A b hi hk k h).1 = (StackLoop.loop A b hi hk k h).1 ∧
    Compared (StackLoop.loop A b hi hk k h).2 (loop A b hi hk k h).2 := by
  have hs := stage_spec A b k
  rw [loop, StackLoop.loop]
  split <;> rename_i he <;> split <;> rename_i hf <;> rw [he, hf] at hs
  · simpa using hs
  · simp at hs
  · simp at hs
  · obtain ⟨heq, lo, ub⟩ := hs
    have hc := congrArg Prod.snd heq
    have step := next A b hi hk h (by rw [he])
    obtain ⟨ih, hl, hu⟩ := simulate (k+1) step
    dsimp only at hc lo ub ⊢
    rw [ih]
    refine ⟨Prod.ext rfl (congrArg (fun j ↦ j + _) hc), Nat.add_le_add lo hl, ?_⟩
    rw [Nat.mul_add]
    exact Nat.add_le_add ub hu
termination_by level A b hi hk - k
decreasing_by omega

def search : Option (Data n × ℕ) × ℕ :=
  let g := ReducedDomain.gate A b
  if h : g.1 then
    let hd := (DomainTest.check_iff A b).mp (by simpa only [g, ReducedDomain.gate_spec] using h)
    let (v, t) := loop A b hd.1 hd.2 0 (Nat.zero_le _)
    (some v, g.2 + t)
  else (none, g.2)

theorem same :
    (search A b).1 = (StackLoop.search A b).1 ∧
    Compared (StackLoop.search A b).2 (search A b).2 := by
  simp only [search, StackLoop.search]
  split
  · rename_i h
    have hd := (DomainTest.check_iff A b).mp (by simpa only [ReducedDomain.gate_spec] using h)
    obtain ⟨he, hl, hu⟩ := simulate A b hd.1 hd.2 0 (Nat.zero_le _)
    exact ⟨congrArg some he, Nat.add_le_add_left hl _, by omega⟩
  · exact ⟨rfl, le_rfl, by omega⟩

end FlatnessBits.MeterLoop

namespace FlatnessBits.MeterRounding
open RationalGrid RoundingSearch FrameRounding Polynomial
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)

def search : Option (Data n × Data n × ℕ × ℕ) := do
  let ((B, u), (U, v), t) ← StackRounding.prepare A b
  let (ans, s) := MeterLoop.search U v
  let (p, c) ← ans
  return ((B, u), p, c, t + s)

def solve : Option (Bits × ℕ × ℕ) := do
  let ((B, u), (D, a), c, t) ← search A b
  let (W, r) ← StackInverse.run B
  let (y, s) ← StackBack.back B W u D a
  return (y, c, t+r+s)

def run (xs : Bits) : Option (Option (Bits × ℕ) × ℕ) := do
  let (a, u) ← CanonicalInput.decode xs
  let (ok, t) ← ReducedDomain.check a.A a.b
  if !ok then return (none, u+t)
  let (y, c, r) ← solve a.A a.b
  return (some (y, c), u+t+r)

theorem same_search {f p : Data n} {c t : ℕ}
    (h : StackRounding.search A b = some (f, p, c, t)) :
    ∃ s, search A b = some (f, p, c, s) ∧ t ≤ s ∧ s ≤ 9*t := by
  unfold StackRounding.search at h
  obtain ⟨⟨⟨B,u⟩,⟨U,v⟩,r⟩,hp,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨eq,lo,hi⟩ := MeterLoop.same U v
  simp only [search, hp, Option.bind_eq_bind, Option.bind_some, eq]
  simp only [Option.bind_eq_bind] at h
  obtain ⟨⟨q,k⟩,hq,h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  exact ⟨_, by rw [hq]; rfl, by omega, by omega⟩

theorem same_solve {y : Bits} {c t : ℕ}
    (h : StackRounding.solve A b = some (y, c, t)) :
    ∃ s, solve A b = some (y, c, s) ∧ t ≤ s ∧ s ≤ 9*t := by
  simp only [StackRounding.solve, Option.bind_eq_bind] at h
  obtain ⟨⟨⟨B,u⟩,⟨D,a⟩,j,l⟩,hs,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨W,r⟩,hw,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨ys,v⟩,hv,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s,he,lo,hi⟩ := same_search A b hs
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  exact ⟨s+r+v, by simp [solve,he,hw,hv], by omega, by omega⟩

theorem same {xs : Bits} {ans : Option (Bits × ℕ)} {t : ℕ}
    (h : StackRounding.run xs = some (ans, t)) :
    ∃ s, run xs = some (ans, s) ∧ t ≤ s ∧ s ≤ 9*t := by
  simp only [StackRounding.run, Option.bind_eq_bind] at h
  obtain ⟨⟨a, u⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨ok, l⟩, ho, h⟩ := Option.bind_eq_some_iff.mp h
  cases ok with
  | false =>
    simp only [Bool.not_false, if_true, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨u+l, by simp [run, ha, ho], le_rfl, by omega⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, if_false, Option.pure_def, Option.bind_some] at h
    obtain ⟨⟨y, c, r⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s, hs, lo, hi⟩ := same_solve a.A a.b hr
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨u+l+s, by simp [run, ha, ho, hs], by omega, by omega⟩

theorem textbook (d : ℕ) : ∃ (p : Polynomial ℕ) (k : ℕ), ∀ {r : ℕ}
    (U : Matrix (Fin r) (Fin d) ℚ) (v : Fin r → ℚ),
    ∃ ans t, run (system U v) = some (ans, t) ∧
      t + ans.elim 0 (fun z ↦ z.1.length) ≤ p.eval (rational_linear_system_encoding_size U v) ∧
      match ans with
      | none => ¬ ((interior (rational_matrix_polyhedron U v)).Nonempty ∧
          IsCompact (rational_matrix_polyhedron U v))
      | some (y, c) => Valid U v y ∧ c ≤ k := by
  obtain ⟨p, k, hp⟩ := StackRounding.textbook d
  refine ⟨9*p, k, ?_⟩
  intro r U v
  obtain ⟨ans, t, ht, hb, hs⟩ := hp U v
  obtain ⟨s, he, _, hi⟩ := same ht
  refine ⟨ans, s, he, ?_, hs⟩
  rw [eval_mul, eval_ofNat]
  omega

end FlatnessBits.MeterRounding

namespace FlatnessBits.MeterFull
open WireTraffic Polynomial StackFull

def first (xs : Bits) : Option ((Σ n, DescentResult.Result n) × ℕ) := do
  let (s,d) ← CanonicalInput.decode xs
  match s with
  | ⟨_,0,_,_⟩ => none
  | ⟨_,n+1,M,v⟩ =>
    let (.full,t) ← RowClassification.inspect M v xs | none
    let (y,_,r) ← MeterRounding.solve M v
    return (⟨n+1,state M v y⟩,d+(t+r))

def Ready (xs : Bits) := ∀ {n} {e : DescentResult.Result n} {d},
  first xs = some (⟨n,e⟩,d) → LiveSearch.Good e

def run (xs : Bits) (h : Ready xs) : Option (Bits × ℕ) :=
  match he : first xs with
  | none => none
  | some (⟨_,r⟩,t) => do
    let (a,u) ← LiveSearch.resume r (h he)
    let (ys,w) := WireWriter.witness a
    return (ys,t+u+w)

variable {k : ℕ} {e : DescentResult.Result k} {xs : Bits} {d t : ℕ}

theorem ready (old : StackDescent.run xs = some (⟨k,e⟩,d))
    (new : first xs = some (⟨k,e⟩,t)) : Ready xs := by
  intro n a s he
  cases new.symm.trans he
  exact StackSearch.ready old

theorem transfer (old : StackDescent.run xs = some (⟨k,e⟩,d))
    (new : first xs = some (⟨k,e⟩,t)) (lo : d ≤ t) :
    run xs (ready old new) = (StackSearch.run xs).map (fun v ↦ (v.1,v.2+(t-d))) := by
  rw [run, StackSearch.run]
  split
  · rename_i hn
    rw [new] at hn
    contradiction
  · rename_i n a s hn
    cases new.symm.trans hn
    split
    · rename_i hf
      rw [old] at hf
      contradiction
    · rename_i m b r hf
      cases old.symm.trans hf
      cases he : LiveSearch.resume e (StackSearch.ready old) with
      | none => simp
      | some z =>
        obtain ⟨a,u⟩ := z
        simp
        omega

theorem execution (n : ℕ) : ∃ (p : Polynomial ℕ) (K : ℕ),
    ∀ {m : ℕ} (M : Matrix (Fin m) (Fin (n + 1)) ℚ) (v : Fin m → ℚ),
    (interior (rational_matrix_polyhedron M v)).Nonempty →
    IsCompact (rational_matrix_polyhedron M v) →
    ∃ h : Ready (system M v), ∃ y c r f a u i l,
      MeterRounding.solve M v = some (y,c,r) ∧ FrameRounding.Valid M v y ∧ c ≤ K ∧
      first (system M v) = some (⟨n+1,state M v y⟩,f) ∧
      History (state M v y) a u i l ∧ l.length ≤ i+1 ∧ i ≤ FrontierWeight.weight (n+1) ∧
      TapeEnd.valid M v a ∧
      run (system M v) h = some (TapeReplay.encode a,f+u+(WireWriter.witness a).2) ∧
      2*y.length+4+6*((n+1)*(n+1)+(n+1)) ≤ r ∧
      6*volume l+17*l.length+LiveSearch.charge (state M v y) ≤ u ∧
      f+u+(WireWriter.witness a).2+(TapeReplay.encode a).length ≤
        p.eval (rational_linear_system_encoding_size M v) := by
  obtain ⟨p,K,hp⟩ := StackFull.execution n
  refine ⟨9*p,K,?_⟩
  intro m M v hi hk
  obtain ⟨y,d,t,c,r,a,u,i,l,hd,ht,hr,hv,hc,hx,hl,hn,hj,ha,hs,hw,hu,hb⟩ := hp M v hi hk
  obtain ⟨s,he,lo,up⟩ := MeterRounding.same_solve M v hr
  have h : first (system M v) = some (⟨n+1,state M v y⟩,d+(t+s)) := by
    unfold first
    refine Option.bind_eq_some_iff.mpr ⟨(⟨m,n+1,M,v⟩,d),hd,?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨(.full,t),ht,?_⟩
    exact Option.bind_eq_some_iff.mpr ⟨(y,c,s),he,rfl⟩
  refine ⟨ready hx h,y,c,s,d+(t+s),a,u,i,l,he,hv,hc,h,hl,hn,hj,ha,?_,hw.trans lo,hu,?_⟩
  · rw [transfer hx h (Nat.add_le_add_left (Nat.add_le_add_left lo t) d),hs,Option.map_some]
    congr 2
    omega
  · rw [eval_mul, eval_ofNat]
    omega

end FlatnessBits.MeterFull
