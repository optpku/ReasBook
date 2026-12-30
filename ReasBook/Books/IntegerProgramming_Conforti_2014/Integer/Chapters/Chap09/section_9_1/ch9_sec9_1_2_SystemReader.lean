/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_theorem_9_7.Algorithm

/-! Decode the variable-length binary input used by both stages of
Theorem 9.7. Canonical re-encoding rejects alternate, truncated or
trailing representations. -/
namespace FlatnessBits.SystemReader

abbrev Reader (α : Type) := Bits → Option (α × Bits)

def readQ : Reader ℚ := fun xs ↦ do
  let (i,ys) ← readInt xs
  let (d,zs) ← readNat ys
  if d = 0 then none else some ((i : ℚ) / d, zs)

theorem readQ_spec (q : ℚ) (tail : Bits) :
    readQ (rational q ++ tail) = some (q,tail) := by
  simp [readQ, rational, List.append_assoc, q.den_ne_zero, Rat.num_div_den]

def readMany {α : Type} (get : Reader α) : (n : ℕ) → Reader (Fin n → α)
  | 0 => fun xs ↦ some (Fin.elim0,xs)
  | n+1 => fun xs ↦ do
    let (v,ys) ← get xs
    let (vs,zs) ← readMany get n ys
    some (Fin.cons v vs,zs)

theorem readMany_spec {α : Type} (get : Reader α) (put : α → Bits)
    (h : ∀ a xs, get (put a ++ xs) = some (a, xs)) {n : ℕ} (v : Fin n → α) (tail : Bits) :
    readMany get n ((List.ofFn v).flatMap put ++ tail) = some (v,tail) := by
  induction n with
  | zero =>
    have e : (Fin.elim0 : Fin 0 → α) = v := Subsingleton.elim _ _
    simp [readMany, e]
  | succ n ih =>
    have e : Fin.cons (v 0) (fun i : Fin n ↦ v i.succ) = v := Fin.cons_self_tail v
    simp [List.ofFn_succ, List.append_assoc, readMany, h, ih, e]

theorem readRow_spec {n : ℕ} (v : Fin n → ℚ) (tail : Bits) :
    readMany readQ n (rationals v ++ tail) = some (v,tail) :=
  readMany_spec readQ rational readQ_spec v tail

structure Input where
  m : ℕ
  n : ℕ
  A : Matrix (Fin m) (Fin n) ℚ
  b : Fin m → ℚ

def Input.encode (s : Input) := system s.A s.b

def parse : Reader Input := fun xs ↦ do
  let (m,s) ← readNat xs
  let (n,t) ← readNat s
  let (rows,u) ← readMany (readMany readQ n) m t
  let (b,v) ← readMany readQ m u
  some (⟨m,n,Matrix.of rows,b⟩,v)

theorem parse_spec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (tail : Bits) :
    parse (system A b ++ tail) = some (⟨m,n,A,b⟩,tail) := by
  have hm := readMany_spec (readMany readQ n) rationals readRow_spec
    (fun i ↦ A i) (rationals b ++ tail)
  simp [parse, system, List.append_assoc, hm, readRow_spec]
  rfl

def decode (xs : Bits) : Option Input := do
  let (s,_) ← parse xs
  if s.encode = xs then some s else none

theorem decode_encode (s : Input) : decode s.encode = some s := by
  have h : parse s.encode = some (s,[]) := by simpa [Input.encode] using parse_spec s.A s.b []
  simp [decode, h]

theorem decode_iff (xs : Bits) (s : Input) : decode xs = some s ↔ xs = s.encode := by
  refine ⟨?_,fun h ↦ h.symm ▸ decode_encode s⟩
  intro h
  cases he : parse xs with
  | none => simp [decode,he] at h
  | some p =>
    rcases p with ⟨t,tail⟩
    by_cases h' : t.encode = xs
    · have e : t = s := by simpa [decode,he,h'] using h
      exact e ▸ h'.symm
    · simp [decode,he,h'] at h

theorem encode_injective : Function.Injective Input.encode := by
  intro x y h
  exact Option.some.inj (by simpa only [decode_encode] using congrArg decode h)

end FlatnessBits.SystemReader
