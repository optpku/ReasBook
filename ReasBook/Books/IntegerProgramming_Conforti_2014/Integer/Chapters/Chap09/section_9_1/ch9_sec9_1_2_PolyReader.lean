/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReadSystem

/-! Lift a polynomial bound for reading one rational to the calls used to
parse a system. Weight a row by its actual length, including zero for an
empty row. Canonical re-encoding and host sequencing are outside this count. -/
namespace FlatnessBits.PolyReader
open SystemReader Polynomial
open ReadSystem (Parser many)

def parse (get : Parser ℚ) : Parser Input := fun xs ↦ do
  let (m,s,t) ← ReadDigits.nat xs
  let (n,y,u) ← ReadDigits.nat s
  let (rows,z,v) ← many (many get n) m y
  let (b,last,w) ← many get m z
  return (⟨m,n,Matrix.of rows,b⟩,last,t+u+v+w)

def decode (get : Parser ℚ) (xs : Bits) : Option (Input × ℕ) := do
  let (s,_,t) ← parse get xs
  if s.encode = xs then some (s, t) else none

def Reads {α : Type} (get : Parser α) (put : α → Bits) (p : Polynomial ℕ) : Prop :=
  ∀ a tail, ∃ t, get (put a ++ tail) = some (a,tail,t) ∧
    t ≤ (put a).length * p.eval (put a).length

private theorem combine (p : Polynomial ℕ) (a b : ℕ) :
    a * p.eval a + b * p.eval b ≤ (a+b) * p.eval (a+b) := by
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left a (evalMono p (Nat.le_add_right _ _)))
    (Nat.mul_le_mul_left b (evalMono p (Nat.le_add_left _ _)))

theorem many_spec {α : Type} {get : Parser α} {put : α → Bits} {p : Polynomial ℕ}
    (h : Reads get put p) (n : ℕ) : Reads (many get n) (fun v ↦ (List.ofFn v).flatMap put) p := by
  intro v tail
  induction n generalizing tail with
  | zero =>
    have e : (Fin.elim0 : Fin 0 → α) = v := Subsingleton.elim _ _
    refine ⟨0,?_,Nat.zero_le _⟩
    simp [many,e]
  | succ n ih =>
    let w := fun i : Fin n ↦ v i.succ
    obtain ⟨t,ht,ht'⟩ := h (v 0) ((List.ofFn w).flatMap put ++ tail)
    obtain ⟨u,hu,hu'⟩ := ih w tail
    dsimp only at hu hu'
    have e : Fin.cons (v 0) w = v := Fin.cons_self_tail v
    refine ⟨t+u,?_,?_⟩
    · dsimp only
      rw [List.ofFn_succ,List.flatMap_cons,List.append_assoc,many]
      change ((get (put (v 0) ++ ((List.ofFn w).flatMap put ++ tail))).bind _) = _
      rw [ht]
      simp only [Option.bind_eq_bind,Option.bind_some,hu,e]
      rfl
    · dsimp only
      rw [List.ofFn_succ,List.flatMap_cons,List.length_append]
      exact (Nat.add_le_add ht' hu').trans (combine p _ _)

theorem parse_spec (get : Parser ℚ) (p : Polynomial ℕ)
    (h : ∀ q tail, ∃ t, get (rational q ++ tail) = some (q, tail, t) ∧
      t ≤ p.eval (rational q).length) (s : Input) (tail : Bits) :
    ∃ t, parse get (s.encode ++ tail) = some (s,tail,t) ∧
      t ≤ (2 * X + X * p).eval s.encode.length := by
  obtain ⟨m,n,A,b⟩ := s
  have hq : Reads get rational p := by
    intro q ys
    obtain ⟨t,ht,hb⟩ := h q ys
    exact ⟨t,ht,hb.trans (Nat.le_mul_of_pos_left _ (by rw [rational_length]; omega))⟩
  have hv (k : ℕ) : Reads (many get k) (@rationals k) p := many_spec hq k
  obtain ⟨t,ht,ht'⟩ := many_spec (hv n) m (fun i ↦ A i) (rationals b ++ tail)
  obtain ⟨u,hu,hu'⟩ := hv m b tail
  dsimp only at ht ht'
  refine ⟨3*m.size+2+(3*n.size+2)+t+u,?_,?_⟩
  · simp only [Input.encode,system,List.append_assoc,parse,ReadDigits.nat_spec,
      Option.bind_eq_bind,Option.bind_some,ht,hu]
    rfl
  · simp only [Input.encode,system,List.length_append,natural_length,eval_add,eval_mul,
      eval_X,eval_ofNat]
    rw [Nat.add_assoc _ t u]
    refine Nat.add_le_add (by omega) (((Nat.add_le_add ht' hu').trans (combine p _ _)).trans ?_)
    exact Nat.mul_le_mul (by omega) (evalMono p (by omega))

theorem encoded (get : Parser ℚ) (p : Polynomial ℕ)
    (h : ∀ q tail, ∃ t, get (rational q ++ tail) = some (q, tail, t) ∧
      t ≤ p.eval (rational q).length) :
    ∃ f : Polynomial ℕ, ∀ s : Input, ∃ t, decode get s.encode = some (s, t) ∧
      t ≤ f.eval s.encode.length := by
  refine ⟨2 * X + X * p,fun s ↦ ?_⟩
  obtain ⟨t,ht,hb⟩ := parse_spec get p h s []
  rw [List.append_nil] at ht
  exact ⟨t,by simp [decode,ht],hb⟩

theorem sound (get : Parser ℚ) (xs : Bits) (s : Input) (t : ℕ)
    (h : decode get xs = some (s, t)) : xs = s.encode := by
  cases hp : parse get xs with
  | none => simp [decode,hp] at h
  | some y =>
    obtain ⟨a,ys,r⟩ := y
    by_cases ha : a.encode = xs
    · have : a = s := (show a = s ∧ r = t by simpa [decode,hp,ha] using h).1
      exact ha.symm.trans (congrArg Input.encode this)
    · simp [decode,hp,ha] at h

end FlatnessBits.PolyReader
