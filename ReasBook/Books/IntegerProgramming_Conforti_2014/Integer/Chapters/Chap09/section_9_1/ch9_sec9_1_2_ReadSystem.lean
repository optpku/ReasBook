/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ReadDigits

/-! Feed the unused stack of each digit reader directly to its successor.
The subtotal includes instruction execution on the input words. Host
reconstruction of numbers and the final canonicality check are separate. -/
namespace FlatnessBits.ReadSystem
open SystemReader
abbrev Parser (α : Type) := Bits → Option (α × Bits × ℕ)

def fraction : Parser ℚ := fun xs ↦ do
  let (i,ys,t) ← ReadDigits.int xs
  let (d,zs,u) ← ReadDigits.nat ys
  if d = 0 then none else some ((i : ℚ) / d,zs,t+u)

def many {α : Type} (get : Parser α) : (n : ℕ) → Parser (Fin n → α)
  | 0 => fun xs ↦ some (Fin.elim0,xs,0)
  | n+1 => fun xs ↦ do
    let (v,ys,t) ← get xs
    let (vs,zs,u) ← many get n ys
    return (Fin.cons v vs,zs,t+u)

def Reads {α : Type} (get : Parser α) (put : α → Bits) : Prop :=
  ∀ a tail, ∃ t, get (put a ++ tail) = some (a,tail,t) ∧ t ≤ 2*(put a).length

theorem fraction_spec : Reads fraction rational := by
  intro q tail
  refine ⟨(3*q.num.natAbs.size+4)+(3*q.den.size+2),?_,?_⟩
  · simp only [fraction,rational,List.append_assoc,ReadDigits.int_spec,Option.bind_eq_bind,
      Option.bind_some,ReadDigits.nat_spec,if_neg q.den_ne_zero,Rat.num_div_den]
  · simp only [rational,integer,List.length_append,List.length_cons,natural_length]
    omega

theorem many_spec {α : Type} {get : Parser α} {put : α → Bits} (h : Reads get put)
    (n : ℕ) : Reads (many get n) (fun v ↦ (List.ofFn v).flatMap put) := by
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
      rw [List.ofFn_succ,List.flatMap_cons,List.length_append,Nat.mul_add]
      exact Nat.add_le_add ht' hu'

def parse : Parser Input := fun xs ↦ do
  let (m,s,t) ← ReadDigits.nat xs
  let (n,y,u) ← ReadDigits.nat s
  let (rows,z,v) ← many (many fraction n) m y
  let (b,last,w) ← many fraction m z
  return (⟨m,n,Matrix.of rows,b⟩,last,t+u+v+w)

theorem parse_spec : Reads parse Input.encode := by
  rintro ⟨m,n,A,b⟩ tail
  have hv (k : ℕ) : Reads (many fraction k) (@rationals k) := many_spec fraction_spec k
  obtain ⟨t,ht,ht'⟩ := many_spec (hv n) m (fun i ↦ A i) (rationals b ++ tail)
  obtain ⟨u,hu,hu'⟩ := hv m b tail
  dsimp only at ht ht'
  refine ⟨3*m.size+2+(3*n.size+2)+t+u,?_,?_⟩
  · simp only [Input.encode,system,List.append_assoc,parse,ReadDigits.nat_spec,
      Option.bind_eq_bind,Option.bind_some,ht,hu]
    rfl
  · simp only [Input.encode,system,List.length_append,natural_length]
    omega

def decode (xs : Bits) : Option (Input × ℕ) := do
  let (s,_,t) ← parse xs
  if s.encode = xs then some (s,t) else none

theorem encoded (s : Input) :
    ∃ t, decode s.encode = some (s,t) ∧ t ≤ 2*s.encode.length := by
  obtain ⟨t,ht,h⟩ := parse_spec s []
  rw [List.append_nil] at ht
  exact ⟨t,by simp [decode,ht],h⟩

theorem sound (xs : Bits) (s : Input) (t : ℕ) (h : decode xs = some (s, t)) :
    xs = s.encode ∧ t ≤ 2*xs.length := by
  have he : xs = s.encode := by
    cases hp : parse xs with
    | none => simp [decode,hp] at h
    | some y =>
      obtain ⟨a,ys,r⟩ := y
      by_cases ha : a.encode = xs
      · have : a = s := (show a = s ∧ r = t by simpa [decode,hp,ha] using h).1
        exact ha.symm.trans (congrArg Input.encode this)
      · simp [decode,hp,ha] at h
  subst xs
  obtain ⟨u,hu,hle⟩ := encoded s
  rw [h] at hu
  exact ⟨rfl,(Prod.mk.inj (Option.some.inj hu)).2.symm ▸ hle⟩

end FlatnessBits.ReadSystem
