/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SystemReader

/-! Bit-machine parsing of one self-delimiting integer. The machine emits
the payload and stops at the delimiter. The host fold and fuel computation
are separate from its instruction count. -/
namespace FlatnessBits.ReadDigits

def trace (p : Program) : ℕ → Config → Option (Bits × Bits × ℕ)
  | 0, _ => none
  | f+1, s => do
    let i ← p[s.pc]?
    match advance s i with
    | none => some (s.written.reverse, s.left, 1)
    | some t =>
      let (out,xs,c) ← trace p f t
      return (out,xs,c+1)

theorem projection (p : Program) (f : ℕ) (s : Config) :
    (trace p f s).map (fun r ↦ (r.1,r.2.2)) = execute p f s := by
  induction f generalizing s with
  | zero => rfl
  | succ f ih =>
    cases hi : p[s.pc]? with
    | none => simp [trace,execute,hi]
    | some i =>
      cases ha : advance s i with
      | none => simp [trace,execute,hi,ha]
      | some t =>
        cases ht : trace p f t <;> simp [trace,execute,hi,ha,← ih t,ht]

/-- Entry 0 reads an integer and entry 3 a natural. An empty stack before
the delimiter goes to position 8, outside the program. -/
def code : Program :=
  [.pop false 8 1 2, .emit false 3, .emit true 3, .pop false 8 7 4,
    .pop false 8 5 6, .emit false 3, .emit true 3, .halt]

private def tick (r : Option (Bits × Bits × ℕ)) := do
  let (a,b,c) ← r
  return (a,b,c+1)

private theorem digits (k : ℕ) (xs acc : Bits) (f : ℕ) (hf : 3 * k.size + 2 ≤ f) :
    trace code f ⟨3,natural k ++ xs,[],acc⟩ =
      some (acc.reverse ++ k.bits,xs,3*k.size+2) := by
  induction k using Nat.binaryRec' generalizing f acc with
  | zero =>
    rw [Nat.size_zero] at hf
    obtain ⟨g,hg⟩ : ∃ g, f = g + 2 := ⟨f-2,by omega⟩
    rw [hg, show (0 : ℕ).bits = [] from rfl, List.append_nil, Nat.size_zero]
    rfl
  | bit b k h ih =>
    have hs : (Nat.bit b k).size = k.size + 1 := by
      rw [← Nat.size_eq_bits_len, Nat.bits_append_bit k b h, List.length_cons,
        Nat.size_eq_bits_len]
    have hn : natural (Nat.bit b k) = true :: b :: natural k := by
      simp [natural, Nat.bits_append_bit k b h]
    rw [hs] at hf
    obtain ⟨g,hg⟩ : ∃ g, f = g + 3 := ⟨f-3,by omega⟩
    have he : trace code (g+3) ⟨3,true :: b :: (natural k ++ xs),[],acc⟩ =
        tick (tick (tick (trace code g ⟨3,natural k ++ xs,[],b :: acc⟩))) := by
      cases b <;> rfl
    rw [hg, hn, List.cons_append, List.cons_append, he, ih (b :: acc) g (by omega),
      List.reverse_cons, List.append_assoc, List.singleton_append, Nat.bits_append_bit k b h,
      hs, show 3*(k.size+1)+2 = 3*k.size+2+3 by omega]
    rfl

def nat (xs : Bits) : Option (ℕ × Bits × ℕ) := do
  let (ds,ys,t) ← trace code (2*xs.length) ⟨3,xs,[],[]⟩
  return (ds.foldr Nat.bit 0,ys,t)

def int (xs : Bits) : Option (ℤ × Bits × ℕ) := do
  let (s :: ds,ys,t) ← trace code (2*xs.length) ⟨0,xs,[],[]⟩ | none
  let k := (ds.foldr Nat.bit 0 : ℕ)
  return ((if s then -(k : ℤ) else k),ys,t)

private theorem fold (k : ℕ) : k.bits.foldr Nat.bit 0 = k := by
  induction k using Nat.binaryRec' with
  | zero => rfl
  | bit b k h ih => rw [Nat.bits_append_bit k b h,List.foldr_cons,ih]

theorem nat_spec (k : ℕ) (xs : Bits) :
    nat (natural k ++ xs) = some (k,xs,3*k.size+2) := by
  unfold nat
  rw [digits k xs [] _ (by rw [List.length_append,natural_length]; omega)]
  simp [fold]

theorem int_spec (z : ℤ) (xs : Bits) :
    int (integer z ++ xs) = some (z,xs,3*z.natAbs.size+4) := by
  let g := 2*(natural z.natAbs ++ xs).length
  have hg : 3*z.natAbs.size+2 ≤ g := by unfold g; rw [List.length_append,natural_length]; omega
  have he (s : Bool) : trace code (g+2) ⟨0,s :: (natural z.natAbs ++ xs),[],[]⟩ =
      tick (tick (trace code g ⟨3,natural z.natAbs ++ xs,[],[s]⟩)) := by cases s <;> rfl
  unfold int integer
  rw [List.cons_append, List.length_cons, Nat.mul_succ, he, digits _ _ _ _ hg]
  by_cases hz : z < 0
  · simp [tick, fold, hz, abs_of_neg hz]
  · simp [tick, fold, hz, abs_of_nonneg (le_of_not_gt hz)]

end FlatnessBits.ReadDigits
