/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MarkerRows
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UnaryRows
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_QueueDimension

namespace FlatnessBits.MarkerHeader
open MarkerRows SystemReader

def parse (k : ℕ) : ReadSystem.Parser FieldSystem.Payload := fun xs ↦ do
  let (h,ys,t) ← Cursor.payload xs
  let (w,zs,u) ← Cursor.payload ys
  let (d,v) ← QueueDimension.decode k w
  let (ms,c) ← IndexedCode.evalCode UnaryRows.code h (15*xs.length+5)
  let (r,tail,j) ← walk d ms zs
  return (⟨r.m,d,r.entries,r.rhs⟩,tail,t+u+v+c+j)

theorem field (a : ℕ) (tail : Bits) :
    Cursor.payload (natural a ++ tail) = some (a.bits,tail,3*a.size+2) := by
  rw [Cursor.same,FramePair.natural_frame,QueueUnpack.raw,Nat.size_eq_bits_len]

def expand (m : ℕ) :=
  ((IndexedCode.evalCode UnaryRows.code m.bits (15*m+5)).map Prod.snd).getD 0

theorem expand_spec (m : ℕ) {l : ℕ} (hl : m ≤ l) :
    IndexedCode.evalCode UnaryRows.code m.bits (15*l+5) = some (markers m,expand m) ∧
      expand m ≤ 15*m+5 := by
  obtain ⟨t,he,ht⟩ := UnaryRows.linear m
  have h : expand m = t := by
    rw [expand,IndexedCode.exact_run,run_mono he ht]
    rfl
  rw [h,IndexedCode.exact_run]
  exact ⟨run_mono he (by omega),ht⟩

def overhead (s : Input) := 3*s.n.size+3+expand s.m+3*(s.m+1)

theorem parse_spec (s : Input) (k : ℕ) (hk : s.n ≤ k) (tail : Bits) :
    parse k (s.encode ++ tail) = some (FieldSystem.payload s,tail,
      FieldSystem.ticks s+overhead s) := by
  obtain ⟨m,n,A,b⟩ := s
  have h : m ≤ (system A b ++ tail).length := by rw [List.length_append,system_length]; omega
  have he := (expand_spec m h).1
  have hd := QueueDimension.reads (n := n) hk
  rw [Nat.size_eq_bits_len] at hd
  simp only [Input.encode,system,List.append_assoc] at he ⊢
  simp only [parse,field,Option.bind_eq_bind,Option.bind_some,hd,he]
  have hw := walk_spec (fun i ↦ A i) b tail
  unfold matrix at hw
  rw [hw]
  simp only [Option.bind_some,Option.pure_def,fields,FieldSystem.payload,
    FieldSystem.ticks,overhead,ticks]
  simp only [Option.some.injEq,Prod.mk.injEq,true_and]
  omega

theorem overhead_bound (s : Input) : overhead s ≤ 18*s.encode.length+11 := by
  have h := (expand_spec s.m le_rfl).2
  rw [overhead,Input.encode,system_length]
  omega

theorem linear (s : Input) : FieldSystem.ticks s+overhead s ≤ 32*s.encode.length+11 := by
  have := overhead_bound s
  have := FieldSystem.linear s
  omega

end FlatnessBits.MarkerHeader

namespace FlatnessBits.MarkerHeader
open SystemReader
def Encoded (k : ℕ) (xs : Bits) : Prop := ∃ s : Input, xs = s.encode ∧ s.n ≤ k

def result (k : ℕ) (xs : Bits) (h : Encoded k xs) := (parse k xs).get (by
  obtain ⟨s,rfl,hk⟩ := h
  have e := parse_spec s k hk []
  rw [List.append_nil] at e
  rw [e]; rfl)

def cost (s : Input) := FieldSystem.ticks s + overhead s

theorem result_spec (s : Input) (k : ℕ) (hk : s.n ≤ k) (h : Encoded k s.encode) :
    result k s.encode h = (FieldSystem.payload s,[],cost s) := by
  have e := parse_spec s k hk []
  rw [List.append_nil] at e
  exact Option.get_of_eq_some _ e

def decode (k : ℕ) (xs : Bits) (h : Encoded k xs) : Input × ℕ :=
  let z := result k xs h
  (FieldSystem.pack z.1 (by
    obtain ⟨s,rfl,hk⟩ := h
    simp only [z,result_spec s k hk]
    exact FieldSystem.valid s),z.2.2)

theorem decoded (s : Input) (k : ℕ) (hk : s.n ≤ k) :
    decode k s.encode ⟨s,rfl,hk⟩ = (s,cost s) := by
  have e := result_spec s k hk ⟨s,rfl,hk⟩
  have he : ∀ v : FieldSystem.Payload × Bits × ℕ, v = (FieldSystem.payload s,[],cost s) →
      ∀ h : FieldSystem.Valid v.1, (FieldSystem.pack v.1 h,v.2.2) = (s,cost s) := by
    intro v hv
    subst v
    intro h
    exact Prod.ext (FieldSystem.packed s h) rfl
  exact he _ e (by rw [e]; exact FieldSystem.valid s)

end FlatnessBits.MarkerHeader
