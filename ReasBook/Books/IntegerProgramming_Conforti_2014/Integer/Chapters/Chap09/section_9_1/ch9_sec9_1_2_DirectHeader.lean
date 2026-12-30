/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DirectBody
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MarkerPrefix

namespace FlatnessBits.DirectHeader
open MarkerRows SystemReader
variable {k : ℕ}

def dimension (k : ℕ) (xs : Bits) : Option (ℕ × ℕ) := do
  let (pc,_,t) ← QueueDimension.control (QueueDimension.code k) (3*k.size+3) ⟨0,xs,[],[]⟩
  return (pc-(4+k),t)

theorem dimension_spec {n : ℕ} (h : n ≤ k) :
    dimension k n.bits = some (n,3*n.size+3) := by
  have hn := Nat.size_le_size h
  have hw := QueueDimension.select h (3*k.size-3*n.size)
  rw [Nat.size_eq_bits_len,show 3*k.size-3*n.size+(3*n.size+3) = 3*k.size+3 by omega] at hw
  simp only [dimension,hw,Option.bind_eq_bind,Option.bind_some,Nat.add_sub_cancel_left,
    Option.pure_def]

def header (k : ℕ) (xs : Bits) : Option (Bits × ℕ × Bits × ℕ) := do
  let (rows,ys,t) ← Cursor.payload xs
  let (cols,zs,u) ← Cursor.payload ys
  let (d,v) ← dimension k cols
  return (rows,d,zs,t+u+v)

def body (s : Input) (tail : Bits) :=
  matrix (fun i ↦ s.A i) ++ (rationals s.b ++ tail)
def front (s : Input) := 3*s.m.size+2+(3*s.n.size+2)+(3*s.n.size+3)

theorem header_spec (s : Input) (tail : Bits) (hk : s.n ≤ k) :
    header k (s.encode ++ tail) = some (s.m.bits,s.n,body s tail,front s) := by
  simp only [header,Input.encode,system,List.append_assoc,MarkerHeader.field,
    Option.bind_eq_bind,Option.bind_some,dimension_spec hk,Option.pure_def]
  rfl

def take (k : ℕ) (xs : Bits) (h : MarkerPrefix.Starts k xs) := (header k xs).get (by
  obtain ⟨s,tail,rfl,hk⟩ := h
  rw [header_spec s tail hk];rfl)

theorem taken (s : Input) (tail : Bits) (hk : s.n ≤ k) (h : MarkerPrefix.Starts k (s.encode ++ tail)) :
    take k (s.encode ++ tail) h = (s.m.bits,s.n,body s tail,front s) :=
  Option.get_of_eq_some _ (header_spec s tail hk)

theorem halts {xs : Bits} (h : MarkerPrefix.Starts k xs) :
    TotalRun.Halts UnaryRows.code (take k xs h).1 := by
  obtain ⟨s,tail,rfl,hk⟩ := h
  rw [taken s tail hk]
  obtain ⟨t,ht,_⟩ := UnaryRows.linear s.m
  exact ⟨_,_,_,ht⟩

def expand (k : ℕ) (xs : Bits) (h : MarkerPrefix.Starts k xs) :=
  TotalRun.run UnaryRows.code (take k xs h).1 (halts h)

theorem expanded (s : Input) (tail : Bits) (hk : s.n ≤ k)
    (h : MarkerPrefix.Starts k (s.encode ++ tail)) :
    expand k (s.encode ++ tail) h = (markers s.m,MarkerHeader.expand s.m) := by
  have he := (MarkerHeader.expand_spec s.m le_rfl).1
  rw [IndexedCode.exact_run] at he
  apply TotalRun.agrees (f := 15*s.m+5)
  rw [taken s tail hk]
  exact he

theorem legal {xs : Bits} (h : MarkerPrefix.Starts k xs) :
    let v := take k xs h
    DirectBody.Starts v.2.1 (expand k xs h).1 v.2.2.1 := by
  obtain ⟨s,tail,rfl,hk⟩ := h
  simp only [taken s tail hk,expanded s tail hk]
  exact ⟨s.m,fun i ↦ s.A i,s.b,tail,rfl,rfl⟩

def assemble (v : Bits × ℕ × Bits × ℕ) (a : Bits × ℕ)
    (h : DirectBody.Starts v.2.1 a.1 v.2.2.1) : FieldSystem.Payload × Bits × ℕ :=
  let z := (DirectBody.consume v.2.1 a.1 v.2.2.1 h).val
  (⟨z.1.m,v.2.1,z.1.entries,z.1.rhs⟩,z.2.1,v.2.2.2+a.2+z.2.2)

def result (k : ℕ) (xs : Bits) (h : MarkerPrefix.Starts k xs) : FieldSystem.Payload × Bits × ℕ :=
  let v := take k xs h
  let a := TotalRun.run UnaryRows.code v.1 (halts h)
  assemble v a (legal h)

theorem result_eq (k : ℕ) (xs : Bits) (h : MarkerPrefix.Starts k xs) :
    result k xs h = assemble (take k xs h) (expand k xs h) (legal h) := rfl

theorem result_spec (s : Input) (tail : Bits) (hk : s.n ≤ k)
    (h : MarkerPrefix.Starts k (s.encode ++ tail)) :
    result k (s.encode ++ tail) h = (FieldSystem.payload s,tail,MarkerHeader.cost s) := by
  simp only [result_eq,taken s tail hk,expanded s tail hk,body]
  simp only [assemble]
  rw [DirectBody.exact (fun i ↦ s.A i) s.b tail]
  simp only [FieldSystem.payload,fields,Prod.mk.injEq,true_and,front,ticks,
    MarkerHeader.cost,FieldSystem.ticks,MarkerHeader.overhead]
  omega

theorem same (k : ℕ) (xs : Bits) (h : MarkerPrefix.Starts k xs) :
    result k xs h = MarkerPrefix.result k xs h := by
  obtain ⟨s,tail,rfl,hk⟩ := h
  rw [result_spec s tail hk,MarkerPrefix.result_spec s tail hk]

def decode (k : ℕ) (xs : Bits) (h : MarkerPrefix.Starts k xs) : Input × Bits × ℕ :=
  let z := result k xs h
  (FieldSystem.pack z.1 (by
    obtain ⟨s,tail,rfl,hd⟩ := h
    simp only [z,result_spec s tail hd]
    exact FieldSystem.valid s),z.2)

theorem decode_eq : decode = MarkerPrefix.decode := by
  funext k xs h
  obtain ⟨s,tail,rfl,hd⟩ := h
  rw [MarkerPrefix.decoded s tail hd]
  have e := result_spec s tail hd ⟨s,tail,rfl,hd⟩
  have he : ∀ v : FieldSystem.Payload × Bits × ℕ, v = (FieldSystem.payload s,tail,MarkerHeader.cost s) →
      ∀ hv : FieldSystem.Valid v.1, (FieldSystem.pack v.1 hv,v.2) = (s,tail,MarkerHeader.cost s) := by
    intro v hv
    subst v
    intro hh
    exact Prod.ext (FieldSystem.packed s hh) rfl
  exact he _ e (by rw [e]; exact FieldSystem.valid s)

theorem closed {xs : Bits} (h : MarkerHeader.Encoded k xs) : MarkerPrefix.Starts k xs := by
  obtain ⟨s,rfl,hd⟩ := h
  exact ⟨s,[],(List.append_nil _).symm,hd⟩

def systemInput (k : ℕ) (xs : Bits) (h : MarkerHeader.Encoded k xs) : Input × ℕ :=
  let z := decode k xs (closed h)
  (z.1,z.2.2)

theorem system_eq : systemInput = MarkerHeader.decode := by
  funext k xs h
  obtain ⟨s,rfl,hd⟩ := h
  have e : ∀ g : MarkerPrefix.Starts k s.encode,
      decode k s.encode g = (s,[],MarkerHeader.cost s) := by
    have t := fun g ↦ MarkerPrefix.decoded s [] hd g
    rw [List.append_nil] at t
    rw [decode_eq]
    exact t
  simp only [systemInput,e,MarkerHeader.decoded s k hd]

end FlatnessBits.DirectHeader

namespace FlatnessBits.DirectHeader
theorem decoded (s : SystemReader.Input) (k : ℕ) (hk : s.n ≤ k) :
    systemInput k s.encode ⟨s,rfl,hk⟩ = (s,MarkerHeader.cost s) := by
  rw [system_eq,MarkerHeader.decoded s k hk]
end FlatnessBits.DirectHeader
