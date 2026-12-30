/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SignedTape

/-! The first pop dispatches via the next PC. A pop and a halt test
the end of the last word. Raw words are converted only by the typed view. -/
namespace FlatnessBits.TagReader
open SignedTape ReadSystem
abbrev Raw (n : ℕ) := Bool × (Fin n → Word)

def tag (xs : Bits) : Option (Bool × Bits × ℕ) := do
  let s ← advance { left := xs } (.pop false 0 1 2)
  match s.pc with
  | 1 => some (false,s.left,1)
  | 2 => some (true,s.left,1)
  | _ => none

theorem tag_cons (b : Bool) (xs : Bits) : tag (b::xs) = some (b,xs,1) := by
  cases b <;> rfl

def finish (xs : Bits) : Option ℕ :=
  (ReadDigits.trace [.pop false 1 2 2,.halt] 2 ⟨0,xs,[],[]⟩).map fun x ↦ x.2.2

theorem end_test (xs : Bits) : finish xs = if xs = [] then some 2 else none := by
  cases xs with
  | nil => rfl
  | cons b xs => cases b <;> rfl

def read (n : ℕ) (xs : Bits) : Option (Raw n × ℕ) := do
  let (b,ys,u) ← tag xs
  let (ws,zs,t) ← many take n ys
  let v ← finish zs
  return ((b,ws),u+t+v)

theorem exact {n : ℕ} (xs : Bits) (a : Raw n) (t : ℕ) :
    read n xs = some (a,t) ↔ xs = a.1 :: tape a.2 ∧ t = 3 + charge a.2 := by
  constructor
  · intro h
    cases xs with
    | nil => contradiction
    | cons b ys =>
      simp only [read,tag_cons,Option.bind_eq_bind,Option.bind_some] at h
      obtain ⟨⟨ws,zs,i⟩,hw,h⟩ := Option.bind_eq_some_iff.mp h
      rw [end_test] at h
      split at h
      · rename_i he
        change zs = [] at he
        subst zs
        obtain ⟨rfl,rfl⟩ := (many_iff _ _ _ _).mp hw
        simp only [Option.bind_some,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        simp only [List.append_nil, true_and]
        omega
      · contradiction
  · rintro ⟨rfl,rfl⟩
    have ht := (many_iff _ a.2 [] _).mpr ⟨(List.append_nil _).symm,rfl⟩
    simp only [read,tag_cons,Option.bind_eq_bind,Option.bind_some,ht,
      end_test,if_true,Option.pure_def]
    rw [show 1+charge a.2+2 = 3+charge a.2 by omega]

theorem ticks {n : ℕ} {xs : Bits} {a : Raw n} {t : ℕ}
    (h : read n xs = some (a,t)) : 2*t = 3*xs.length + 2*n + 3 := by
  obtain ⟨rfl,rfl⟩ := (exact _ _ _).mp h
  rw [List.length_cons]
  have := SignedTape.size a.2
  omega

def view {n : ℕ} (a : Raw n) : Sum (Fin n → ℤ) (Fin n → ℤ) :=
  if a.1 then .inr (value ∘ a.2) else .inl (value ∘ a.2)

def interpret (n : ℕ) (xs : Bits) :=
  (read n xs).map fun x ↦ (view x.1,x.2)

theorem same : interpret = CertificateReader.read := by
  funext n xs
  cases xs with
  | nil => rfl
  | cons b ys =>
    simp only [interpret,read,tag_cons,CertificateReader.read,CertificateReader.header_spec,
      Option.bind_eq_bind,Option.bind_some,← DirectPath.int_eq,← many_value]
    rcases many take n ys with _ | ⟨ws,zs,t⟩
    · rfl
    cases zs with
    | nil =>
      simp [end_test,view,Nat.add_comm,Nat.add_left_comm]
    | cons z zs => simp [end_test]

theorem measured {n : ℕ} {xs : Bits} {t : ℕ}
    {a : Sum (Fin n → ℤ) (Fin n → ℤ)} (h : interpret n xs = some (a,t)) :
    2*t = 3*xs.length + 2*n + 3 := by
  obtain ⟨⟨w,i⟩,hw,he⟩ := Option.map_eq_some_iff.mp h
  cases he
  exact ticks hw

theorem canonical {n : ℕ} (a : Sum (Fin n → ℤ) (Fin n → ℤ)) :
    interpret n (encodeAnswer a) = some (a,(3*(encodeAnswer a).length+2*n+3)/2) := by
  obtain ⟨_,hc⟩ := CertificateReader.certified
  obtain ⟨t,ht,_⟩ := hc a
  rw [← same] at ht
  have hm := measured ht
  rw [ht,← hm,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

end FlatnessBits.TagReader
