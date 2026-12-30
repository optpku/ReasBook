/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PassImage

/-! Uniqueness of the output on the original self-delimiting matrix tape. -/
namespace FlatnessBits.PrintedOutput
open Binary Stream

theorem rational_prefix {a b : ℚ} {xs ys : Bits}
    (h : rational a ++ xs = rational b ++ ys) : a = b ∧ xs = ys := by
  simp only [rational, List.append_assoc] at h
  have hi := congrArg readInt h
  rw [readInt_integer, readInt_integer] at hi
  obtain ⟨hn, ht⟩ := Prod.mk.inj (Option.some.inj hi)
  have hd := congrArg readNat ht
  rw [readNat_natural, readNat_natural] at hd
  obtain ⟨hd, he⟩ := Prod.mk.inj (Option.some.inj hd)
  exact ⟨Rat.ext hn hd, he⟩

theorem fields_prefix {α : Type} (enc : α → Bits)
    (unique : ∀ {x y : α} {s t : Bits}, enc x ++ s = enc y ++ t → x = y ∧ s = t)
    {n : ℕ} {v w : Fin n → α} {s t : Bits}
    (h : (List.ofFn v).flatMap enc ++ s = (List.ofFn w).flatMap enc ++ t) :
    v = w ∧ s = t := by
  induction n with
  | zero => exact ⟨Subsingleton.elim _ _, by simpa using h⟩
  | succ n ih =>
    simp only [List.ofFn_succ, List.flatMap_cons, List.append_assoc] at h
    obtain ⟨h0, ht⟩ := unique h
    obtain ⟨hv, he⟩ := ih ht
    exact ⟨funext (fun i => Fin.cases h0 (fun j => congrFun hv j) i), he⟩

theorem row_prefix {n : ℕ} {a b : Fin n → ℚ} {s t : Bits}
    (h : rationals a ++ s = rationals b ++ t) : a = b ∧ s = t :=
  fields_prefix rational rational_prefix h

theorem matrix_prefix {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℚ} {s t : Bits}
    (h : data A ++ s = data B ++ t) : A = B ∧ s = t := by
  rw [data, data, List.append_assoc, List.append_assoc (natural m ++ natural n)
    ((List.ofFn (fun i => B i)).flatMap rationals)] at h
  have he := List.append_cancel_left h
  obtain ⟨hv, ht⟩ := fields_prefix rationals row_prefix he
  exact ⟨Matrix.ext fun i j => congrFun (congrFun hv i) j, ht⟩

theorem data_injective {m n : ℕ} : Function.Injective (@data m n) := by
  intro A B h
  exact (matrix_prefix (A := A) (B := B) (s := []) (t := []) (by simpa using h)).1

end FlatnessBits.PrintedOutput
