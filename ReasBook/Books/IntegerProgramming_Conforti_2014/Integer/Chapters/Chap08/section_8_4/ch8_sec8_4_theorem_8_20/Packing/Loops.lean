/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Packing.Words

namespace CuttingStockProblem.Cells820.Packing
open BitRun FlatnessBits

variable {α β : Type}

def idsFrom (k : Key) : List α → Work (List Key)
  | [] => pure []
  | _::xs => do return k :: (← idsFrom (()::k) xs)

def ids (xs : List α) := idsFrom [] xs

lemma ids_eq (xs : List α) : (ids xs).out = List.ofFn fun i : Fin xs.length => key i.val := by
  have h (ys : List α) (k : ℕ) : (idsFrom (key k) ys).out =
      List.ofFn fun i : Fin ys.length => key (k+i.val) := by
    induction ys generalizing k with
    | nil => simp [idsFrom]
    | cons a ys ih =>
      rw [idsFrom,bind_out,pure_out,show ()::key k = key (k+1) by simp [key,List.replicate_succ],
        ih,List.ofFn_succ]
      simp [Nat.add_assoc,Nat.add_comm 1]
  simpa [ids,show key 0 = [] by rfl] using h xs 0

lemma ids_steps (xs : List α) : (ids xs).steps = 2*xs.length+1 := by
  unfold ids
  generalize ([] : Key) = k
  induction xs generalizing k with
  | nil => rfl
  | cons a xs ih => simp only [idsFrom,bind_steps,pure_steps,ih,List.length_cons]; omega

lemma key_length (n : ℕ) : (key n).length = n := List.length_replicate

lemma ids_mem {xs : List α} {k : Key} (hk : k ∈ (ids xs).out) : k.length < xs.length := by
  rw [ids_eq,List.mem_ofFn] at hk
  obtain ⟨i,rfl⟩ := hk
  rw [key_length]
  exact i.isLt

def sameKey : Key → Key → Work Bool
  | [],y => pure y.isEmpty
  | _::_,[] => pure false
  | _::xs,_::ys => do return (← sameKey xs ys)

lemma same_eq (i j : ℕ) : (sameKey (key i) (key j)).out = decide (i=j) := by
  induction i generalizing j <;> cases j <;> simp_all [key,List.replicate_succ,sameKey]

lemma same_steps (x y : Key) : (sameKey x y).steps ≤ 2*x.length+1 := by
  induction x generalizing y with
  | nil => simp [sameKey]
  | cons a x ih =>
    cases y with
    | nil => simp [sameKey]
    | cons b y => simp only [sameKey,bind_steps,pure_steps,List.length_cons]; have := ih y; omega

def fetch : Key → Vec → Work Word
  | [],ys => pure (ys.headD [])
  | _::xs,ys => do return (← fetch xs ys.tail)

lemma fetch_eq {n : ℕ} (f : Fin n → Word) (i : Fin n) :
    (fetch (key i.val) (List.ofFn f)).out = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [key,List.ofFn_succ,fetch]
    | succ i =>
      rw [List.ofFn_succ,Fin.val_succ,key,List.replicate_succ,fetch,bind_out,pure_out,List.tail_cons]
      exact ih (fun k => f k.succ) i

lemma fetch_steps (k : Key) (v : Vec) : (fetch k v).steps ≤ 2*k.length+1 := by
  induction k generalizing v with
  | nil => simp [fetch]
  | cons a k ih =>
    simp only [fetch,bind_steps,pure_steps,List.length_cons]; have := ih v.tail; omega

lemma visit_le (f : α → Work β) (xs : List α) (s : ℕ)
    (h : ∀ a ∈ xs, (f a).steps ≤ s) :
    (visit f xs).steps ≤ xs.length*(s+3)+1 := by
  induction xs with
  | nil => simp [visit]
  | cons a xs ih =>
    have := h a (by simp)
    have ht := ih fun b hb => h b (by simp [hb])
    simp only [visit,bind_steps,pure_steps,List.length_cons,Nat.succ_mul]; omega

lemma expand_le (f : α → Work (List β)) (xs : List α) (s n : ℕ)
    (h : ∀ a ∈ xs, (f a).steps ≤ s ∧ (f a).out.length ≤ n) :
    (expand f xs).steps ≤ xs.length*(s+2*n+3)+1 := by
  induction xs with
  | nil => simp [expand]
  | cons a xs ih =>
    obtain ⟨ha,hl⟩ := h a (by simp)
    have ht := ih fun b hb => h b (by simp [hb])
    simp only [expand,bind_steps,copy_steps,List.length_cons]; rw [Nat.succ_mul xs.length]; omega

lemma count_steps (xs : List α) : (count xs).steps ≤ xs.length*(2*xs.length+2)+1 := by
  induction xs with
  | nil => simp [count]
  | cons a xs ih =>
    have h := (ud_cost xs.length.bits).1
    rw [Nat.size_eq_bits_len] at h
    have := Nat.size_le.mpr (Nat.lt_two_pow_self : xs.length < 2^xs.length)
    rw [count,bind_steps,count_ok,List.length_cons]; nlinarith

lemma residual_steps (B h L : ℕ) (hB : B < 2^L) (hh : h < 2^L) :
    (residual B.bits (key h)).steps ≤ h*(2*L+4)+1 := by
  induction h with
  | zero => simp [key,residual]
  | succ h ih =>
    have ht := ih (by omega)
    have hw : ((B:ℤ)-h).natAbs.bits.length ≤ L := by
      rw [Nat.size_eq_bits_len]
      exact Nat.size_le.mpr (by omega)
    rw [key,List.replicate_succ,residual,bind_steps,← key,residual_ok,Nat.succ_mul]
    have hc := ud_cost ((B:ℤ)-h).natAbs.bits
    simp only [lower,reprZ]
    split <;> simp only [bind_steps,pure_steps] <;> omega

end CuttingStockProblem.Cells820.Packing
