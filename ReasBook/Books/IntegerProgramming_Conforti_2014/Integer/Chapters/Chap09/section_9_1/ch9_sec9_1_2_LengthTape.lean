/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RecordCount
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FixedProjection

/-! Extract the textbook size from the original system tape without
re-evaluating the sum of lengths on the host. Skip the two dimensions.
Emit one mark for each sign and each payload digit of either magnitude.
A read costs one instruction, an emitted mark one more. -/
namespace FlatnessBits.LengthTape
open ProgramChain (Steps step join stop)
open Binary (frame)

def code : Program :=
  [.pop false 12 2 1, .pop false 12 0 0, .pop false 12 4 3, .pop false 12 2 2,
   .pop false 12 5 5, .emit true 6,
   .pop false 12 9 7, .pop false 12 8 8, .emit true 6,
   .pop false 12 4 10, .pop false 12 11 11, .emit true 9, .halt]

private def state (p : ℕ) (x : Bits) (k : ℕ) : Config :=
  ⟨p, x, [], List.replicate k true⟩

private theorem skip {a b c : ℕ} (h : code[a]? = some (.pop false 12 c b))
    (g : code[b]? = some (.pop false 12 a a)) (x tail : Bits) :
    Steps code (state a (frame x ++ tail) 0) (state c tail 0) (frame x).length := by
  induction x with
  | nil => exact step h rfl stop
  | cons v x ih =>
    refine step h rfl ?_
    cases v <;> exact step g rfl ih

private theorem count {a b c e : ℕ} (h : code[a]? = some (.pop false 12 c b))
    (g : code[b]? = some (.pop false 12 e e)) (j : code[e]? = some (.emit true a))
    (x tail : Bits) (k : ℕ) :
    Steps code (state a (frame x ++ tail) k) (state c tail (k + x.length))
      ((frame x).length + x.length) := by
  induction x generalizing k with
  | nil => exact step h rfl stop
  | cons v x ih =>
    have len : (frame (v :: x)).length = (frame x).length + 2 := rfl
    rw [len, List.length_cons, show k + (x.length + 1) = k + 1 + x.length by omega,
      show (frame x).length + 2 + (x.length + 1) = (frame x).length + x.length + 3 by omega]
    refine step h rfl ?_
    have aux := step (p := code) (s := state e (frame x ++ tail) k) j
      (u := state a (frame x ++ tail) (k + 1)) (by simp [state, advance, List.replicate_succ])
      (ih (k + 1))
    cases v <;> exact step g rfl aux

private def Counts (x : Bits) (w : ℕ) : Prop :=
  ∀ tail k, Steps code (state 4 (x ++ tail) k) (state 4 tail (k + w)) (x.length + w)

private theorem entry (q : ℚ) : Counts (rational q) (EncodingSize.rational q) := by
  intro tail k
  have u := count (a := 6) (b := 7) (c := 9) (e := 8) rfl rfl rfl
    q.num.natAbs.bits (natural q.den ++ tail) (k + 1)
  have v := count (a := 9) (b := 10) (c := 4) (e := 11) rfl rfl rfl
    q.den.bits tail (k + 1 + q.num.natAbs.bits.length)
  have e (s : Bool) : Steps code
      (state 4 (s :: (natural q.num.natAbs ++ (natural q.den ++ tail))) k)
      (state 6 (natural q.num.natAbs ++ (natural q.den ++ tail)) (k + 1)) 2 := by
    refine step (i := .pop false 12 5 5) rfl (u := state 5
      (natural q.num.natAbs ++ (natural q.den ++ tail)) k) (by cases s <;> rfl) ?_
    exact step (i := .emit true 6) rfl (by simp [state, advance, List.replicate_succ]) stop
  rw [← FramePair.natural_frame] at u v
  have h := join (e (decide (q.num < 0))) (join u v)
  change Steps code _ _ (2 + (((natural q.num.natAbs).length + q.num.natAbs.bits.length) +
    ((natural q.den).length + q.den.bits.length))) at h
  simp only [rational, integer, List.append_assoc, List.cons_append, List.length_cons,
    List.length_append, EncodingSize.rational_eq]
  simp only [Nat.size_eq_bits_len] at h
  convert h using 1 <;> first | omega | (congr 1; omega)

private theorem combine {α : Type} {n : ℕ} (f : Fin n → α) (bits : α → Bits) (w : α → ℕ)
    (hc : ∀ x, Counts (bits x) (w x)) :
    Counts ((List.ofFn f).flatMap bits) (∑ i, w (f i)) := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero, List.flatMap_nil, Finset.univ_eq_empty, Finset.sum_empty]
    exact fun _ _ ↦ stop
  | succ n ih =>
    rw [List.ofFn_succ, List.flatMap_cons, Fin.sum_univ_succ]
    intro tail k
    rw [List.append_assoc, List.length_append, ← Nat.add_assoc k]
    rw [Nat.add_add_add_comm]
    exact join (hc (f 0) _ k) (ih (fun i ↦ f i.succ) tail _)

theorem execution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    let s := rational_linear_system_encoding_size A b
    let t := (system A b).length + s + 2
    run code (system A b) t = some (List.replicate s true, t) := by
  intro s t
  let M := (List.ofFn (fun i ↦ A i)).flatMap rationals
  have row (r : Fin n → ℚ) : Counts (rationals r) (EncodingSize.rationalVector r) :=
    combine r rational EncodingSize.rational entry
  have hM : Counts M (rational_matrix_encoding_size A) :=
    combine (fun i ↦ A i) rationals EncodingSize.rationalVector row
  have hb : Counts (rationals b) (EncodingSize.rationalVector b) :=
    combine b rational EncodingSize.rational entry
  have hb' := hb [] (0 + rational_matrix_encoding_size A)
  rw [List.append_nil] at hb'
  have hn := skip (a := 2) (b := 3) (c := 4) rfl rfl n.bits (M ++ rationals b)
  rw [← FramePair.natural_frame] at hn
  have h := join (skip (a := 0) (b := 1) (c := 2) rfl rfl m.bits
    (natural n ++ (M ++ rationals b))) (join
      hn
      (join (hM (rationals b) 0) hb'))
  have he : execute code 2 (state 4 [] s) = some (List.replicate s true, 2) := by
    change some ((List.replicate s true).reverse, 2) = _
    rw [List.reverse_replicate]
  rw [← FramePair.natural_frame, Nat.zero_add] at h
  have result := h he
  change execute code _ (state 0 _ 0) = some (_, _) at result
  have ht : t = 2 + ((natural m).length + ((natural n).length +
      ((M.length + rational_matrix_encoding_size A) + ((rationals b).length +
        EncodingSize.rationalVector b)))) := by
    unfold t s system rational_linear_system_encoding_size M
    simp only [List.length_append]
    omega
  rw [ht]
  unfold run system
  simp only [List.append_assoc]
  exact result

def marks (xs : Bits) := run code xs (2 * xs.length + 2)

theorem measured {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    let s := rational_linear_system_encoding_size A b
    marks (system A b) = some (List.replicate s true, (system A b).length + s + 2) := by
  intro s
  have := (size_bounds A b).1
  exact run_mono (execution A b) (by omega)

end FlatnessBits.LengthTape
