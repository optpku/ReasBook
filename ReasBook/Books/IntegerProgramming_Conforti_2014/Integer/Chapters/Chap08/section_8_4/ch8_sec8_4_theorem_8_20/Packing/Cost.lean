/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Packing.BuildCost

namespace CuttingStockProblem.Cells820.Packing
open BitRun FlatnessBits

lemma field_steps (t w : Bits) : (field t w).steps = 2*w.length+1 := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [field,bind_steps,pure_steps,List.length_cons,ih]; omega

lemma field_size (t w : Bits) : (field t w).out.length = 2*w.length+1+t.length := by
  induction w with
  | nil => simp [field,Nat.add_comm]
  | cons b w ih => simp only [field,bind_out,pure_out,List.length_cons,ih]; omega

lemma scalar_steps (v : Signed) : (scalar v).steps ≤ 1*(scalar v).out.length+0 := by
  simp only [scalar,bind_steps,field_steps,pure_steps,bind_out,pure_out,List.length_cons,
    field_size,List.length_nil]; omega

lemma stream_steps {α : Type} (f : α → Work Bits) (xs : List α) (k b : ℕ)
    (h : ∀ x ∈ xs, (f x).steps ≤ k*(f x).out.length+b) :
    (expand f xs).steps ≤ (k+2)*(expand f xs).out.length+xs.length*(b+3)+1 := by
  induction xs with
  | nil => simp [expand]
  | cons x xs ih =>
    have hf := h x (by simp)
    have hg := ih (fun y hy => h y (by simp [hy]))
    rw [expand,bind_steps,bind_steps,bind_out,bind_out,copy_steps,copy_spec,List.length_append,
      List.length_cons,Nat.succ_mul xs.length,Nat.mul_add (k+2)]
    rw [Nat.add_mul k 2 (f x).out.length]
    omega

def serializeCost (s l : ℕ) :=
  2*(s*(2*s+2)+1) + 7*l + s*(3*s+7) + 4*s + 15

lemma serialize_steps {cs : List Column} {rs : List Line} {S : ℕ}
    (hc : cs.length ≤ S) (hr : rs.length ≤ S) (hw : ∀ r ∈ rs, r.1.length ≤ S) :
    (serialize cs rs).steps ≤ serializeCost S (serialize cs rs).out.length := by
  let f := fun r : Line => expand scalar r.1
  let g := fun r : Line => scalar r.2
  have hg := stream_steps g rs 1 0 (fun r _ => scalar_steps r.2)
  have hf := stream_steps f rs 3 (3*S+1) (by
    intro r h
    have hx := stream_steps scalar r.1 1 0 (fun x _ => scalar_steps x)
    unfold f
    have := hw r h
    omega)
  have hn := (count_steps cs).trans (show cs.length*(2*cs.length+2)+1 ≤ S*(2*S+2)+1 by gcongr)
  have hh := (count_steps rs).trans (show rs.length*(2*rs.length+2)+1 ≤ S*(2*S+2)+1 by gcongr)
  have ht := Nat.mul_le_mul_right (3*S+7) hr
  rw [show 3*S+1+3 = 3*S+4 by omega] at hf
  have hr' : rs.length*(3*S+4) ≤ S*(3*S+7) := by gcongr; omega
  unfold f at hf
  unfold g at hg
  simp only [serialize,bind_steps,bind_out,field_steps,field_size,copy_steps,copy_spec,
    List.length_append,serializeCost]
  omega

def bound (m L : ℕ) :=
  buildCost (side m) (m+L+1)+serializeCost (side m) (bitsBound m L)+1+
    (2*bitsBound m L+2)+1

variable {m : ℕ} (p : CuttingStockProblem m) {q : Job p} {B : ℕ}

lemma send_of_length (h : Fits p q) (hb : B ≤ goal p)
    (hl : (payload p q B).length ≤ bitsBound m p.fieldBits) :
    (send (source p q B)).steps ≤ bound m p.fieldBits := by
  let rs := List.ofFn (denseLine p q B)
  have hr : rs.length ≤ side m := by rw [show rs.length = height p q B from List.length_ofFn]; exact h.rows p B
  have hw (r : Line) (hh : r ∈ rs) : r.1.length ≤ side m := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hh
    rw [denseLine,List.length_ofFn]
    exact h.cols p
  have hs := serialize_steps ((order_length p q).le.trans (h.cols p)) hr hw
  have he : (serialize (order p q) rs).out = payload p q B := by
    rw [← pack_eq,pack,bind_out,build_eq]
  rw [he] at hs
  have ht := hs.trans (show serializeCost (side m) (payload p q B).length ≤
      serializeCost (side m) (bitsBound m p.fieldBits) by unfold serializeCost; gcongr)
  rw [send_steps,pack,bind_steps,build_eq]
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add (build_steps p h hb) ht) _)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hl) _)) _

theorem send_bound (hd : dim p q ≤ maxDim m) (he : q.2 ≤ 2^m) (hb : B ≤ goal p) :
    (send (source p q B)).steps ≤ bound m p.fieldBits :=
  send_of_length p ⟨hd,he⟩ hb (length_bound p ⟨hd,he⟩ hb)

theorem send_old (h : q ∈ jobs p) (hb : B ≤ goal p) :
    (send (source p q B)).steps ≤ bound m p.fieldBits :=
  send_of_length p (fits_old p h) hb (payload_bound p h hb)

end CuttingStockProblem.Cells820.Packing
