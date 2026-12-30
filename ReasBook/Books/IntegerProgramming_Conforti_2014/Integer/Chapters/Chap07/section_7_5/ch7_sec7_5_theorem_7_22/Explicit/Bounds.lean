/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_22.Explicit.Program

/-! Bit charges of the actual traces have uniform polynomial bounds.
No coefficient bound or geometric radius is supplied by the caller. -/
namespace Explicit722
open EllipsoidCut EllipsoidCut.Grid
namespace Bound
variable {ι : Type*} {s x y z w : ι → ℕ}

lemma down (h : Rate s x) (hg : ∀ i, y i ≤ x i) : Rate s y := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun i => (hg i).trans (hp i)⟩

lemma bits (h : Rate s x) : Rate s (fun i => (x i).size) :=
  down h fun _ => Nat.size_le.mpr Nat.lt_two_pow_self

lemma prod (h : Rate s x) (g : Rate s y) : Rate s (fun i => product (x i) (y i)) :=
  (Rate.const s 8).mul ((((bits h).add (bits g)).add (Rate.const s 2)).pow 2)

lemma scales (h : Rate s x) (a e : ℕ) : Rate s (fun i => (scale a e (x i)).2) := by
  have hy := h.add (Rate.const s 1)
  have hp := hy.pow e
  have hw : Rate s (fun i => (power (x i+1) e).2) :=
    down ((Rate.const s 1).add ((Rate.const s e).mul ((prod hp hy).add
      (Rate.const s (2*(e.size+1)))))) fun i => power_work (by omega) _
  have hh := (h.maj a e).add (Rate.const s 1)
  have hg := (Rate.const s 16).mul ((((bits h).add (Rate.const s a.size)).add
    (bits hh)).add (Rate.const s 4))
  simp only [scale,power_eq]
  exact (hw.add (prod (Rate.const s (a+1)) hp)).add hg

lemma address (h : Rate s x) : Rate s (fun i => transfer (x i)) :=
  (Rate.const s 8).mul ((h.add (Rate.const s 1)).pow 2)

lemma encoded (h : Rate s x) (g : Rate s y) (j : Rate s z) :
    Rate s (fun i => Rows.frame (x i) (y i) (z i)) := by
  have hm := ((Rate.const s 2).mul (bits h)).add (Rate.const s 1)
  have hn := ((Rate.const s 2).mul (bits g)).add (Rate.const s 1)
  exact (hm.add hn).add (((Rate.const s 2).mul j).add (h.mul (g.add (Rate.const s 1))))

lemma table (h : Rate s x) (g : Rate s y) (j : Rate s z) :
    Rate s (fun i => build (x i) (y i) (z i)) :=
  ((((Rate.const s 8).mul h).add ((Rate.const s 2).mul (g.add j))).add (Rate.const s 2)).mul
    (address (g.add j))

lemma read (h : Rate s x) (g : Rate s y) (j : Rate s z) :
    Rate s (fun i => unpack (x i) (y i) (z i)) := by
  have hn := g.add (Rate.const s 1)
  exact ((table (h.mul hn) j j).add (prod h hn)).add
    ((Rate.const s 8).mul (address ((j.add g).add h)))

lemma dyadic (h : Rate s x) : Rate s (fun i => shift (x i)) :=
  (h.add (Rate.const s 3)).mul ((Rate.const s 4).mul ((bits h).add (Rate.const s 2)))

lemma call (h : Rate s x) (g : Rate s z) (j : Rate s w) (y : ι → ℕ) :
    Rate s (fun i => invoke (x i) (y i) (z i) (w i)) := by
  have hc : Rate s (fun i => if 1 < y i then 1 else x i+1) :=
    down (h.add (Rate.const s 1)) fun _ => by split <;> omega
  have hp := hc.mul (((Rate.const s 4).mul h).add (Rate.const s 1))
  exact j.add ((((g.add hp).add j).add (Rate.const s 2)).mul (address g))

lemma send (h : Rate s x) (g : Rate s y) : Rate s (fun i => emit (x i) (y i)) :=
  ((h.add ((Rate.const s 3).mul g)).add (Rate.const s 1)).mul (address (g.add h))

end Bound

open Exact722 (Input)
def size (i : Input) := i.n + length i.A i.b
def input (i : Input) := Rows.pack i.A i.b
def exponent (c : Config) (i : Input) := major c.a c.e (size i)+1
def expanded (c : Config) (i : Input) := (input i).extend (exponent c i)
def call (c : Config) (i : Input) :=
  decideSystem c.K c.d (expanded c i).A (expanded c i).b

lemma size_rates : Rate size Input.m ∧ Rate size Input.n ∧ Rate size (fun i => length i.A i.b) :=
  ⟨Rate.small fun i => (entries i.A i.b).2.2.trans (Nat.le_add_left _ _),
    Rate.small fun _ => Nat.le_add_right _ _,Rate.small fun _ => Nat.le_add_left _ _⟩

lemma enlarged (c : Config) : Rate size (fun i => length (expanded c i).A (expanded c i).b) := by
  obtain ⟨_,hn,hl⟩ := size_rates
  have hs : Rate size size := Rate.small fun _ => le_rfl
  have hh := (hs.maj c.a c.e).add (Rate.const size 1)
  have hbox := (hn.add hn).mul ((hn.mul (Rate.const size 25)).add (hh.add (Rate.const size 3)))
  refine Bound.down (hl.add hbox) fun i => ?_
  simpa only [expanded,input,Rows.pack_A,Rows.pack_b,exponent] using
    (input i).extend_length (exponent c i)

lemma bounded_call (c : Config) (i : Input) :
    Bornology.IsBounded (rational_matrix_polyhedron (expanded c i).A (expanded c i).b) := by
  rw [expanded,Rows.region]
  exact Truncate.bounded _ _

lemma cost (c : Config) (hc : Rate size (fun i => (call c i).2)) :
    Rate size (fun i => (solve c i.A i.b).2) := by
  obtain ⟨hm,hn,hl⟩ := size_rates
  have hs : Rate size size := Rate.small fun _ => le_rfl
  have hh : Rate size (exponent c) := (hs.maj c.a c.e).add (Rate.const size 1)
  have hrows := (hn.add hn).add hm
  have hx : Rate size (fun i => (input i).encode.length) := by
    simp only [Rows.encode_len,input,Rows.pack_A,Rows.pack_b]
    exact Bound.encoded hm hn hl
  have ht : Rate size (fun i => (expanded c i).encode.length) := by
    simp only [Rows.encode_len]
    exact Bound.encoded hrows hn (enlarged c)
  have ho : Rate size (fun i => (packet (freeze (call c i).1)).length) := by
    refine Bound.down (((Rate.const size 1).add ((Rate.const size 2).mul hc)).add hn) fun i => ?_
    exact (packet_len _).trans (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_left 2 (returned_bits c.K c.d (expanded c i).A (expanded c i).b)) 1) _)
  have h1 := (Bound.read hm hn hx).add (Bound.scales hs c.a c.e)
  have h2 := (h1.add (Bound.dyadic hh)).add
    (Bound.table (hrows.mul (hn.add (Rate.const size 1))) (hx.add (hh.add (Rate.const size 3))) ht)
  have h3 := (h2.add (Bound.call hrows ht hc Input.n)).add (Bound.send hn ho)
  simp only [solve,execute,Reply.answer,Charges.total,Rows.count_encode,Rows.pack_A,Rows.pack_b,
    scale_eq]
  exact h3

end Explicit722
