/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PointReturn

/-! Charge one completed return to an earlier positive cost. The rate
covers both finite programs, for all terminal dimensions up to k.
Multiplying by the reference cost makes the bound superadditive. -/
namespace FlatnessBits.ReturnBound
open Polynomial
open PathMachine (allowance bounded)
variable {k : ℕ}

def rate (k t : ℕ) :=
  (QueueReturn.machine k).fuel t + allowance (fun d ↦ PointReturn.machine d k) k t + 2

def amp (k t : ℕ) := rate k t * t

theorem polynomial (k : ℕ) :
    ∃ p : Polynomial ℕ, ∀ l, p.eval l = rate k l := by
  obtain ⟨p,hp⟩ := (QueueReturn.machine k).polynomial
  obtain ⟨q,hq,_⟩ := bounded (fun d ↦ PointReturn.machine d k) k
  exact ⟨p+q+2,fun l ↦ by simp only [rate,eval_add,eval_ofNat,hp,hq]⟩

theorem mono (k : ℕ) {a b : ℕ} (h : a ≤ b) : rate k a ≤ rate k b := by
  obtain ⟨p,hp⟩ := polynomial k
  rw [← hp,← hp];exact evalMono p h

theorem basic (k t : ℕ) : t ≤ amp k t :=
  Nat.le_mul_of_pos_left _ (by unfold rate;omega)

theorem super (k t u : ℕ) : amp k t + amp k u ≤ amp k (t+u) := by
  unfold amp
  rw [Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (mono k (Nat.le_add_right _ _)))
    (Nat.mul_le_mul_right _ (mono k (Nat.le_add_left _ _)))

theorem absorb {l c t u : ℕ} (hl : l < t) (hc : c + 1 ≤ rate k l) :
    t+c ≤ amp k (t+u) := by
  have hd := hc.trans (mono k (show l ≤ t+u by omega))
  have ht : 1 ≤ t+u := by omega
  have he := Nat.mul_le_mul_right (t+u) hd
  have hm := Nat.le_mul_of_pos_right c ht
  rw [Nat.add_mul,one_mul] at he
  unfold amp
  omega

theorem point_cost (k : ℕ) (v : PathCursor.View) (bs : Bits)
    (h : PathSlice.Valid v.body.width k v.raw bs) :
    let a := PointReturn.point k v bs h
    let b := PathCursor.point k v bs h
    a.1 = b.1 ∧ a.2 ≤ amp k b.2 := by
  have hh := PathSlice.legal h
  obtain ⟨he,_,hb⟩ := PointReturn.paid hh
  obtain ⟨hd,hl⟩ := PointReturn.prefix_cost h
  obtain ⟨_,_,hu⟩ := bounded (fun d ↦ PointReturn.machine d k) k
  have hc := hb.trans (hu _ hd _)
  simp only [PointReturn.point,PathCursor.point,PathSlice.replay,RoutineRun.attached,
    List.singleton_append,he,Nat.add_assoc]
  refine ⟨True.intro,absorb hl ?_⟩
  unfold rate
  omega

end FlatnessBits.ReturnBound

namespace FlatnessBits.ReturnBound
open Polynomial
variable {k : ℕ}

def batch (k : ℕ) (a : QueueFields.Output) :=
  (QueueReturn.process k a.1).map fun b ↦ (b.1,a.2+b.2)

theorem batch_cost (a : QueueFields.Output) (h : PackedLeaf.Valid k a.1) (hl : a.1.length < a.2) :
    ∃ y t c, FrameCursor.scan k a.1 h = some (y,t) ∧
      batch k a = some (PackedLeaf.package a.1 y,c) ∧ c ≤ amp k (a.2+t) := by
  obtain ⟨y,t,c,he,hc,_,hb⟩ := QueueReturn.timed _ h
  refine ⟨_,_,a.2+c,he,by rw [batch,hc];rfl,absorb hl ?_⟩
  unfold rate
  omega

theorem composition (k : ℕ) (f : Polynomial ℕ) :
    ∃ g : Polynomial ℕ, ∀ l, g.eval l = amp k (f.eval l) := by
  obtain ⟨p,hp⟩ := polynomial k
  exact ⟨p.comp f * f,fun l ↦ by rw [eval_mul,eval_comp,hp,amp]⟩

end FlatnessBits.ReturnBound
