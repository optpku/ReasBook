/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Windows.Query

namespace CuttingStockProblem.Cells820.Windows
variable {m : ℕ} (p : CuttingStockProblem m) (e : Kernel)

/-- One call for each window. Empty windows contribute no row. A failed
call remains a failure of the whole computation. -/
def collect : List (Window p) → Option (p.Plan × Bill)
  | [] => some ([],⟨0,0,0,0⟩)
  | a::as => do
    let (s,b) ← query p a e
    let (t,c) ← collect as
    return (s.toList ++ t,b.plus c)

def generate := collect p e (windows p)

def Covers (L : p.Plan) : Prop :=
  ∀ s : p.Roll, (∀ t : p.Roll, label p s = label p t → t = s) → s ∈ L

def Represents (L : p.Plan) (as : List (Window p)) : Prop :=
  (L.map (label p)).Nodup ∧
  ∀ s : p.Roll, label p s ∈ L.map (label p) ↔ label p s ∈ as.map (target p)

def Measured (b : Bill) (n : ℕ) : Prop :=
  b.calls = n ∧ b.sent ≤ n * wireBound m p.fieldBits ∧
  b.received + n ≤ b.instructions ∧
  b.instructions ≤ n * e.fuel (wireBound m p.fieldBits)

lemma fuel_mono {a b : ℕ} (h : a ≤ b) : e.fuel a ≤ e.fuel b := by
  unfold Kernel.fuel
  induction e.terms with
  | nil => exact le_rfl
  | cons u us ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)) ih

lemma represents_cons {as : List (Window p)} {a : Window p} {L : p.Plan}
    {s : Option p.Roll} (hs : Answer p a s) (ht : Represents p L as)
    (ha : target p a ∉ as.map (target p)) :
    Represents p (s.toList ++ L) (a::as) := by
  obtain ⟨hd,he⟩ := ht
  cases s with
  | none =>
    change ¬ ∃ s, label p s = target p a at hs
    refine ⟨hd,fun s => ?_⟩
    have hn : label p s ≠ target p a := fun h => hs ⟨_,h⟩
    simp [he,hn]
  | some s =>
    change label p s = target p a at hs
    have hn : label p s ∉ L.map (label p) := fun h => ha (hs ▸ (he s).mp h)
    refine ⟨List.nodup_cons.mpr ⟨hn,hd⟩,fun t => ?_⟩
    simp [hs,he]

lemma collect_spec (he : e.certified (m+1)) (as : List (Window p))
    (hd : (as.map (target p)).Nodup) :
    ∃ L b, collect p e as = some (L,b) ∧ L.length ≤ as.length ∧
      Represents p L as ∧ Measured p e b as.length := by
  induction as with
  | nil =>
    refine ⟨[],⟨0,0,0,0⟩,rfl,le_rfl,?_,?_⟩
    · simp [Represents]
    · simp [Measured]
  | cons a as ih =>
    obtain ⟨hna,hnd⟩ := List.nodup_cons.mp hd
    obtain ⟨L,c,hc,hl,ht,hm⟩ := ih hnd
    obtain ⟨s,b,hq,hs,hb,hu,hv,hk⟩ := query_spec p a e he
    have hw := hu.trans_le (payload_length p a)
    have hb' := hk.trans (fuel_mono e hw)
    refine ⟨s.toList ++ L,b.plus c,?_,?_,represents_cons p hs ht hna,?_⟩
    · simp [collect,hq,hc]
    · cases s <;> simp <;> omega
    · unfold Measured at hm ⊢
      simp only [List.length_cons,Bill.plus,Nat.succ_mul as.length]
      omega

theorem generate_spec (he : e.certified (m+1)) :
    ∃ L b, generate p e = some (L,b) ∧ Covers p L ∧
      L.length ≤ limit m p.fieldBits ∧ (L.map (label p)).Nodup ∧
      (∀ s : p.Roll, ∃ t ∈ L, label p t = label p s) ∧
      Measured p e b ((active p).length^(m+1)) := by
  obtain ⟨L,b,h,hl,⟨hd,hr⟩,hm⟩ := collect_spec p e he _ (windows_nodup p)
  have hall (s : p.Roll) : ∃ t ∈ L, label p t = label p s :=
    List.mem_map.mp ((hr s).mpr (label_mem p s))
  refine ⟨L,b,h,?_,hl.trans (windows_bound p),hd,hall,windows_length p ▸ hm⟩
  intro s hu
  obtain ⟨t,ht,heq⟩ := hall s
  exact hu t heq.symm ▸ ht

/-- The generation kernel can be taken from the existing bank. -/
def slot (m : ℕ) : Fin (maxDim m+1) :=
  ⟨m+1, Nat.lt_succ_of_le ((show m+1 ≤ 2*m+2 by omega).trans
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos m)))⟩

theorem bank_spec (bank : Bank m) (hb : Certified bank) :
    ∃ (L : p.Plan) (b : Bill), generate p (bank (slot m)) = some (L,b) ∧
      (∀ s : p.Roll, (∀ t : p.Roll, label p s = label p t → t = s) → s ∈ L) ∧
      L.length ≤ ((p.fieldBits+1)*(2*(m+2))*((p.fieldBits+1)*(p.fieldBits+1)))^(m+1) ∧
      Measured p (bank (slot m)) b ((active p).length^(m+1)) := by
  obtain ⟨L,b,h,hc,hl,_,_,hm⟩ := generate_spec p _ (hb (slot m))
  exact ⟨L,b,h,hc,hl,hm⟩

end CuttingStockProblem.Cells820.Windows
