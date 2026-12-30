/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Windows.Matrix

/-! The enumeration uses only the bounded labels. Remove empty coordinate
intervals before taking the Cartesian power, including the slack axis. -/
namespace CuttingStockProblem.Cells820.Windows

variable {m : ℕ} (p : CuttingStockProblem m)

def tags (m L : ℕ) : List (SmallTag m L) :=
  ((List.finRange (L+1)) ×ˢ (List.finRange (2*(m+2)))) ×ˢ
    ((List.finRange (L+1)) ×ˢ (List.finRange (L+1)))

def admits (a : SmallTag m p.fieldBits) : Bool :=
  decide (lower (m+2) p.stockWidth (widen p a) ≤ upper (m+2) p.stockWidth (widen p a))

def active := (tags m p.fieldBits).filter (admits p)

lemma active_iff (a : SmallTag m p.fieldBits) :
    a ∈ active p ↔ ∃ x ≤ p.stockWidth, tag (m+2) x = widen p a := by
  have h : a ∈ tags m p.fieldBits := by
    rcases a with ⟨⟨k,j⟩,l,r⟩
    simp [tags]
  simp only [active,List.mem_filter,h,true_and,admits,decide_eq_true_eq]
  constructor
  · intro hl
    exact ⟨_,(interval_iff (by omega) _ _ _).mp ⟨le_rfl,hl⟩⟩
  · rintro ⟨x,hx,ht⟩
    obtain ⟨hl,hr⟩ := (interval_iff (by omega) _ _ _).mpr ⟨hx,ht⟩
    exact hl.trans hr

def choices {α : Type} (xs : List α) : (n : ℕ) → List (Fin n → α)
  | 0 => [Fin.elim0]
  | n+1 => (xs ×ˢ (choices xs n)).map fun z => Fin.cons z.1 z.2

theorem choices_length {α : Type} (xs : List α) (n : ℕ) :
    (choices xs n).length = xs.length^n := by
  induction n <;> simp_all [choices,List.length_product,pow_succ,Nat.mul_comm]

lemma choices_mem {α : Type} {xs : List α} {n : ℕ} (f : Fin n → α)
    (h : ∀ i, f i ∈ xs) : f ∈ choices xs n := by
  induction n with
  | zero => exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ n ih =>
    rw [choices]
    exact List.mem_map.mpr ⟨(f 0,Fin.tail f),List.mem_product.mpr
      ⟨h 0,ih _ (fun i => h i.succ)⟩,Fin.cons_self_tail _⟩

lemma choices_nodup {α : Type} {xs : List α} (hx : xs.Nodup) (n : ℕ) :
    (choices xs n).Nodup := by
  induction n with
  | zero => simp [choices]
  | succ n ih =>
    rw [choices]
    refine (hx.product ih).map ?_
    rintro ⟨a,f⟩ ⟨b,g⟩ he
    exact Prod.ext (by simpa using congrFun he 0)
      (funext fun i => by simpa using congrFun he i.succ)

def windows : List (Window p) :=
  (choices (active p) (m+1)).map fun f i => f ((finSuccEquiv m).symm i)

def limit (m L : ℕ) := ((L+1)*(2*(m+2))*((L+1)*(L+1)))^(m+1)

theorem windows_length : (windows p).length = (active p).length^(m+1) := by
  rw [windows,List.length_map,choices_length]

theorem windows_bound : (windows p).length ≤ limit m p.fieldBits := by
  rw [windows_length]
  apply Nat.pow_le_pow_left
  refine (List.length_filter_le _ _).trans ?_
  simp only [tags,List.length_product,List.length_finRange,le_refl]

lemma target_injective : Function.Injective (target p) := by
  intro a b he
  funext i
  have h := congrFun he i
  simp only [target,widen,Prod.mk.injEq] at h
  exact Prod.ext (Prod.ext (Fin.ext h.1.1) (Fin.ext h.1.2))
    (Prod.ext (Fin.ext h.2.1) (Fin.ext h.2.2))

theorem windows_nodup : ((windows p).map (target p)).Nodup := by
  have hd : (tags m p.fieldBits).Nodup :=
    (List.nodup_finRange _).product (List.nodup_finRange _) |>.product
      ((List.nodup_finRange _).product (List.nodup_finRange _))
  apply List.Nodup.map (target_injective p)
  refine (choices_nodup (hd.filter _) _).map ?_
  intro f g h
  funext i
  simpa only [Equiv.symm_apply_apply] using congrFun h (finSuccEquiv m i)

theorem label_mem (s : p.Roll) : label p s ∈ (windows p).map (target p) := by
  choose a ha using bounded_label p s
  have hv (i : Axis m) : a i ∈ active p :=
    (active_iff _ _).mpr ⟨vec p s i,coord_bound _ _ _,(ha i).symm⟩
  refine List.mem_map.mpr ⟨a,?_,funext ha⟩
  exact List.mem_map.mpr ⟨fun i => a (finSuccEquiv m i),choices_mem _ (fun i => hv _),
    funext fun i => by simp⟩

end CuttingStockProblem.Cells820.Windows
