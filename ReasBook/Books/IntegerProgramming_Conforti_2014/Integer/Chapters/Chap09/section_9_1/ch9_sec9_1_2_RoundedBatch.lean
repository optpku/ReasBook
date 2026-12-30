/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoundedCharge

namespace FlatnessBits.Rounded
open Binary AxisCost Polynomial
attribute [local irreducible] machine

def applyAll (p : ℕ) (xs : List ℚ) :=
  xs.mapM fun q => IndexedCode.compute machine (tape p q)

def Charged (p : ℕ) (q : ℚ) (r : Bits × ℕ) :=
  r.1 = rational (down p q) ∧ Trace machine (tape p q) r.1 r.2

theorem batch : ∃ f : Polynomial ℕ, ∀ (p : ℕ) (xs : List ℚ),
    ∃ rs, applyAll p xs = some rs ∧ List.Forall₂ (Charged p) xs rs ∧
    rs.map Prod.fst = xs.map (fun q => rational (down p q)) ∧
    (xs.map (fun q => (tape p q).length)).sum + (rs.map Prod.snd).sum ≤
      xs.length * f.eval (p + (xs.map EncodingSize.rational).sum) := by
  obtain ⟨f,hf⟩ := measured
  refine ⟨f,?_⟩
  intro p xs
  induction xs with
  | nil => exact ⟨[],rfl,.nil,rfl,by simp⟩
  | cons q xs ih =>
    obtain ⟨rs,hr,hc,ho,hb⟩ := ih
    obtain ⟨t,ht,hu⟩ := hf p q
    refine ⟨(rational (down p q),t) :: rs,?_,.cons ⟨rfl,ht⟩ hc,?_,?_⟩
    · unfold applyAll at hr ⊢
      rw [List.mapM_cons,ht.1]
      simp [hr]
    · simp only [List.map_cons,ho]
    · let l := p + (EncodingSize.rational q + (xs.map EncodingSize.rational).sum)
      have h1 := hu.trans (evalMono f (show p + EncodingSize.rational q ≤ l by unfold l; omega))
      have h2 := hb.trans (Nat.mul_le_mul_left xs.length (evalMono f
        (show p + (xs.map EncodingSize.rational).sum ≤ l by unfold l; omega)))
      simp only [List.map_cons,List.sum_cons,List.length_cons,add_mul,one_mul]
      unfold l at h1 h2
      omega

end FlatnessBits.Rounded
