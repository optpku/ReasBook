/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PortSeed
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PortFold

namespace FlatnessBits.PortBoot
open BranchTape LiftPath LayerCells LayerBoot LayerTally LayerOutgoing LayerTrail
open ResidualStorage (encode)
variable {k n : ℕ} {p q : Polynomial ℕ} {a : Answer k} {bs : Bits}
variable {xs : List (Entry k)} {s : Tally k}

def limit (k : ℕ) (p q : Polynomial ℕ) (n : ℕ) :=
  5 * n + 6 + q.eval (3 * n) + (LayerLimit.allowance k + 1) * PortBound.cap k p n

theorem bounded (hp : ∀ l, p.eval l = (LayerPort.machine k).fuel l)
    (hq : ∀ l, q.eval l = (LayerProbe.machine k).fuel l)
    (ha : Known a) (h : Real a.toList xs bs s) (hn : s.time a.toList xs bs ≤ n) :
    ∃ t, LayerBoot.run a ha = some (bs, t) ∧ t ≤ limit k p q n := by
  have hw := seed_size a.toList
  generalize eq : a.toList = rs at h hn
  cases h with
  | seedHit _ hs =>
    subst rs
    simp only [Tally.time] at hn
    obtain ⟨t, ht, hu⟩ := PortSeed.early (n := n) hq ha hs (by omega) (by omega)
    exact ⟨t, ht, hu.trans (Nat.le_add_right _ _)⟩
  | loop _ hm htrail hf hr hb hl =>
    subst rs
    simp only [Tally.time] at hn
    obtain ⟨v, he, _, hv⟩ := PortSeed.seed (a := a) (n := n) hq
      (LayerProbe.miss (rs := a.toList) hm) (by omega)
    have hd := LayerDepth.initial a htrail
    have hu := (charges hb).1
    obtain ⟨w, ht, ht'⟩ := PortFold.fold (n := n) hp hr hf hl (by omega)
      _ hd (safeSeed ha he)
    have bound := ht'.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hd 1))
    rw [restored ha he]
    simp only [resume, TagReader.tag_cons, Option.bind_eq_bind, Option.bind_some,
      ↓reduceIte, ht, Option.pure_def, Option.map_some]
    exact ⟨_, rfl, by unfold limit; omega⟩

end FlatnessBits.PortBoot
