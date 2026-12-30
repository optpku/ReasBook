/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerDirect

namespace FlatnessBits.LayerChild
open BranchTape LiftPath LayerForest
open FrontierFinish (region)
open ResidualStorage (encode)
variable {k : ℕ}
local instance : ReturnControl.Driver := LayerFeed.driver

def writer (r : Residual k) (tail : Bits) (vs : Queue r.s.n) :=
  PlainFrontier.send k r.s (Retained.left r tail)
    ⟨r.path, ResidualFrame.pack r.ellipsoid ++ tail, rfl⟩ vs

def rows (r : Residual k) (vs : Queue r.s.n) := vs.map (PathJoin.attach r.path)

theorem written (r : Residual k) (tail : Bits) (vs : Queue r.s.n) :
    let a := writer r tail vs
    a.1 = encode (rows r vs) ∧ 3 * a.1.length + 6 ≤ a.2 ∧ a.2 ≤ 32 * a.1.length + 17 := by
  obtain ⟨he, hu⟩ := PlainFrontier.sent r.s r.path (ResidualFrame.pack r.ellipsoid ++ tail) vs
  refine ⟨he, ?_, hu⟩
  let h : PathSlice.Starts r.s.n k (Retained.left r tail) :=
    ⟨r.path, ResidualFrame.pack r.ellipsoid ++ tail, rfl⟩
  obtain ⟨hn, ht, _⟩ := ChildBudget.prefix_cost r.s (Retained.left r tail) h vs
  have hl := (PlainTape.linear _ vs hn ht).2.1
  dsimp only [writer, PlainFrontier.send]
  refine le_trans ?_ hl
  rw [PlainTape.assembled_ok]
  dsimp only [h]
  omega

theorem partition (r : Residual k) (hr : MarkerResidual.Active r)
    (hi : Function.Injective r.path.apply)
    (d : FlatDirectionCertificate (rational_matrix_polyhedron r.s.A r.s.b)) :
    ∃ vs w, ReturnControl.expand r.s d.val = some (vs, w) ∧
      LayerInvoice.Booked r.s d.val vs w ∧ Separate (rows r vs) ∧
      (∀ s ∈ rows r vs, s.ready) ∧ region (rows r vs) = r.image := by
  obtain ⟨⟨m, _|n, A, b⟩, e, p⟩ := r
  · exact False.elim (Nat.lt_irrefl 0 hr.2)
  obtain ⟨vs, w, hw, hb, hv, hd, he, _⟩ := LayerRecovery.partitioned A b hr.1.1 d.val d.2.1
  have hs : Separate vs := ⟨hd, LayerBill.injective A b d.val hb⟩
  refine ⟨vs, w, hw, hb, attached hs p hi, ?_, ?_⟩
  · intro s h
    obtain ⟨a, hm, rfl⟩ := List.mem_map.mp h
    exact (hv a hm).1
  · have eq := PathJoin.region p vs
    rw [he] at eq
    exact eq

def Early (r : Residual k) (tail : Bits) (d : Fin r.s.n → ℤ) (bs : Bits) (u : ℕ) :=
  ∃ vs i w c,
    ReadSystem.many CompactSigned.int r.s.n (vector d) = some (d, [], i) ∧
    ReturnControl.expand r.s d = some (vs, w) ∧ LayerInvoice.Booked r.s d vs w ∧
    Separate (rows r vs) ∧ region (rows r vs) = r.image ∧
    LayerReadout.Scan (rows r vs) bs c ∧
    u = i + 2 + w + ((writer r tail vs).2 + (c + 1))

theorem early (r : Residual k) (tail : Bits) (hr : MarkerResidual.Active r)
    (hinj : Function.Injective r.path.apply)
    (d : FlatDirectionCertificate (rational_matrix_polyhedron r.s.A r.s.b))
    {bs : Bits} {u : ℕ}
    (hu : ReturnControl.direction k r.s (Retained.left r tail)
      ⟨r.path, ResidualFrame.pack r.ellipsoid ++ tail, rfl⟩ (vector d.val) = some (.inl bs, u)) :
    Early r tail d.val bs u := by
  obtain ⟨vs, w, he, hm, hs, hr', hg⟩ := partition r hr hinj d
  obtain ⟨i, hi, _⟩ := CertificateReader.body d.val
  rw [← CompactSigned.int_eq] at hi
  simp only [ReturnControl.direction, hi, Option.bind_eq_bind, Option.bind_some,
    TagReader.end_test, ↓reduceIte] at hu
  rw [he, Option.bind_some] at hu
  dsimp only at hu
  rcases hb : ReturnControl.batch k r.s (Retained.left r tail)
      ⟨r.path, ResidualFrame.pack r.ellipsoid ++ tail, rfl⟩ vs with _ | ⟨y, l⟩
  · rw [hb] at hu; cases hu
  rw [hb] at hu
  cases hu
  obtain ⟨c, hc, eq⟩ := LayerReadout.batch _ hs hr' _ (written r tail vs).1 hb
  exact ⟨vs, i, w, c, hi, he, hm, hs, hg, hc, by omega⟩

end FlatnessBits.LayerChild
