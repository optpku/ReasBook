/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerChild

namespace FlatnessBits.LayerExit
open LiftPath BranchTape LayerChild LayerForest LayerMove PathCursor
open ResidualStorage (encode)
variable {k : ℕ}
local instance : ReturnControl.Driver := LayerFeed.driver

/-- Keep the children even when the program stops without pushing them. -/
inductive Part (k : ℕ) where
  | point (path input replay : ℕ)
  | early (parse project write scan : ℕ) (children : Queue k)

def Part.time : Part k → ℕ
  | .point l n c => 4 * l + 2 * n + 4 + c
  | .early i w a c _ => i + 2 + w + (a + (c + 1))

def Part.volume : Part k → ℕ
  | .point _ n _ => n
  | .early _ _ _ _ qs => (encode qs).length

def Direct (r : Residual k) (z : Fin r.s.n → ℤ) (bs : Bits) (p : Part k) :=
  let x := ReplayWords.input r.path z
  bs = TapeReplay.encode (some (r.path.apply z)) ∧
    ∃ c, LayerFuel.Exact (PointReturn.machine r.s.n k).code x bs c ∧
      p = .point r.path.size x.length c

def Children (r : Residual k) (tail : Bits) (d : Fin r.s.n → ℤ) (bs : Bits) (p : Part k) :=
  ∃ vs i w c,
    ReadSystem.many CompactSigned.int r.s.n (vector d) = some (d, [], i) ∧
    ReturnControl.expand r.s d = some (vs, w) ∧ LayerInvoice.Booked r.s d vs w ∧
    Separate (rows r vs) ∧ FrontierFinish.region (rows r vs) = r.image ∧
    LayerReadout.Scan (rows r vs) bs c ∧
    p = .early i w (writer r tail vs).2 c (rows r vs)

def Return (r : Residual k) (tail bs ys : Bits) (p : Part k) :=
  (∃ z : IntegralPointCertificate (rational_matrix_polyhedron r.s.A r.s.b),
    ys = false :: vector z.val ∧ Direct r z.val bs p) ∨
  (∃ d : FlatDirectionCertificate (rational_matrix_polyhedron r.s.A r.s.b),
    ys = true :: vector d.val ∧ Children r tail d.val bs p)

def Account (r : Residual k) (rs : Queue k) (bs xs ys : Bits) (w : ℕ) (p : Part k) :=
  r.ellipsoid = some xs ∧
    (∃ hx : MarkerHeader.Encoded k xs, HaltEllipsoid.onTape k false xs hx = some (ys, w)) ∧
    Return r (encode rs) bs ys p

def elapsed (xs ys : Bits) (w : ℕ) (p : Part k) :=
  2 * xs.length + 2 + w + (2 * ys.length + 2) + (1 + p.time)

theorem found (r : Residual k) (rs : Queue k) (hl : live (r :: rs))
    (hs : Separate (r :: rs)) {bs : Bits} {t : ℕ} (hv : serve r rs hl = some (.inl bs, t)) :
    ∃ xs ys w p, Account r rs bs xs ys w p ∧ t = elapsed xs ys w p := by
  have hr : MarkerResidual.Active r := hl _ List.mem_cons_self
  have h : Active k (view r (encode rs)) := ⟨r, _, rfl, hr⟩
  obtain ⟨ys, a, u, ha, hu, ht⟩ := LayerDirect.classify r _ hr h hv
  obtain ⟨xs, w, hx, hw, hcost⟩ := LayerInvoice.copies r _ hr h ha
  rw [ht, hcost]
  rcases hu with ⟨z, he, hb, c, hc, eq⟩ | ⟨d, he, hd⟩
  · refine ⟨xs, ys, w, _, ⟨hx, hw, .inl ⟨z, he, hb, c, hc, rfl⟩⟩, ?_⟩
    rw [eq]; rfl
  · obtain ⟨vs, i, j, c, hi, hj, hb, hm, hg, hc, eq⟩ :=
      early r _ hr (hs.2 r List.mem_cons_self) d hd
    refine ⟨xs, ys, w, _, ⟨hx, hw, .inr ⟨d, he, vs, i, j, c, hi, hj, hb, hm, hg, hc, rfl⟩⟩, ?_⟩
    rw [eq]; rfl

theorem space {r : Residual k} {tail bs ys : Bits} {p : Part k}
    (h : Return r tail bs ys p) : 2 * p.volume + 4 ≤ p.time := by
  rcases h with ⟨_, _, _, c, _, rfl⟩ | ⟨_, _, vs, i, w, c, _, _, _, _, _, _, rfl⟩
  · simp only [Part.volume, Part.time]; omega
  · obtain ⟨he, hl, _⟩ := written r tail vs
    rw [he] at hl
    simp only [Part.volume, Part.time]; omega

end FlatnessBits.LayerExit
