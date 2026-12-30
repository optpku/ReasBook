/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PlainSearch

/-! A complete projection followed by serialization, for any surviving
dimension and any saved chain of substitutions. Only the instruction
subtotal is bounded. The image and the dimension bound refer to the
actual output tape, including when the frontier is empty. -/
namespace FlatnessBits.PlainFrontier
open Polynomial SystemReader BranchTape BranchSearch
open FrontierFinish (region amount)
open ResidualStorage (encode factor)
open QueueFields (Output)
variable {m n k : ℕ}

def send (k : ℕ) (s : Input) (xs : Bits) (h : PathSlice.Starts s.n k xs) (rs : Queue s.n) :=
  PlainTape.assemble (ChildBatch.prefixWord k s xs h rs) rs

theorem sent (s : Input) (p : LiftPath.Path s.n k) (tail : Bits) (rs : Queue s.n) :
    let a := send k s (ResidualPath.encode p ++ tail) ⟨p,tail,rfl⟩ rs
    a.1 = encode (rs.map (PathJoin.attach p)) ∧ a.2 ≤ 32*a.1.length+17 := by
  let xs := ResidualPath.encode p ++ tail
  have h : PathSlice.Starts s.n k xs := ⟨p,tail,rfl⟩
  obtain ⟨hn,ht,_⟩ := ChildBudget.prefix_cost s xs h rs
  have hb := (PlainTape.linear _ rs hn ht).2.2
  refine ⟨?_, ?_⟩
  · cases rs with
    | nil => rw [send, PlainTape.assembled_ok]; rfl
    | cons r rs =>
      simp only [send, ChildBatch.prefixWord, PathSlice.exact]
      exact PlainTape.attached p _ _
  · dsimp only [send]
    rw [PlainTape.assembled_ok]
    rw [PlainTape.assembled_ok] at hb
    exact hb

def run (k : ℕ) (s : Input) (xs : Bits) (h : PathSlice.Starts s.n k xs)
    (d : Fin s.n → ℤ) : Option Output := do
  let (rs,t) ← PlainProject.project s d
  let a := send k s xs h rs
  return (a.1,t+a.2)

theorem charge (s : Input) (d : Fin s.n → ℤ) :
    (PlainDirection.write s d).2 ≤
      40*EncodingSize.integerVector d + 8*PlainProject.sourceCost s + 13 := by
  have h := (PlainDirection.written s d).2.2.2.2
  rw [DirectionBits.length] at h
  have := PlainProject.paid s
  omega

theorem transfer (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
    (p : LiftPath.Path (n + 1) k) (tail : Bits) (d : Fin (n + 1) → ℤ)
    {rs : Queue k} {t : ℕ} (hr : AttachedFrontier.run A b p d = some (rs, t)) :
    ∃ w, run k ⟨m,n + 1,A,b⟩ (ResidualPath.encode p ++ tail) ⟨p,tail,rfl⟩ d =
      some (encode rs,w) ∧
      w ≤ 40*EncodingSize.integerVector d + 8*t + 32*(encode rs).length + 30 := by
  let s : Input := ⟨m,n + 1,A,b⟩
  rw [AttachedFrontier.run] at hr
  obtain ⟨⟨us,c⟩,hu,e⟩ := Option.bind_eq_some_iff.mp hr
  cases e
  have he : PathCarry.children s d = some (us,t) := hu
  rcases PlainProject.identical s d with ⟨_,hx⟩|⟨vs,j,hv,hx⟩
  · rw [he] at hx; contradiction
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (he.symm.trans hx))
  obtain ⟨hs,ht⟩ := sent s p tail us
  rw [hs] at ht
  have h := charge s d
  let a := send k s (ResidualPath.encode p ++ tail) ⟨p,tail,rfl⟩ us
  refine ⟨(PlainDirection.write s d).2+j+a.2,?_,?_⟩
  · unfold run
    rw [hv]
    rw [← hs]
    rfl
  · unfold a
    omega

theorem certified (n k : ℕ) : ∃ f : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
    (p : LiftPath.Path (n + 1) k) (tail : Bits), IsCompact (rational_matrix_polyhedron A b) →
    ∀ d : FlatDirectionCertificate (rational_matrix_polyhedron A b), ∃ rs w,
    run k ⟨m,n + 1,A,b⟩ (ResidualPath.encode p ++ tail) ⟨p,tail,rfl⟩ d.1 =
      some (encode rs,w) ∧
    (∀ r ∈ rs, r.ready ∧ r.s.n ≤ n) ∧ region rs = p.apply '' points A b ∧
    w + (encode rs).length ≤ f.eval (AttachedFrontier.input A b p d.1) := by
  obtain ⟨q,hq⟩ := AttachedFrontier.certified n
  refine ⟨40*X+8*q+33*(C (ResidualStorage.factor k)*q)+30, ?_⟩
  intro m A b p tail hc d
  obtain ⟨rs,t,hr,hready,he,hb⟩ := hq A b p hc d
  obtain ⟨w,hw,hu⟩ := transfer A b p tail d.1 hr
  refine ⟨rs,w,hw,hready,he,?_⟩
  have hl := (ResidualStorage.length rs).trans (Nat.mul_le_mul_left _
    (show storage rs ≤ q.eval (AttachedFrontier.input A b p d.1) by unfold storage; omega))
  have hi : EncodingSize.integerVector d.1 ≤ AttachedFrontier.input A b p d.1 := by
    unfold AttachedFrontier.input ProjectionPolynomial.size
    omega
  simp only [eval_add,eval_mul,eval_ofNat,eval_X,eval_C]
  omega

end FlatnessBits.PlainFrontier
