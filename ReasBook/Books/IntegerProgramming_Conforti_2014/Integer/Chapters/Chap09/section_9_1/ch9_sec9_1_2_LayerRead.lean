/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerDirection

/-! The computed certificate may contain nonminimal signed magnitudes.
Reading extra digits changes only the initial charge of the branch. -/
namespace FlatnessBits.LayerReturn
open SystemReader LayerFeed
variable {n k : ℕ}

theorem read (d : Fin n → ℤ) {xs : Bits} {u : ℕ}
    (h : ReadSystem.many CompactSigned.int n xs = some (d, [], u)) :
    2*u = 3*xs.length+2*n := by
  have hx : TagReader.interpret n (true::xs) = some (.inr d,3+u) := by
    rw [CompactSigned.int_eq] at h
    rw [TagReader.same, CertificateReader.read, CertificateReader.header_spec]
    simp only [Option.bind_eq_bind,Option.bind_some,h]
    rfl
  have ht := TagReader.measured hx
  rw [List.length_cons] at ht
  omega

def rest (s : Input) (raw : Bits) (h : PathSlice.Starts s.n k raw) (d : Fin s.n → ℤ) :=
  feed (@ReturnControl.expand driver s d) (@ReturnControl.batch driver k s raw h)

private theorem shifted {α β : Type} (x : Option (α × ℕ)) (f : α → Option (β × ℕ)) (i : ℕ) :
    (do
      let (a,t) ← x
      return ← (f a).map fun z ↦ (z.1, i+t+z.2) : Option (β × ℕ)) = pay i (feed x f) := by
  rcases x with _|⟨a,t⟩
  · rfl
  simp only [Option.bind_eq_bind,Option.bind_some,feed,pay_add]
  rcases f a with _|⟨b,u⟩ <;> rfl

theorem split (s : Input) (raw : Bits) (h : PathSlice.Starts s.n k raw)
    (d : Fin s.n → ℤ) {xs : Bits} {u : ℕ}
    (hu : ReadSystem.many CompactSigned.int s.n xs = some (d, [], u)) :
    @ReturnControl.direction driver k s raw h xs = pay (u+2) (rest s raw h d) := by
  simp only [ReturnControl.direction,hu,Option.bind_eq_bind,Option.bind_some,
    TagReader.end_test,↓reduceIte,rest]
  exact shifted (@ReturnControl.expand driver s d) (@ReturnControl.batch driver k s raw h) (u+2)

theorem padding (s : Input) (raw : Bits) (h : PathSlice.Starts s.n k raw)
    (d : Fin s.n → ℤ) {xs : Bits} {u : ℕ}
    (hu : ReadSystem.many CompactSigned.int s.n xs = some (d, [], u))
    {y : Sum Bits Bits} {t : ℕ}
    (ht : @ReturnControl.direction driver k s raw h (vector d) = some (y, t)) :
    ∃ v, @ReturnControl.direction driver k s raw h xs = some (y,v) ∧
      2*v+3*(vector d).length = 2*t+3*xs.length := by
  obtain ⟨w,hw,_⟩ := CertificateReader.body d
  rw [← CompactSigned.int_eq] at hw
  rw [split s raw h d hw] at ht
  rw [split s raw h d hu]
  obtain ⟨⟨z,i⟩,hz,he⟩ := Option.map_eq_some_iff.mp ht
  cases he
  have ha := read d hu
  have hb := read d hw
  rw [hz]
  exact ⟨u+2+i,rfl,by omega⟩

theorem rejected (s : Input) (raw : Bits) (h : PathSlice.Starts s.n k raw)
    (xs : Bits) (bad : ∀ d t, ReadSystem.many CompactSigned.int s.n xs ≠ some (d, [], t)) :
    @ReturnControl.direction driver k s raw h xs = none := by
  unfold ReturnControl.direction
  rcases he : ReadSystem.many CompactSigned.int s.n xs with _|⟨d,_|⟨b,bs⟩,t⟩
  · rfl
  · exact (bad d t he).elim
  simp [TagReader.end_test]

open Polynomial LiftPath BranchSearch LayerSlices
open FrontierFinish (region)

/-- Even when the caller supplied redundant magnitude bits, all
post-reading work and the exact return bytes remain unchanged. -/
theorem accepted (n k : ℕ) : ∃ f : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ)
    (p : LiftPath.Path (n + 1) k) (tail : Bits),
    IsCompact (rational_matrix_polyhedron A b) →
    ∀ d : FlatDirectionCertificate (rational_matrix_polyhedron A b),
    let s : Input := ⟨m,n + 1,A,b⟩
    let raw := ResidualPath.encode p ++ tail
    let h : PathSlice.Starts s.n k raw := ⟨p,tail,rfl⟩
    ∃ rs y t, @ReturnControl.direction driver k s raw h (vector d.1) = some (y,t) ∧
      LayerImages.ready rs ∧ distinct rs ∧ region rs = points A b ∧
      rs.length ≤ ProjectedLayers.cap n ∧ Result n (rs.map (PathJoin.attach p)) y ∧
      ∀ xs u, ReadSystem.many CompactSigned.int s.n xs = some (d.1,[],u) →
      ∃ v, @ReturnControl.direction driver k s raw h xs = some (y,v) ∧
        2*v + 3*(vector d.1).length = 2*t + 3*xs.length ∧
        v + (QueueReturn.wire y).length ≤ f.eval (AttachedFrontier.input A b p d.1) +
          2*xs.length := by
  obtain ⟨f,hf⟩ := certified n k
  refine ⟨f,?_⟩
  intro m A b p tail hp d s raw h
  obtain ⟨rs,y,t,ht,hr,hd,he,hl,hc,_,hy,_,hb⟩ := hf A b p tail hp d
  refine ⟨rs,y,t,ht,hr,hd,he,hl.trans hc,hy,?_⟩
  intro xs u hu
  obtain ⟨v,hv,eq⟩ := padding s raw h d.1 hu ht
  exact ⟨v,hv,eq,by omega⟩

end FlatnessBits.LayerReturn
