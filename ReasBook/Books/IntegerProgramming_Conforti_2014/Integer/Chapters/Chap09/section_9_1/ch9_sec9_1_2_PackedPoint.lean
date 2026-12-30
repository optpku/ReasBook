/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_Retained

/-! The point branch receives the original path stack from the packet and
the coordinate stack left by the tag instruction. Only the path prefix
is consumed. The rest of the queue never enters the replay width. -/
namespace FlatnessBits.PackedPoint
open LiftPath Polynomial Retained
variable {k : ℕ}

def Valid (r : Residual k) (bs : Bits) := ∃ z : Fin r.s.n → ℤ, bs = vector z

theorem legal (r : Residual k) (z : Fin r.s.n → ℤ) : Valid r (vector z) := ⟨z,rfl⟩

theorem ready (r : Residual k) (stack : Raw r) {bs : Bits} (h : Valid r bs) :
    PathSlice.Valid r.s.n k stack.val bs := by
  obtain ⟨tail,ht⟩ := stack.property
  obtain ⟨z,hz⟩ := h
  exact ⟨r.path,tail,z,ht,hz⟩

def solve (r : Residual k) (stack : Raw r) (bs : Bits) (h : Valid r bs) : Bits × ℕ :=
  let a := PathSlice.replay r.s.n k stack.val bs (ready r stack h)
  let b := RoutineRun.attach [false] a.1
  (b.1,a.2+b.2)

noncomputable def limit (k : ℕ) : Polynomial ℕ :=
  4*((4*X+4+ReplayPack.budget k).comp (2*X))+3

theorem certified (r : Residual k) (stack : Raw r) (z : Fin r.s.n → ℤ) (h : Valid r (vector z)) :
    ∃ t, solve r stack (vector z) h = (TapeReplay.encode (some (r.path.apply z)),t) ∧
      (TapeReplay.encode (some (r.path.apply z))).length < t ∧
      t + EncodingSize.integerVector (r.path.apply z) ≤
        (limit k).eval (r.costSize+(vector z).length) := by
  obtain ⟨xs,tail,rfl⟩ := stack
  obtain ⟨u,hu,lu,bu⟩ := PathSlice.certified r.path tail z ⟨r.path,tail,z,rfl,rfl⟩
  let out := vector (r.path.apply z)
  refine ⟨u+(1+2*out.length+2),?_,?_,?_⟩
  · simp only [solve,hu,RoutineRun.attached];rfl
  · change (false::out).length < _
    rw [List.length_cons];omega
  · have hlen : (ReplayWords.input r.path z).length ≤ 2*(r.costSize+(vector z).length) := by
      rw [ReplayWords.input,List.length_append,ResidualPath.length,Residual.costSize];omega
    have g := bu.trans (evalMono _ hlen)
    have e : out.length = 2*EncodingSize.integerVector (r.path.apply z) := RestoreSize.vector_bits _
    change out.length < u at lu
    rw [limit,eval_add,eval_mul,eval_comp,eval_mul,eval_X,eval_ofNat,eval_ofNat,eval_ofNat]
    omega

theorem independence (r : Residual k) (a b : Raw r) (bs : Bits) (h : Valid r bs) :
    solve r a bs h = solve r b bs h := by
  obtain ⟨x,s,rfl⟩ := a
  obtain ⟨y,t,rfl⟩ := b
  obtain ⟨z,rfl⟩ := h
  have eq := (PathSlice.assembled r.path s z ⟨r.path,s,rfl⟩).trans
    (PathSlice.assembled r.path t z ⟨r.path,t,rfl⟩).symm
  have transfer : ∀ a b : Bits × ℕ, a = b →
      ∀ (ha : ReplayPack.Valid r.s.n k a.1) (hb : ReplayPack.Valid r.s.n k b.1),
      (let v := ReplayPack.run r.s.n k a.1 ha; (v.1,a.2+v.2)) =
      (let v := ReplayPack.run r.s.n k b.1 hb; (v.1,b.2+v.2)) := by
    intro a b e;subst b;intros;rfl
  have hr : PathSlice.replay r.s.n k (ResidualPath.encode r.path ++ s) (vector z)
        ⟨r.path,s,z,rfl,rfl⟩ =
      PathSlice.replay r.s.n k (ResidualPath.encode r.path ++ t) (vector z)
        ⟨r.path,t,z,rfl,rfl⟩ := transfer _ _ eq _ _
  simp only [solve,hr]

end FlatnessBits.PackedPoint
