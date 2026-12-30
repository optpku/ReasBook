/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordFlatness
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SolverQueue

/-! Exercise 9.10. Use the emitted inner ellipsoid at each residual
dimension. The polynomial is needed only in the proof. The execution
copies the input and answer, reads the certificate and dispatches it. -/
namespace FlatnessBits.ResidualAnswer
open Polynomial Columns FlatnessGeometry LiftPath BranchTape
variable {k : ℕ}

theorem bounded (k : ℕ) : ∃ p : Polynomial ℕ, ∀ {n : ℕ}, n ≤ k →
    ∀ (C : Shape n) (a : Fin n → ℚ), IsUnit C.det →
    ∃ (c : FromReduction.Cert (E C a)) (t : ℕ),
      WordEllipsoidInput.run (system C a) = some (encodeSharp c,t) ∧
      (encodeSharp c).length < t ∧ t ≤ p.eval (system C a).length := by
  induction k with
  | zero =>
    obtain ⟨p,hp⟩ := WordFlatness.from_bits 0
    refine ⟨p,?_⟩
    intro n hn
    obtain rfl := Nat.eq_zero_of_le_zero hn
    exact hp
  | succ k ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := WordFlatness.from_bits (k+1)
    refine ⟨p+q,?_⟩
    intro n hn C a hc
    rw [eval_add]
    rcases Nat.eq_or_lt_of_le hn with h|h
    · subst n
      obtain ⟨z,t,ht,hl,hb⟩ := hq C a hc
      exact ⟨z,t,ht,hl,hb.trans (Nat.le_add_left _ _)⟩
    · obtain ⟨z,t,ht,hl,hb⟩ := hp (Nat.le_of_lt_succ h) C a hc
      exact ⟨z,t,ht,hl,hb.trans (Nat.le_add_right _ _)⟩

def answer (r : Residual k) : Option (Bits × ℕ) := do
  let xs ← r.ellipsoid
  let (ys,u) := RoutineRun.attach [] xs
  let (zs,t) ← WordEllipsoidInput.run ys
  let (bs,v) := RoutineRun.attach [] zs
  return (bs,u+t+v)

theorem transport (k : ℕ) : ∃ p : Polynomial ℕ, ∀ r : Residual k,
    r.ready → 0 < r.s.n →
    ∃ (c : BranchResponse.Certificate r) (t : ℕ),
      answer r = some (encodeCertificate c,t) ∧
      (encodeCertificate c).length < t ∧ t ≤ p.eval r.costSize := by
  obtain ⟨p,hp⟩ := bounded k
  refine ⟨2*X+3*p+4,?_⟩
  intro r hr hn
  obtain ⟨xs,hx,C,a,hC,hin,hout,hy,_⟩ := BranchResponse.emitted r hr hn
  obtain ⟨c,t,ht,hl,hb⟩ := hp r.path.dimension _ a (innerMatrix_nonsingular hC)
  rw [← hy] at ht hb
  have hs : xs.length ≤ r.costSize := by
    rw [Residual.costSize,hx]
    exact (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)
  have hm := hb.trans (evalMono _ hs)
  refine ⟨liftCertificate hC hin hout c,2*xs.length+2+t+(2*(encodeSharp c).length+2),?_,?_,?_⟩
  · rw [encodeCertificate,liftCertificate_preserves_data]
    simp [answer,hx,RoutineRun.attached,ht]
    rfl
  · rw [encodeCertificate,liftCertificate_preserves_data]
    change (encodeSharp c).length < _
    omega
  · rw [eval_add,eval_add,eval_mul,eval_mul,eval_X,eval_ofNat,eval_ofNat,eval_ofNat]
    omega

def visit (r : Residual k) : Option (BranchStep.Result k × ℕ) := do
  let (ys,t) ← answer r
  let (a,v) ← CertificateReader.read r.s.n ys
  let (y,w) ← BranchResponse.dispatch r a
  return (y,t+v+w)

def progress (r : Residual k) (y : BranchStep.Result k) : Prop :=
  ∀ (rs ts : Queue k), live (r :: rs) → y = .next ts →
    live (ts ++ rs) ∧ BranchProgress.Move (r :: rs) (ts ++ rs) ∧
      FrontierWeight.total (ts ++ rs) < FrontierWeight.total (r :: rs)

theorem certified (k : ℕ) : ∃ p : Polynomial ℕ, ∀ r : Residual k,
    r.ready → 0 < r.s.n →
    ∃ y t, visit r = some (y,t) ∧ BranchStep.sound r y ∧ progress r y ∧
      t + BranchStep.payload y ≤ p.eval r.costSize := by
  obtain ⟨p,hp⟩ := transport k
  obtain ⟨q,hq⟩ := CertificateReader.certified
  obtain ⟨a,ha⟩ := BranchResponse.response k
  refine ⟨p+q.comp p+a,?_⟩
  intro r hr hn
  obtain ⟨c,t,ht,hl,hb⟩ := hp r hr hn
  obtain ⟨v,hv,hvb⟩ := hq (BranchResponse.data (r := r) c)
  obtain ⟨y,w,hw,hy,hwb⟩ := ha r hr hn c
  refine ⟨y,t+v+w,?_,hy,?_,?_⟩
  · rw [visit,ht]
    simp only [Option.bind_eq_bind,Option.bind_some]
    change CertificateReader.read r.s.n (encodeCertificate c) = some (BranchResponse.data (r := r) c, v) at hv
    rw [hv]
    simp only [Option.bind_some,hw,Option.pure_def]
  · intro rs ts h e
    subst y
    cases c with
    | inl z =>
      change BranchResponse.dispatch r (.inl z.1) = _ at hw
      rw [BranchResponse.dispatch] at hw
      cases hz : r.path.replay z.1 <;> simp [hz] at hw
    | inr d => exact BranchTape.advance h d hw
  · have hv' : v ≤ q.eval (p.eval r.costSize) :=
      hvb.trans (evalMono _ (hl.le.trans hb))
    rw [eval_add,eval_add,eval_comp]
    omega

end FlatnessBits.ResidualAnswer
