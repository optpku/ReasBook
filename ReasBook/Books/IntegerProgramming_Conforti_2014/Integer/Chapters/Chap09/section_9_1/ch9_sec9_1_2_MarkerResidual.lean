/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MarkerBalance
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_ResidualAnswer

namespace FlatnessBits.MarkerResidual
open Polynomial Columns FlatnessGeometry LiftPath BranchTape
variable {k : ℕ}


theorem capacity {d : ℕ} (D : Shape d) (a : Fin d → ℚ) (hd : d ≤ k) :
    MarkerEllipsoid.onTape k false (system D a) ⟨⟨d,d,D,a⟩,rfl,hd⟩ =
    MarkerEllipsoid.onTape d false (system D a) ⟨⟨d,d,D,a⟩,rfl,le_rfl⟩ := by
  let s : SystemReader.Input := ⟨d,d,D,a⟩
  exact (MarkerBalance.second s hd false).trans (MarkerBalance.second s le_rfl false).symm

theorem bounded (k : ℕ) : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (hn : n ≤ k),
    ∀ (C : Shape n) (a : Fin n → ℚ), IsUnit C.det →
    ∃ (c : FromReduction.Cert (E C a)) (t : ℕ),
      MarkerEllipsoid.onTape k false (system C a) ⟨⟨n,n,C,a⟩,rfl,hn⟩ = some (encodeSharp c,t) ∧
      (encodeSharp c).length < t ∧ t ≤ p.eval (system C a).length := by
  induction k with
  | zero =>
    obtain ⟨p,hp⟩ := MarkerEllipsoid.from_canonical 0
    refine ⟨p,?_⟩
    intro n hn
    obtain rfl := Nat.eq_zero_of_le_zero hn
    exact fun C a ↦ hp C a false
  | succ k ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := MarkerEllipsoid.from_canonical (k+1)
    refine ⟨p+q,?_⟩
    intro n hn C a hc
    rw [eval_add]
    rcases Nat.eq_or_lt_of_le hn with h|h
    · subst n
      obtain ⟨z,t,ht,hl,hb⟩ := hq C a false hc
      exact ⟨z,t,ht,hl,hb.trans (Nat.le_add_left _ _)⟩
    · obtain ⟨z,t,ht,hl,hb⟩ := hp (Nat.le_of_lt_succ h) C a hc
      refine ⟨z,t,?_,hl,hb.trans (Nat.le_add_right _ _)⟩
      rw [capacity C a hn,← capacity C a (Nat.le_of_lt_succ h)]
      exact ht


def Active (r : Residual k) := r.ready ∧ 0 < r.s.n

theorem legal (r : Residual k) (h : Active r) {xs : Bits} (e : r.ellipsoid = some xs) :
    MarkerHeader.Encoded k (RoutineRun.attach [] xs).1 := by
  obtain ⟨bs,hb,C,a,hC,_,_,hy,_⟩ := BranchResponse.emitted r h.1 h.2
  rw [e] at hb
  cases hb
  rw [RoutineRun.attached,List.nil_append,hy]
  exact ⟨⟨r.s.n,r.s.n,innerMatrix C,a⟩,rfl,r.path.dimension⟩

def answer (r : Residual k) (h : Active r) : Option (Bits × ℕ) :=
  match e : r.ellipsoid with
  | none => none
  | some xs => do
    let a := RoutineRun.attach [] xs
    let (zs,t) ← MarkerEllipsoid.onTape k false a.1 (legal r h e)
    let (bs,v) := RoutineRun.attach [] zs
    return (bs,a.2+t+v)

theorem emitted (r : Residual k) (h : Active r) {xs : Bits} (hx : r.ellipsoid = some xs)
    (hxs : MarkerHeader.Encoded k xs) :
    answer r h = (MarkerEllipsoid.onTape k false xs hxs).map
      (fun z ↦ (z.1,2*xs.length+2+z.2+(2*z.1.length+2))) := by
  rw [answer]
  split
  · rename_i he
    rw [hx] at he
    contradiction
  · rename_i bs he
    rw [hx] at he
    cases he
    simp only [RoutineRun.attached,List.nil_append,Option.bind_eq_bind,Option.pure_def,List.length_nil,Nat.zero_add]
    cases MarkerEllipsoid.onTape k false xs hxs <;> rfl

theorem transport (k : ℕ) : ∃ p : Polynomial ℕ, ∀ r : Residual k,
    ∀ h : Active r,
    ∃ (c : BranchResponse.Certificate r) (t : ℕ),
      answer r h = some (encodeCertificate c,t) ∧
      (encodeCertificate c).length < t ∧ t ≤ p.eval r.costSize := by
  obtain ⟨p,hp⟩ := bounded k
  refine ⟨2*X+3*p+4,?_⟩
  intro r h
  obtain ⟨hr,hn⟩ := h
  obtain ⟨xs,hx,C,a,hC,hin,hout,hy,_⟩ := BranchResponse.emitted r hr hn
  obtain ⟨c,t,ht,hl,hb⟩ := hp r.path.dimension _ a (innerMatrix_nonsingular hC)
  rw [← hy] at hb
  have hs : xs.length ≤ r.costSize := by
    rw [Residual.costSize,hx]
    exact (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)
  have hm := hb.trans (evalMono _ hs)
  refine ⟨liftCertificate hC hin hout c,2*xs.length+2+t+(2*(encodeSharp c).length+2),?_,?_,?_⟩
  · rw [encodeCertificate,liftCertificate_preserves_data]
    rw [emitted r _ hx ⟨⟨r.s.n,r.s.n,innerMatrix C,a⟩,hy,r.path.dimension⟩]
    subst xs
    rw [ht]
    rfl
  · rw [encodeCertificate,liftCertificate_preserves_data]
    change (encodeSharp c).length < _
    omega
  · rw [eval_add,eval_add,eval_mul,eval_mul,eval_X,eval_ofNat,eval_ofNat,eval_ofNat]
    omega

def visit (r : Residual k) (h : Active r) : Option (BranchStep.Result k × ℕ) := do
  let (ys,t) ← answer r h
  let (a,v) ← CertificateReader.read r.s.n ys
  let (y,w) ← BranchResponse.dispatch r a
  return (y,t+v+w)

open ResidualAnswer (progress)

theorem certified (k : ℕ) : ∃ p : Polynomial ℕ, ∀ r : Residual k,
    ∀ h : Active r,
    ∃ y t, visit r h = some (y,t) ∧ BranchStep.sound r y ∧ progress r y ∧
      t + BranchStep.payload y ≤ p.eval r.costSize := by
  obtain ⟨p,hp⟩ := transport k
  obtain ⟨q,hq⟩ := CertificateReader.certified
  obtain ⟨a,ha⟩ := BranchResponse.response k
  refine ⟨p+q.comp p+a,?_⟩
  intro r h
  obtain ⟨hr,hn⟩ := h
  obtain ⟨c,t,ht,hl,hb⟩ := hp r ⟨hr,hn⟩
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

end FlatnessBits.MarkerResidual
