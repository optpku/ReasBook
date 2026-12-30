/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MarkerEllipsoid
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FieldFront

namespace FlatnessBits.MarkerFront
open SystemReader Polynomial FlatnessGeometry
open FieldFront (first original shifted)

def read (k : ℕ) (xs : Bits) (h : MarkerHeader.Encoded k xs) :=
  let z := DirectHeader.systemInput k xs h
  first z.1 z.2

theorem equal (a : Input) (k : ℕ) (hk : a.n ≤ k) :
    read k a.encode ⟨a,rfl,hk⟩ = first a (MarkerHeader.cost a) := by
  rw [read,DirectHeader.decoded a k hk]

def Ready (k : ℕ) (r : Option (Option (Bits × ℕ) × ℕ)) :=
  ∀ (y : Bits) (c t : ℕ), r = some (some (y,c),t) → MarkerHeader.Encoded k y

theorem ready (k : ℕ) (xs : Bits) (h : MarkerHeader.Encoded k xs) :
    Ready k (read k xs h) := by
  obtain ⟨a,rfl,hk⟩ := h
  intro y c t e
  rw [equal a k hk] at e
  obtain ⟨u,hu⟩ := original a
  obtain ⟨w,hw,_⟩ := shifted a _ u e
  have hrun := hu.trans hw
  obtain ⟨m,n,A,b⟩ := a
  rw [Input.encode] at hrun
  obtain ⟨_,_,hp⟩ := MeterRounding.textbook n
  obtain ⟨ans,v,hv,_,ha⟩ := hp A b
  rw [hrun] at hv
  cases hv
  obtain ⟨⟨C,z,hc,hin,hout,rfl,_⟩,_⟩ := ha
  exact ⟨⟨n,n,innerMatrix C,z⟩,rfl,hk⟩

def complete (k : ℕ) (r : Option (Option (Bits × ℕ) × ℕ)) (h : Ready k r) : Option (Bits × ℕ) :=
  match r with
  | some (some (y,c),t) => do
    let a := RoutineRun.attach [] y
    let (z,v) ← MarkerEllipsoid.onTape k false a.1 (by
      simp only [a,RoutineRun.attached,List.nil_append]
      exact h y c t rfl)
    return (z,t+a.2+v)
  | _ => none

def run (k : ℕ) (xs : Bits) (h : MarkerHeader.Encoded k xs) := complete k (read k xs h) (ready k xs h)

theorem again {k : ℕ} {xs : Bits} (h : MarkerHeader.Encoded k xs) {y : Bits} {c t : ℕ}
    (e : read k xs h = some (some (y,c),t)) (hy : MarkerHeader.Encoded k y) :
    run k xs h = (MarkerEllipsoid.onTape k false y hy).map
      (fun z ↦ (z.1,t+(2*y.length+2)+z.2)) := by
  suffices ∀ g : Ready k (read k xs h),
      complete k (read k xs h) g = (MarkerEllipsoid.onTape k false y hy).map
      (fun z ↦ (z.1,t+(2*y.length+2)+z.2)) from this (ready k xs h)
  rw [e]
  intro g
  simp [complete,RoutineRun.attached]
  cases MarkerEllipsoid.onTape k false y hy <;> rfl

theorem certified (d : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ),
    (interior (rational_matrix_polyhedron A b)).Nonempty →
    IsCompact (rational_matrix_polyhedron A b) →
    ∃ (c : Sum (IntegralPointCertificate (rational_matrix_polyhedron A b))
        (FlatDirectionCertificate (rational_matrix_polyhedron A b))) (t : ℕ),
      run d (system A b) ⟨⟨m,d,A,b⟩,rfl,le_rfl⟩ = some (encodeCertificate c,t) ∧
      (encodeCertificate c).length < t ∧
      t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p,_,hp⟩ := MeterRounding.textbook d
  obtain ⟨q,hq⟩ := MarkerEllipsoid.from_canonical d
  refine ⟨2*p+2+q.comp p+(15*(5*X+C (2*d.size+2))),?_⟩
  intro m A b hi hk
  obtain ⟨ans,t,ht,hb,ha⟩ := hp A b
  cases ans with
  | none => exact (ha ⟨hi,hk⟩).elim
  | some r =>
    obtain ⟨y,i⟩ := r
    obtain ⟨⟨C,a,hc,hin,hout,rfl,_⟩,_⟩ := ha
    obtain ⟨c,v,hv,hl,hv'⟩ := hq _ a false (innerMatrix_nonsingular hc)
    let a₀ : Input := ⟨m,d,A,b⟩
    obtain ⟨u,hu⟩ := original a₀
    obtain ⟨w,hw,ew⟩ := shifted a₀ u (MarkerHeader.cost a₀) (hu.symm.trans ht)
    have hm := (equal a₀ d le_rfl).trans hw
    refine ⟨liftCertificate hc hin hout c,w+(2*(system (innerMatrix C) a).length+2)+v,?_,?_,?_⟩
    · rw [encodeCertificate,liftCertificate_preserves_data]
      change run d a₀.encode ⟨a₀,rfl,le_rfl⟩ = _
      rw [again _ hm ⟨⟨d,d,innerMatrix C,a⟩,rfl,le_rfl⟩,hv]
      rfl
    · rw [encodeCertificate,liftCertificate_preserves_data]
      change (encodeSharp c).length < _
      omega
    · change t+(system (innerMatrix C) a).length ≤ _ at hb
      have hs : MarkerHeader.cost a₀ ≤ 15*(5*rational_linear_system_encoding_size A b + 2*d.size+2) :=
        (MarkerLimit.input a₀).trans (Nat.mul_le_mul_left _ (size_bounds A b).2)
      have hq' := hv'.trans (evalMono q ((Nat.le_add_left _ _).trans hb))
      simp only [eval_add,eval_mul,eval_X,eval_C,eval_ofNat,eval_comp]
      omega

end FlatnessBits.MarkerFront
