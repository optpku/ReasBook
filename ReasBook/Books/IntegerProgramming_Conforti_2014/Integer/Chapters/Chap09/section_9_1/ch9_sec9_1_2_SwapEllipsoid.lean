/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_SwapStop
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordFlatness
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MeterPrograms
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FieldSystem

/-! Both textbook representations of an ellipsoid. Reading the square
input, the regularity test and the inverse in image coordinates are
included in the subtotal for the corresponding call. -/
namespace FlatnessBits.SwapEllipsoid
open Columns Conforti96 Polynomial FlatnessGeometry
variable {n : ℕ}

def run (B : RationalBasis n) : Option (Change n × ℕ) := do
  let (xs,_,t) := SwapStop.run B
  let (V,[],u) ← MatrixWrite.decode n xs | none
  return (V,t+u)

theorem certified : ∃ p : Polynomial ℕ, ∀ {d : ℕ} (B : RationalBasis d),
    ∃ V t, run B = some (V,t) ∧ Checked.admissible B.basisMatrix V = true ∧
      t ≤ p.eval B.encodingSize := by
  obtain ⟨p,hp⟩ := SwapStop.certified
  refine ⟨3*p,?_⟩
  intro d B
  obtain ⟨V,s,t,hv,ht,hl,_,hb,hs,hf,_⟩ := hp B
  obtain ⟨hr,hu⟩ := MatrixWrite.read_cost V
  refine ⟨V,t+MatrixWrite.readCost V,?_,?_,?_⟩
  · simp [run,ht,hr]
  · exact (Checked.admissible_iff _ _).mpr ⟨B.2,hv,of_printed B V hv ⟨hs,hf⟩⟩
  · rw [eval_mul,eval_ofNat]
    omega

def solve (B : RationalBasis n) (a : Fin n → ℚ) : Option (Bits × ℕ) := do
  let (V,t) ← run B
  let (z,u) ← WordSingleChange.run B.basisMatrix a V
  return (z,t+u)

theorem ellipsoid (d : ℕ) : ∃ p : Polynomial ℕ, ∀ (B : RationalBasis d) (a : Fin d → ℚ),
    ∃ (c : FromReduction.Cert (E B.basisMatrix a)) (t : ℕ),
      solve B a = some (encodeSharp c,t) ∧ (encodeSharp c).length < t ∧
      t ≤ p.eval (rational_linear_system_encoding_size B.basisMatrix a) := by
  obtain ⟨p,hp⟩ := certified
  obtain ⟨q,hq⟩ := WordSingleChange.correct d
  refine ⟨p+q,?_⟩
  intro B a
  obtain ⟨V,t,ht,ha,hb⟩ := hp B
  obtain ⟨u,hu,bu⟩ := hq _ a V ha
  obtain ⟨hd,hv,hf⟩ := (Checked.admissible_iff _ _).mp ha
  obtain ⟨c,hc⟩ := FromReduction.solve_correct _ a _ V hd
    (Matrix.nonsing_inv_mul _ hv) (Matrix.mul_nonsing_inv _ hv) hf
  rw [hc] at hu
  refine ⟨c,t+u,by simp [solve,ht,hu],?_,?_⟩
  · obtain ⟨_,hw⟩ := WordPostBits.certified
    obtain ⟨v,hv',_⟩ := hw _ a _ V hd (Matrix.nonsing_inv_mul _ hv) (Matrix.mul_nonsing_inv _ hv) hf
    rw [hc] at hv'
    have len := WordEllipsoid.output_size _ _ _ _ hv'
    have he := WordUnimodularInverse.execution V hv
    simp [WordSingleChange.run,he,hv'] at hu
    omega
  · rw [eval_add]
    exact Nat.add_le_add (hb.trans (evalMono p (Nat.le_add_right _ _))) bu

open WordEllipsoid (regular unit regular_spec)
variable (C : Shape n) (a : Fin n → ℚ)

def displacement : Option (Bits × ℕ) :=
  let test := regular C
  if h : test.1 = true then do
    let (z,t) ← solve ⟨C,unit C h⟩ a
    return (z,test.2+t)
  else none

theorem singular (hc : C.det = 0) : displacement C a = none := by
  have h : (regular C).1 ≠ true := by simp [regular_spec,hc]
  rw [displacement,dif_neg h]

theorem displacement_spec (d : ℕ) : ∃ p : Polynomial ℕ, ∀ (D : Shape d) (b : Fin d → ℚ),
    IsUnit D.det → ∃ (c : FromReduction.Cert (E D b)) (t : ℕ),
      displacement D b = some (encodeSharp c,t) ∧ (encodeSharp c).length < t ∧
      t ≤ p.eval (rational_linear_system_encoding_size D b) := by
  obtain ⟨p,hp⟩ := WordEllipsoidCost.determinant d
  obtain ⟨q,hq⟩ := ellipsoid d
  refine ⟨p+q,?_⟩
  intro D b hd
  have h : (regular D).1 = true := by simp [regular_spec,isUnit_iff_ne_zero.mp hd]
  obtain ⟨c,t,ht,hl,hb⟩ := hq ⟨D,hd⟩ b
  refine ⟨c,(regular D).2+t,?_,hl.trans_le (Nat.le_add_left _ _),?_⟩
  · rw [displacement,dif_pos h,ht]; rfl
  · rw [eval_add]
    exact Nat.add_le_add ((hp D).trans (evalMono _ (Nat.le_add_right _ _))) hb

def image : Option (Bits × ℕ) := do
  let (D,t) ← WordShapeInverse.run C
  let (z,u) ← displacement D a
  return (z,t+u)

theorem image_spec (d : ℕ) : ∃ p : Polynomial ℕ, ∀ (D : Shape d) (b : Fin d → ℚ),
    IsUnit D.det → ∃ (c : FromReduction.Cert (rational_ellipsoid D b)) (t : ℕ),
      image D b = some (encodeSharp c,t) ∧ (encodeSharp c).length < t ∧
      t ≤ p.eval (rational_linear_system_encoding_size D b) := by
  obtain ⟨p,hp⟩ := WordShapeInverse.polynomial d
  obtain ⟨q,hq⟩ := displacement_spec d
  refine ⟨p+q.comp (p+X),?_⟩
  intro D b hd
  rw [image_eq_E_inv hd]
  obtain ⟨c,t,ht,hl,hb⟩ := hq D⁻¹ b (Matrix.isUnit_nonsing_inv_det D hd)
  refine ⟨c,WordShapeInverse.cost D+t,?_,hl.trans_le (Nat.le_add_left _ _),?_⟩
  · simp [image,WordShapeInverse.execution D hd,Checked.inverse_q D hd,ht]
  · have hm := (hp D hd).trans (evalMono p (show rational_matrix_encoding_size D ≤
        rational_linear_system_encoding_size D b from Nat.le_add_right _ _))
    rw [Checked.inverse_q D hd] at hm
    rw [eval_add,eval_comp,eval_add,eval_X]
    exact Nat.add_le_add ((Nat.le_add_right _ _).trans hm) (hb.trans (evalMono q
      (Nat.add_le_add ((Nat.le_add_left _ _).trans hm) (Nat.le_add_left _ _))))

def input (mode : Bool) (xs : Bits) : Option (Bits × ℕ) := do
  let (s,t) ← CanonicalInput.decode xs
  if h : s.n = s.m then
    let D : Shape s.m := h ▸ s.A
    let (y,u) ← if mode then image D s.b else displacement D s.b
    return (y,t+u)
  else none

def region (mode : Bool) := if mode then rational_ellipsoid C a else E C a

theorem from_bits (d : ℕ) : ∃ p : Polynomial ℕ, ∀ (D : Shape d) (b : Fin d → ℚ)
    (mode : Bool), IsUnit D.det → ∃ (c : FromReduction.Cert (region D b mode)) (t : ℕ),
      input mode (system D b) = some (encodeSharp c,t) ∧ (encodeSharp c).length < t ∧
      t ≤ p.eval (system D b).length := by
  obtain ⟨p,hp⟩ := WordEllipsoidInput.polynomial d
  obtain ⟨q,hq⟩ := displacement_spec d
  obtain ⟨r,hr⟩ := image_spec d
  refine ⟨p+(q+r),?_⟩
  intro D b mode hd
  have hs := (size_bounds D b).1
  have h := (hp D b).trans (evalMono p hs)
  rw [eval_add,eval_add]
  cases mode with
  | false =>
    obtain ⟨c,t,ht,hl,hb⟩ := hq D b hd
    refine ⟨c,WordEllipsoidInput.cost D b+t,?_,hl.trans_le (Nat.le_add_left _ _),
      Nat.add_le_add h ((hb.trans (evalMono q hs)).trans (Nat.le_add_right _ _))⟩
    simp [input,WordEllipsoidInput.checked,ht]
    rfl
  | true =>
    obtain ⟨c,t,ht,hl,hb⟩ := hr D b hd
    refine ⟨c,WordEllipsoidInput.cost D b+t,?_,hl.trans_le (Nat.le_add_left _ _),
      Nat.add_le_add h ((hb.trans (evalMono r hs)).trans (Nat.le_add_left _ _))⟩
    simp [input,WordEllipsoidInput.checked,ht]
    rfl

def onTape (mode : Bool) (xs : Bits) (hx : FieldSystem.Encoded xs) : Option (Bits × ℕ) := do
  let (s,t) := FieldSystem.decode xs hx
  if h : s.n = s.m then
    let D : Shape s.m := h ▸ s.A
    let (y,u) ← if mode then image D s.b else displacement D s.b
    return (y,t+u)
  else none

theorem read_back {d : ℕ} (D : Shape d) (b : Fin d → ℚ) (h : FieldSystem.Encoded (system D b)) :
    FieldSystem.decode (system D b) h = (⟨d,d,D,b⟩,FieldSystem.ticks ⟨d,d,D,b⟩) :=
  (FieldSystem.certified ⟨d,d,D,b⟩).1

theorem from_canonical (d : ℕ) : ∃ p : Polynomial ℕ, ∀ (D : Shape d) (b : Fin d → ℚ)
    (mode : Bool), IsUnit D.det → ∃ (c : FromReduction.Cert (region D b mode)) (t : ℕ),
      onTape mode (system D b) ⟨⟨d,d,D,b⟩,rfl⟩ = some (encodeSharp c,t) ∧ (encodeSharp c).length < t ∧
      t ≤ p.eval (system D b).length := by
  obtain ⟨q,hq⟩ := displacement_spec d
  obtain ⟨r,hr⟩ := image_spec d
  refine ⟨14*X+(q+r),?_⟩
  intro D b mode hd
  have hs := (size_bounds D b).1
  have h := FieldSystem.linear ⟨d,d,D,b⟩
  rw [eval_add,eval_add,eval_mul,eval_ofNat,eval_X]
  cases mode with
  | false =>
    obtain ⟨c,t,ht,hl,hb⟩ := hq D b hd
    refine ⟨c,FieldSystem.ticks ⟨d,d,D,b⟩+t,?_,hl.trans_le (Nat.le_add_left _ _),
      Nat.add_le_add h ((hb.trans (evalMono q hs)).trans (Nat.le_add_right _ _))⟩
    rw [onTape,read_back]
    simp only [Bool.false_eq_true,if_false]
    rw [ht]
    rfl
  | true =>
    obtain ⟨c,t,ht,hl,hb⟩ := hr D b hd
    refine ⟨c,FieldSystem.ticks ⟨d,d,D,b⟩+t,?_,hl.trans_le (Nat.le_add_left _ _),
      Nat.add_le_add h ((hb.trans (evalMono r hs)).trans (Nat.le_add_left _ _))⟩
    rw [onTape,read_back]
    simp only [if_true]
    rw [ht]
    rfl

end FlatnessBits.SwapEllipsoid

namespace FlatnessBits.SwapFlatness
open Columns Polynomial FlatnessGeometry
def Ready (r : Option (Option (Bits × ℕ) × ℕ)) :=
  ∀ (y : Bits) (c t : ℕ), r = some (some (y,c),t) → FieldSystem.Encoded y

theorem ready (xs : Bits) : Ready (MeterRounding.run xs) := by
  intro y c t e
  have h := e
  simp only [MeterRounding.run,Option.bind_eq_bind] at h
  obtain ⟨⟨s,u⟩,hcs,_⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m,n,A,b⟩ := s
  rw [CanonicalInput.sound _ _ _ hcs,SystemReader.Input.encode] at e
  obtain ⟨_,_,hp⟩ := MeterRounding.textbook n
  obtain ⟨ans,v,hv,_,ha⟩ := hp A b
  rw [e] at hv
  cases hv
  obtain ⟨⟨C,a,hc,hin,hout,rfl,_⟩,_⟩ := ha
  exact ⟨⟨n,n,innerMatrix C,a⟩,rfl⟩

def complete (r : Option (Option (Bits × ℕ) × ℕ)) (h : Ready r) : Option (Bits × ℕ) :=
  match r with
  | some (some (y,c),t) => do
    let a := RoutineRun.attach [] y
    let (z,v) ← SwapEllipsoid.onTape false a.1 (by
      simp only [a,RoutineRun.attached,List.nil_append]
      exact h y c t rfl)
    return (z,t+a.2+v)
  | _ => none

def run (xs : Bits) := complete (MeterRounding.run xs) (ready xs)

theorem finish {xs : Bits} {y : Bits} {c t : ℕ}
    (h : MeterRounding.run xs = some (some (y,c),t)) (hy : FieldSystem.Encoded y) :
    run xs = (SwapEllipsoid.onTape false y hy).map
      (fun z ↦ (z.1,t+(2*y.length+2)+z.2)) := by
  suffices ∀ g : Ready (MeterRounding.run xs),
      complete (MeterRounding.run xs) g = (SwapEllipsoid.onTape false y hy).map
      (fun z ↦ (z.1,t+(2*y.length+2)+z.2)) from this (ready xs)
  rw [h]
  intro g
  simp [complete,RoutineRun.attached]
  cases SwapEllipsoid.onTape false y hy <;> rfl

theorem certified (d : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ),
    (interior (rational_matrix_polyhedron A b)).Nonempty →
    IsCompact (rational_matrix_polyhedron A b) →
    ∃ (c : Sum (IntegralPointCertificate (rational_matrix_polyhedron A b))
        (FlatDirectionCertificate (rational_matrix_polyhedron A b))) (t : ℕ),
      run (system A b) = some (encodeCertificate c,t) ∧
      (encodeCertificate c).length < t ∧
      t ≤ p.eval (rational_linear_system_encoding_size A b) := by
  obtain ⟨p,_,hp⟩ := MeterRounding.textbook d
  obtain ⟨q,hq⟩ := SwapEllipsoid.from_canonical d
  refine ⟨2*p+2+q.comp p,?_⟩
  intro m A b hi hk
  obtain ⟨ans,t,ht,hb,ha⟩ := hp A b
  cases ans with
  | none => exact (ha ⟨hi,hk⟩).elim
  | some r =>
    obtain ⟨y,i⟩ := r
    obtain ⟨⟨C,a,hc,hin,hout,rfl,_⟩,_⟩ := ha
    obtain ⟨c,v,hv,hl,hv'⟩ := hq _ a false (innerMatrix_nonsingular hc)
    refine ⟨liftCertificate hc hin hout c,t+(2*(system (innerMatrix C) a).length+2)+v,?_,?_,?_⟩
    · rw [encodeCertificate,liftCertificate_preserves_data]
      rw [finish ht ⟨⟨d,d,innerMatrix C,a⟩,rfl⟩,hv]
      rfl
    · rw [encodeCertificate,liftCertificate_preserves_data]
      change (encodeSharp c).length < _
      omega
    · change t+(system (innerMatrix C) a).length ≤ _ at hb
      rw [eval_add,eval_add,eval_mul,eval_ofNat,eval_comp]
      exact Nat.add_le_add (by omega)
        (hv'.trans (evalMono q ((Nat.le_add_left _ _).trans hb)))

end FlatnessBits.SwapFlatness
