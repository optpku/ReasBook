/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LiveEntry
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_HaltFront

/- A single dimension cap may be used throughout a descending search.
   Increasing the cap leaves both the output and the executed count unchanged. -/
namespace FlatnessBits.SharedDimension
open SystemReader Polynomial Columns FlatnessGeometry
variable {k : ℕ}

theorem sameShape (s : Input) (hk : s.n ≤ k) (mode : Bool) :
    HaltEllipsoid.onTape k mode s.encode ⟨s,rfl,hk⟩ =
    HaltEllipsoid.onTape s.n mode s.encode ⟨s,rfl,le_rfl⟩ := by
  rw [HaltEllipsoid.onTape_eq,MarkerBalance.second s hk,MarkerBalance.second s le_rfl]

theorem sameSearch (s : Input) (hk : s.n ≤ k) :
    LiveEntry.run k s.encode ⟨s,rfl,hk⟩ =
    LiveEntry.run s.n s.encode ⟨s,rfl,le_rfl⟩ := by
  simp only [LiveEntry.run,DirectHeader.decoded s k hk,DirectHeader.decoded s s.n le_rfl]

theorem sameFront (s : Input) (hk : s.n ≤ k) :
    HaltFront.run k s.encode ⟨s,rfl,hk⟩ =
    HaltFront.run s.n s.encode ⟨s,rfl,le_rfl⟩ := by
  rw [HaltFront.run_eq,MarkerFront.run,MarkerFront.run]
  have e : MarkerFront.read k s.encode ⟨s,rfl,hk⟩ =
      MarkerFront.read s.n s.encode ⟨s,rfl,le_rfl⟩ := by
    rw [MarkerFront.equal s k hk,MarkerFront.equal s s.n le_rfl]
  suffices ∀ a b (h : a = b) (ha : MarkerFront.Ready k a) (hb : MarkerFront.Ready s.n b),
      MarkerFront.complete k a ha = MarkerFront.complete s.n b hb from this _ _ e _ _
  rintro (_ | ⟨(_ | ⟨y,c⟩),t⟩) _ rfl ha hb
  · rfl
  · rfl
  obtain ⟨w,rfl,hw⟩ := hb _ _ _ rfl
  simp only [MarkerFront.complete,RoutineRun.attached,List.nil_append]
  have he := (MarkerBalance.second w (hw.trans hk) false).trans
    (MarkerBalance.second w hw false).symm
  rw [he]

def Bounds (d : ℕ) (p : Polynomial ℕ) : Prop :=
  (∀ {m : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ),
    ∃ a t, LiveEntry.run d (system A b) ⟨⟨m,d,A,b⟩,rfl,le_rfl⟩ =
      some (TapeReplay.encode a,t) ∧ TapeEnd.valid A b a ∧ (TapeReplay.encode a).length < t ∧
      t + (TapeReplay.encode a).length ≤ p.eval (rational_linear_system_encoding_size A b)) ∧
  (∀ {m : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ),
    (interior (rational_matrix_polyhedron A b)).Nonempty →
    IsCompact (rational_matrix_polyhedron A b) →
    ∃ (c : Sum (IntegralPointCertificate (rational_matrix_polyhedron A b))
        (FlatDirectionCertificate (rational_matrix_polyhedron A b))) (t : ℕ),
      HaltFront.run d (system A b) ⟨⟨m,d,A,b⟩,rfl,le_rfl⟩ = some (encodeCertificate c,t) ∧
      (encodeCertificate c).length < t ∧ t ≤ p.eval (rational_linear_system_encoding_size A b)) ∧
  (∀ (D : Shape d) (b : Fin d → ℚ) (mode : Bool), IsUnit D.det →
    ∃ (c : FromReduction.Cert (SwapEllipsoid.region D b mode)) (t : ℕ),
      HaltEllipsoid.onTape d mode (system D b) ⟨⟨d,d,D,b⟩,rfl,le_rfl⟩ =
        some (encodeSharp c,t) ∧ (encodeSharp c).length < t ∧
        t ≤ p.eval (rational_linear_system_encoding_size D b))

theorem lift {d : ℕ} {p q : Polynomial ℕ} (hp : Bounds d p)
    (he : ∀ l, p.eval l ≤ q.eval l) : Bounds d q := by
  refine ⟨?_,?_,?_⟩
  · intro m A b
    obtain ⟨a,t,h,v,s,e⟩ := hp.1 A b
    exact ⟨a,t,h,v,s,e.trans (he _)⟩
  · intro m A b hi hc
    obtain ⟨c,t,h,s,e⟩ := hp.2.1 A b hi hc
    exact ⟨c,t,h,s,e.trans (he _)⟩
  · intro D b mode hd
    obtain ⟨c,t,h,s,e⟩ := hp.2.2 D b mode hd
    exact ⟨c,t,h,s,e.trans (he _)⟩

theorem atDimension (d : ℕ) : ∃ p, Bounds d p := by
  obtain ⟨p,hp⟩ := LiveEntry.direct d
  obtain ⟨q,hq⟩ := HaltFront.certified d
  obtain ⟨r,hr⟩ := HaltEllipsoid.from_canonical d
  refine ⟨p+q+r.comp (5*X+C (2*d.size+2)),?_,?_,?_⟩
  · intro m A b
    obtain ⟨a,t,h,v,s,e⟩ := hp A b
    refine ⟨a,t,h,v,s,?_⟩
    rw [eval_add,eval_add]
    omega
  · intro m A b hi hc
    obtain ⟨c,t,h,s,e⟩ := hq A b hi hc
    refine ⟨c,t,h,s,?_⟩
    rw [eval_add,eval_add]
    omega
  · intro D b mode hd
    obtain ⟨c,t,h,s,e⟩ := hr D b mode hd
    refine ⟨c,t,h,s,?_⟩
    rw [eval_add,eval_comp]
    refine (e.trans (evalMono r ?_)).trans (Nat.le_add_left _ _)
    rw [eval_add,eval_mul,eval_X,eval_C,eval_ofNat]
    have := (size_bounds D b).2
    omega

theorem uniform (k : ℕ) : ∃ p, ∀ d ≤ k, Bounds d p := by
  induction k with
  | zero =>
    obtain ⟨p,hp⟩ := atDimension 0
    exact ⟨p,fun d h ↦ (Nat.eq_zero_of_le_zero h).symm ▸ hp⟩
  | succ k ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := atDimension (k+1)
    refine ⟨p+q,?_⟩
    intro d hd
    rcases Nat.eq_or_lt_of_le hd with e|e
    · subst d; exact lift hq (fun l ↦ by rw [eval_add];omega)
    · exact lift (hp d (by omega)) (fun l ↦ by rw [eval_add];omega)

end FlatnessBits.SharedDimension
