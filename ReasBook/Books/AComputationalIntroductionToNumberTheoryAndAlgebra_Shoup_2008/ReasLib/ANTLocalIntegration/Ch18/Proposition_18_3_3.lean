/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_3_4
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.LinearAlgebra.Pi
@[expose] public section
open Polynomial
open scoped ENNReal
namespace ANTLocal.Ch18
noncomputable def normalizedLCM {F : Type*} [Field F] [DecidableEq F] (a b : F[X]) : F[X] :=
  let p := a*b/EuclideanDomain.gcd a b
  p*C p.leadingCoeff⁻¹
noncomputable def projectedFactor {F : Type*} [Field F] [DecidableEq F]
    (phi b : F[X]) : F[X] :=
  phi /ₘ (EuclideanDomain.gcd b phi*C (EuclideanDomain.gcd b phi).leadingCoeff⁻¹)
private theorem divided_complements {F : Type*} [Field F] {n x d c : F[X]}
    (hx : x ≠ 0) (hc : c ≠ 0) (h : n*x = d*c) : x ∣ d ↔ c ∣ n := by
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨k, mul_right_cancel₀ hx ?_⟩
    simpa only [mul_comm, mul_assoc, mul_left_comm] using h
  · rintro ⟨k, rfl⟩
    refine ⟨k, mul_right_cancel₀ hc ?_⟩
    simpa only [mul_comm, mul_assoc, mul_left_comm] using h.symm

private theorem normalizedLCM_dvd_iff {F : Type*} [Field F] [DecidableEq F] (a b d : F[X]) :
    normalizedLCM a b ∣ d ↔ a ∣ d ∧ b ∣ d := by
  let l := EuclideanDomain.lcm a b
  change l * C l.leadingCoeff⁻¹ ∣ d ↔ _
  rw [← EuclideanDomain.lcm_dvd_iff]
  change l * C l.leadingCoeff⁻¹ ∣ d ↔ l ∣ d
  by_cases he : l = 0
  · simp [he]
  · exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr he)))).mul_right_dvd

private theorem lcm_fold_spec {F : Type*} [Field F] [DecidableEq F] (xs : List F[X]) (a d : F[X]) :
    xs.foldl normalizedLCM a ∣ d ↔ a ∣ d ∧ ∀ b ∈ xs, b ∣ d := by
  induction xs generalizing a with
  | nil => simp
  | cons b xs ih =>
    rw [List.foldl_cons, ih, normalizedLCM_dvd_iff]
    simp only [List.mem_cons, forall_eq_or_imp, and_assoc]

private theorem lcm_fold_monic {F : Type*} [Field F] [DecidableEq F]
    (xs : List F[X]) (a p : F[X]) (hp : p ≠ 0) (ha : a.Monic)
    (hd : xs.foldl normalizedLCM a ∣ p) : (xs.foldl normalizedLCM a).Monic := by
  induction xs generalizing a with
  | nil => exact ha
  | cons b xs ih =>
    apply ih (normalizedLCM a b) _ hd
    let l := EuclideanDomain.lcm a b
    change (l * C l.leadingCoeff⁻¹).Monic
    apply monic_mul_leadingCoeff_inv
    intro hz
    have h := ((lcm_fold_spec xs (normalizedLCM a b) p).mp hd).1
    change l * C l.leadingCoeff⁻¹ ∣ p at h
    apply hp
    simpa [hz] using h

private theorem gcd_list_spec {F : Type*} [Field F] [DecidableEq F]
    (xs : List F[X]) (a d : F[X]) :
    d ∣ gcdFamily a xs ↔ d ∣ a ∧ ∀ b ∈ xs, d ∣ b := by
  induction xs generalizing a with
  | nil => simp [gcdFamily]
  | cons b xs ih =>
    change d ∣ gcdFamily (EuclideanDomain.gcd a b) xs ↔ _
    have hg : d ∣ EuclideanDomain.gcd a b ↔ d ∣ a ∧ d ∣ b :=
      ⟨fun h ↦ ⟨h.trans (EuclideanDomain.gcd_dvd_left _ _),h.trans (EuclideanDomain.gcd_dvd_right _ _)⟩,
        fun h ↦ EuclideanDomain.dvd_gcd h.1 h.2⟩
    rw [ih, hg]
    simp only [List.mem_cons, forall_eq_or_imp, and_assoc]

private theorem projection_complement {F : Type*} [Field F] [DecidableEq F]
    (p b d c : F[X]) (hp : p ≠ 0) (h : p=d*c) : projectedFactor p b ∣ d ↔ c ∣ b := by
  let a := EuclideanDomain.gcd b p
  let n := a * C a.leadingCoeff⁻¹
  have hap : a ∣ p := EuclideanDomain.gcd_dvd_right _ _
  have ha : a ≠ 0 := fun hz ↦ hp (zero_dvd_iff.mp (hz ▸ hap))
  have hu : IsUnit (C a.leadingCoeff⁻¹) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr ha)))
  have hn : n.Monic := monic_mul_leadingCoeff_inv ha
  have hnp : n ∣ p := hu.mul_right_dvd.mpr hap
  let x := projectedFactor p b
  have hnx : n * x = p := by
    change n * (p /ₘ n) = p
    rw [divByMonic_eq_div _ hn, EuclideanDomain.mul_div_cancel' hn.ne_zero hnp]
  have hx : x ≠ 0 := fun hz ↦ hp (by rw [← hnx,hz,mul_zero])
  have hc : c ≠ 0 := fun hz ↦ hp (by rw [h,hz,mul_zero])
  have hdv : c ∣ p := ⟨d, h.trans (mul_comm _ _)⟩
  change x ∣ d ↔ _
  rw [divided_complements hx hc (hnx.trans h)]
  change c ∣ a * C a.leadingCoeff⁻¹ ↔ _
  rw [hu.dvd_mul_right]
  exact ⟨fun hca ↦ dvd_trans hca (EuclideanDomain.gcd_dvd_left _ _), fun hcb ↦ EuclideanDomain.dvd_gcd hcb hdv⟩

theorem accumulated_projections_criterion {F : Type*} [Field F] [DecidableEq F]
    (phi : F[X]) (hphi : phi.Monic) (s : ℕ) (a : Fin s → Fin phi.natDegree → F) :
    (List.ofFn fun i ↦ projectedFactor phi (boundedPolynomial (a i))).foldl normalizedLCM 1=phi ↔
      IsUnit (gcdFamily phi (List.ofFn fun i ↦ boundedPolynomial (a i))) := by
  classical
  let bs := List.ofFn (fun i ↦ boundedPolynomial (a i))
  let fs := bs.map (projectedFactor phi)
  let l := fs.foldl normalizedLCM 1
  let G := gcdFamily phi bs
  change (List.ofFn fun i ↦ projectedFactor phi (boundedPolynomial (a i))).foldl normalizedLCM 1 = phi ↔ IsUnit G
  have hf : List.ofFn (fun i ↦ projectedFactor phi (boundedPolynomial (a i))) = fs := by
    simp [fs, bs, List.map_ofFn, Function.comp_def]
  rw [hf]
  change l = phi ↔ IsUnit G
  have spec (d c : F[X]) (hp : phi = d*c) : l ∣ d ↔ c ∣ G := by
    rw [lcm_fold_spec, gcd_list_spec]
    have hcp : c ∣ phi := ⟨d,hp.trans (mul_comm _ _)⟩
    simp [fs, List.mem_map, projection_complement phi _ d c hphi.ne_zero hp, hcp]
  have hl : l ∣ phi := (spec phi 1 (mul_one _).symm).mpr (one_dvd _)
  have hg : G ∣ phi := ((gcd_list_spec bs phi G).mp (dvd_refl _)).1
  have hm : l.Monic := lcm_fold_monic fs 1 phi hphi.ne_zero monic_one hl
  constructor
  · intro eq
    obtain ⟨d, hd⟩ := hg
    have he : phi = d*G := hd.trans (mul_comm _ _)
    have hl' : phi ∣ d := eq ▸ (spec d G he).mpr (dvd_refl _)
    have hd0 : d ≠ 0 := fun hz ↦ hphi.ne_zero (by rw [he,hz,zero_mul])
    have hh : G ∣ 1 := by
      apply (mul_dvd_mul_iff_left hd0).mp
      rwa [mul_one, ← he]
    exact isUnit_of_dvd_one hh
  · intro hG
    have hld := hl
    obtain ⟨c,hc⟩ := hl
    have hu := isUnit_of_dvd_unit ((spec l c hc).mp (dvd_refl _)) hG
    have hd : phi ∣ l := hc ▸ hu.mul_right_dvd.mpr (dvd_refl _)
    exact Polynomial.eq_of_monic_of_associated hm hphi (associated_of_dvd_dvd hld hd)

theorem uniform_surjective_linear_image {F : Type*} [Field F] [Fintype F]
    (ell m : ℕ) (sigma : (Fin ell → F) →ₗ[F] (Fin m → F))
    (h : Function.Surjective sigma) :
    (PMF.uniformOfFintype (Fin ell → F)).map sigma=PMF.uniformOfFintype (Fin m → F) := by
  classical
  let A := Fin ell → F
  let B := Fin m → F
  let K := {x : A // sigma x = 0}
  let sectionMap : B → A := fun b ↦ Classical.choose (h b)
  have sectionMap_spec (b : B) : sigma (sectionMap b) = b :=
    Classical.choose_spec (h b)
  let e : A ≃ B × K :=
    { toFun := fun x ↦
        (sigma x, ⟨x - sectionMap (sigma x), by simp [sectionMap_spec]⟩)
      invFun := fun y ↦ sectionMap y.1 + y.2.1
      left_inv := by
        intro x
        dsimp
        abel
      right_inv := by
        rintro ⟨b, k⟩
        apply Prod.ext
        · simp [sectionMap_spec, k.property]
        · apply Subtype.ext
          change sectionMap b + k.val - sectionMap (sigma (sectionMap b + k.val)) = k.val
          rw [map_add,sectionMap_spec,k.property,add_zero]
          abel }
  let k0 : K := ⟨0, map_zero sigma⟩
  letI : Nonempty K := ⟨k0⟩
  have he :
      (PMF.uniformOfFintype A).map e = PMF.uniformOfFintype (B × K) := by
    apply PMF.ext
    intro z
    rw [PMF.map_apply, tsum_eq_single (e.symm z)]
    · simp only [Equiv.apply_symm_apply, if_true, PMF.uniformOfFintype_apply]
      rw [Fintype.card_congr e]
    · intro x hx
      have hne : z ≠ e x := by
        intro hzx
        apply hx
        calc
          x = e.symm (e x) := (e.symm_apply_apply x).symm
          _ = e.symm z := congrArg e.symm hzx.symm
      simp [hne]
  have hfst :
      (PMF.uniformOfFintype (B × K)).map Prod.fst = PMF.uniformOfFintype B := by
    ext b
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single b]
    · simp only [PMF.uniformOfFintype_apply, if_true, Fintype.card_prod, Nat.cast_mul,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp)), mul_left_comm,
        ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp), mul_one]
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  calc
    (PMF.uniformOfFintype A).map sigma =
        (PMF.uniformOfFintype A).map (Prod.fst ∘ e) := by rfl
    _ = ((PMF.uniformOfFintype A).map e).map Prod.fst := by
      rw [PMF.map_comp]
    _ = (PMF.uniformOfFintype (B × K)).map Prod.fst := by rw [he]
    _ = PMF.uniformOfFintype B := hfst
end ANTLocal.Ch18
