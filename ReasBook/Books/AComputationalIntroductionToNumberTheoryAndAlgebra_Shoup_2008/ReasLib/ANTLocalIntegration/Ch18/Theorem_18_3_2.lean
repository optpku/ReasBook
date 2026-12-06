/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_3_4
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
@[expose] public section
namespace ANTLocal.Ch18.Theorem_18_3_2
theorem comparison {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (phi : Polynomial F) (s : ℕ) :
    ANTLocal.Ch18.lambdaDegree (F := F) phi.natDegree s ≤ ANTLocal.Ch18.lambdaPhi phi s := by
      classical
      have hmono : ∀ (polys : List (Polynomial F)) (a b : Polynomial F),
          a ∣ b → ANTLocal.Ch18.gcdFamily a polys ∣ ANTLocal.Ch18.gcdFamily b polys := by
        intro polys
        induction polys with
        | nil =>
            intro a b hab
            exact hab
        | cons p ps ih =>
            intro a b hab
            change ANTLocal.Ch18.gcdFamily (EuclideanDomain.gcd a p) ps ∣
              ANTLocal.Ch18.gcdFamily (EuclideanDomain.gcd b p) ps
            apply ih
            exact EuclideanDomain.dvd_gcd
              (dvd_trans (EuclideanDomain.gcd_dvd_left a p) hab)
              (EuclideanDomain.gcd_dvd_right a p)
      unfold ANTLocal.Ch18.lambdaDegree ANTLocal.Ch18.lambdaPhi
      apply div_le_div_of_nonneg_right
      · apply Nat.cast_le.mpr
        apply Finset.card_le_card
        intro a ha
        rcases Finset.mem_filter.mp ha with ⟨ha, hu⟩
        apply Finset.mem_filter.mpr
        refine ⟨ha, ?_⟩
        have hd := hmono
          (List.ofFn fun i => ANTLocal.Ch18.boundedPolynomial (a i))
          phi 0 (dvd_zero phi)
        apply isUnit_of_dvd_unit <;> assumption
      · exact pow_nonneg (Nat.cast_nonneg _) _
/-- Printed Theorem 18.4. The final term accounts for the all-zero tuple
in the partition by the normalized gcd. -/
theorem exact_coprimality_probability {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (m s : ℕ) (hm : 0 < m) (hs : 0 < s) :
    let q : ℚ := Fintype.card F
    ANTLocal.Ch18.lambdaDegree (F := F) m s = 1 - 1/q^(s-1) + (q-1)/q^(s*m) :=
  by
    classical
    let I := Fin s
    let V := I → Polynomial F
    let U (n : ℕ) := { f : V // ∀ i : I, (f i).degree < (n : WithBot ℕ) }
    let eU (n : ℕ) : (I → Fin n → F) ≃ U n := {
      toFun := fun a => ⟨fun i => Polynomial.ofFn n (a i), fun i => Polynomial.ofFn_degree_lt _⟩
      invFun := fun f i => Polynomial.toFn n (f.val i)
      left_inv := by
        intro a
        funext i
        exact Polynomial.toFn_comp_ofFn_eq_id _ _
      right_inv := by
        intro f
        apply Subtype.ext
        funext i
        have h : (f.val i).degree < (n : WithBot ℕ) := f.property i
        by_cases hz : f.val i = 0
        · simp only [hz, map_zero]
        · apply Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt
          rw [Polynomial.degree_eq_natDegree hz] at h
          exact_mod_cast h }
    letI (n : ℕ) : Fintype (U n) := Fintype.ofEquiv _ (eU n)
    let D (f : V) : Polynomial F := Finset.univ.gcd f
    have hD (f : V) (d : Polynomial F) : d ∣ D f ↔ ∀ i, d ∣ f i := by
      simp [D, Finset.dvd_gcd_iff]
    have hE (d a : Polynomial F) (l : List (Polynomial F)) :
        d ∣ ANTLocal.Ch18.gcdFamily a l ↔ d ∣ a ∧ ∀ b ∈ l, d ∣ b := by
      induction l generalizing a with
      | nil => simp [ANTLocal.Ch18.gcdFamily]
      | cons b l ih =>
        change d ∣ ANTLocal.Ch18.gcdFamily (EuclideanDomain.gcd a b) l ↔ _
        rw [ih]
        simp only [List.mem_cons, forall_eq_or_imp]
        constructor
        · rintro ⟨h, hl⟩
          exact ⟨dvd_trans h (EuclideanDomain.gcd_dvd_left _ _), dvd_trans h (EuclideanDomain.gcd_dvd_right _ _), hl⟩
        · rintro ⟨ha, hb, hl⟩
          exact ⟨EuclideanDomain.dvd_gcd ha hb, hl⟩
    have hunit (f : V) :
        IsUnit (ANTLocal.Ch18.gcdFamily 0 (List.ofFn f)) ↔ IsUnit (D f) := by
      have he (d : Polynomial F) :
          d ∣ ANTLocal.Ch18.gcdFamily 0 (List.ofFn f) ↔ d ∣ D f := by
        rw [hE, hD]
        constructor
        · intro h i
          exact h.2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
        · intro h
          refine ⟨dvd_zero _, ?_⟩
          intro b hb
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
          exact h i
      exact ⟨isUnit_of_dvd_unit ((he _).mpr dvd_rfl), isUnit_of_dvd_unit ((he _).mp dvd_rfl)⟩
    have hd0 (f : V) : D f = 0 ↔ f = 0 := by
      rw [show D f = Finset.univ.gcd f from rfl, Finset.gcd_eq_zero_iff]
      simp only [Finset.mem_univ, true_implies]
      exact ⟨fun h => funext h, fun h i => h ▸ rfl⟩
    have hdmonic (f : V) (hf : f ≠ 0) : (D f).Monic := by
      have h : normalize (D f) = D f := Finset.normalize_gcd
      exact h ▸ Polynomial.monic_normalize (mt (hd0 f).mp hf)
    have hdscale (g : Polynomial F) (hg : g.Monic) (f : V) :
        D (fun i => g * f i) = g * D f := by
      change Finset.univ.gcd (fun i => g * f i) = g * Finset.univ.gcd f
      rw [Finset.gcd_mul_left, hg.normalize_eq_self]
    let Q (f : V) (i : I) := f i / D f
    have hQQ (f : V) (hf : f ≠ 0) (i : I) : D f * Q f i = f i :=
      EuclideanDomain.mul_div_cancel' (mt (hd0 f).mp hf) ((hD f (D f)).mp dvd_rfl i)
    have hQ1 (f : V) (hf : f ≠ 0) : D (Q f) = 1 := by
      have heq : (fun i => D f * Q f i) = f := funext (hQQ f hf)
      have h : D f = D f * D (Q f) := by
        rw [← hdscale (D f) (hdmonic f hf) (Q f), heq]
      apply mul_left_cancel₀ (mt (hd0 f).mp hf)
      simpa only [mul_one] using h.symm
    have hstep (p : Polynomial F) (hp : p.Monic) (a : F) :
        (Polynomial.X * p + Polynomial.C a).Monic ∧
          (Polynomial.X * p + Polynomial.C a).natDegree = p.natDegree + 1 := by
      have hx : (Polynomial.X * p).Monic := Polynomial.monic_X.mul hp
      have hd : (Polynomial.X * p).natDegree = p.natDegree + 1 := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hp.ne_zero, Polynomial.natDegree_X, add_comm]
      have hlt : (Polynomial.C a).degree < (Polynomial.X * p).degree := by
        rw [Polynomial.degree_eq_natDegree hx.ne_zero, hd]
        exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast Nat.succ_pos p.natDegree)
      refine ⟨hx.add_of_left hlt, ?_⟩
      rw [add_comm, Polynomial.natDegree_add_eq_right_of_degree_lt hlt, hd]
    have hback (p : Polynomial F) (hp : p.Monic) (hd : 0 < p.natDegree) :
        p.divX.Monic ∧ p.divX.natDegree + 1 = p.natDegree := by
      have hqd : p.divX.natDegree + 1 = p.natDegree := by
        rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
        omega
      have hne : p.divX ≠ 0 := by
        intro hz
        have he := Polynomial.X_mul_divX_add p
        rw [hz, mul_zero, zero_add] at he
        rw [← he, Polynomial.natDegree_C] at hd
        omega
      have hw : (Polynomial.X * p.divX).degree = (p.natDegree : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree (mul_ne_zero Polynomial.X_ne_zero hne),
          Polynomial.natDegree_mul Polynomial.X_ne_zero hne, Polynomial.natDegree_X, add_comm, hqd]
      have hlt : (Polynomial.C (p.coeff 0)).degree < (Polynomial.X * p.divX).degree := by
        rw [hw]
        exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast hd)
      refine ⟨?_, hqd⟩
      have he := Polynomial.X_mul_divX_add p
      have hm : (Polynomial.X * p.divX).leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_add_of_degree_lt hlt, add_comm, he]
        exact hp
      rwa [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, one_mul] at hm
    have hUnitDeg (p : Polynomial F) (hp : p.Monic) : IsUnit p ↔ p.natDegree = 0 := by
      constructor
      · intro h
        exact Polynomial.natDegree_eq_zero_of_isUnit h
      · intro h
        have he : p.coeff 0 = 1 := by
          rw [← h, Polynomial.coeff_natDegree]
          exact hp
        rw [Polynomial.eq_C_of_natDegree_eq_zero h, he, Polynomial.C_1]
        exact isUnit_one
    let S (g : Polynomial F) (f : V) : V := fun i => g * Q f i
    have hsd (g : Polynomial F) (hg : g.Monic) (f : V) (hf : f ≠ 0) : D (S g f) = g := by
      dsimp only [S]
      rw [hdscale g hg (Q f), hQ1 f hf, mul_one]
    have hsq (g : Polynomial F) (hg : g.Monic) (f : V) (hf : f ≠ 0) : Q (S g f) = Q f := by
      funext i
      change g * Q f i / D (S g f) = Q f i
      rw [hsd _ hg _ hf, mul_div_cancel_left₀ _ hg.ne_zero]
    have hsn (g : Polynomial F) (hg : g.Monic) (f : V) (hf : f ≠ 0) : S g f ≠ 0 := by
      intro h
      apply hg.ne_zero
      rw [← hsd _ hg _ hf, (hd0 _).mpr h]
    have hsu {n k : ℕ} (f : U n) (hf : f.val ≠ 0) (g : Polynomial F) (hg : g.Monic)
        (he : g.natDegree + n = (D f.val).natDegree + k) (i : I) :
          (S g f.val i).degree < (k : WithBot ℕ) := by
      by_cases h : Q f.val i = 0
      · simp [S, h]
      have hd := f.property i
      rw [← hQQ f.val hf i] at hd
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero (hdmonic f.val hf).ne_zero h),
        Polynomial.natDegree_mul (hdmonic f.val hf).ne_zero h] at hd
      change (g * Q f.val i).degree < (k : WithBot ℕ)
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero hg.ne_zero h),
        Polynomial.natDegree_mul hg.ne_zero h]
      have hd' : (D f.val).natDegree + (Q f.val i).natDegree < n := by exact_mod_cast hd
      have hi' : g.natDegree + (Q f.val i).natDegree < k := by omega
      exact_mod_cast hi'
    let N (n : ℕ) := {f : U n // f.val ≠ 0}
    let B := {f : U m // f.val ≠ 0 ∧ ¬IsUnit (D f.val)}
    let down (b : B) : F × N (m - 1) := by
      have h := hdmonic b.val.val b.property.1
      have hd : 0 < (D b.val.val).natDegree := by
        exact Nat.pos_of_ne_zero (fun hz => b.property.2 ((hUnitDeg _ h).mpr hz))
      let g := (D b.val.val).divX
      have hg : g.Monic := (hback _ h hd).1
      have he : g.natDegree + m = (D b.val.val).natDegree + (m - 1) := by
        have he' := (hback _ h hd).2
        change g.natDegree + 1 = (D b.val.val).natDegree at he'
        omega
      exact ((D b.val.val).coeff 0, ⟨⟨S g b.val.val, hsu b.val b.property.1 g hg he⟩,
        hsn g hg b.val.val b.property.1⟩)
    let up (a : F × N (m - 1)) : B := by
      have h := hdmonic a.2.val.val a.2.property
      let g := Polynomial.X * D a.2.val.val + Polynomial.C a.1
      have hg : g.Monic := (hstep _ h a.1).1
      have he : g.natDegree + (m - 1) = (D a.2.val.val).natDegree + m := by
        have he' := (hstep _ h a.1).2
        change g.natDegree = (D a.2.val.val).natDegree + 1 at he'
        omega
      refine ⟨⟨S g a.2.val.val, hsu a.2.val a.2.property g hg he⟩,
        hsn g hg a.2.val.val a.2.property, ?_⟩
      rw [hsd g hg _ a.2.property, hUnitDeg g hg]
      have he' := (hstep _ h a.1).2
      change g.natDegree = (D a.2.val.val).natDegree + 1 at he'
      omega
    let eB : B ≃ F × N (m - 1) := {
      toFun := down
      invFun := up
      left_inv := by
        intro b
        apply Subtype.ext
        apply Subtype.ext
        funext i
        let f := b.val.val
        let g := (D f).divX
        have hn : f ≠ 0 := b.property.1
        have hn' : 0 < (D f).natDegree :=
          Nat.pos_of_ne_zero fun h => b.property.2 ((hUnitDeg _ (hdmonic f hn)).mpr h)
        have hg := (hback _ (hdmonic f hn) hn').1
        change (Polynomial.X * D (S g f) + Polynomial.C ((D f).coeff 0)) * Q (S g f) i = f i
        rw [hsd g hg f hn, hsq g hg f hn]
        change (Polynomial.X * (D f).divX + Polynomial.C ((D f).coeff 0)) * Q f i = f i
        rw [Polynomial.X_mul_divX_add, hQQ f hn i]
      right_inv := by
        rintro ⟨a, ⟨f, hf⟩⟩
        let g := Polynomial.X * D f.val + Polynomial.C a
        have hg := (hstep _ (hdmonic f.val hf) a).1
        have hdiv : g.divX = D f.val := by
          apply Polynomial.ext
          intro n
          simp [g]
        apply Prod.ext
        · change (D (S g f.val)).coeff 0 = a
          rw [hsd g hg f.val hf]
          simp [g]
        · apply Subtype.ext
          apply Subtype.ext
          funext i
          change (D (S g f.val)).divX * Q (S g f.val) i = f.val i
          rw [hsd g hg f.val hf, hsq g hg f.val hf, hdiv, hQQ f.val hf i] }
    let G := {f : U m // IsUnit (D f.val)}
    have hgN (f : U m) (hf : IsUnit (D f.val)) : f.val ≠ 0 := by
      intro he
      rw [(hd0 _).mpr he] at hf
      exact not_isUnit_zero hf
    let eNB : N m ≃ G ⊕ B := {
      toFun := fun f => if h : IsUnit (D f.val.val) then
        Sum.inl ⟨f.val,h⟩ else Sum.inr ⟨f.val,f.property,h⟩
      invFun := Sum.elim (fun g => ⟨g.val, hgN _ g.property⟩) (fun b => ⟨b.val, b.property.1⟩)
      left_inv := by
        intro f
        by_cases hf : IsUnit (D f.val.val)
        · simp [hf]
        · simp [hf]
      right_inv := by
        rintro (g | b)
        · simp [g.property]
        · simp [b.property.2] }
    have hcU (n : ℕ) : Fintype.card (U n) = Fintype.card F ^ (n * s) := by
      rw [Fintype.card_congr (eU n).symm]
      have hi : Fintype.card I = s := Fintype.card_fin s
      simp only [Fintype.card_fun, Fintype.card_fin, hi, ← pow_mul]
    have hcN (n : ℕ) : Fintype.card (N n) = Fintype.card F ^ (n * s) - 1 := by
      let z : U n := ⟨0, fun _ => by exact WithBot.bot_lt_coe n⟩
      letI : Unique {f : U n // f.val = 0} := {
        default := ⟨z, rfl⟩
        uniq := fun f => Subtype.ext (Subtype.ext f.property) }
      have hc : Fintype.card {f : U n // f.val = 0} = 1 := Fintype.card_unique
      change Fintype.card {f : U n // ¬ f.val = 0} = _
      rw [Fintype.card_subtype_compl, hc, hcU]
    have hNB := Fintype.card_congr eNB
    rw [Fintype.card_sum] at hNB
    have hcB := Fintype.card_congr eB
    rw [Fintype.card_prod] at hcB
    rw [hcN m, hcB, hcN (m - 1)] at hNB
    let qn := Fintype.card F
    have hqn : 0 < qn := Fintype.card_pos
    have hpow (n : ℕ) : 1 ≤ qn ^ n := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hqn.ne')
    let q : ℚ := qn
    have hq : 0 < q := by
      change (0 : ℚ) < (qn : ℚ)
      exact_mod_cast hqn
    have hcG : (Fintype.card G : ℚ) =
        q ^ (m * s) - 1 - q * (q ^ ((m - 1) * s) - 1) := by
      change qn ^ (m * s) - 1 = Fintype.card G + qn * (qn ^ ((m - 1) * s) - 1) at hNB
      have he := congrArg (Nat.cast : ℕ → ℚ) hNB
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (hpow _), Nat.cast_sub (hpow _),
        Nat.cast_one, Nat.cast_pow, Nat.cast_pow] at he
      change q ^ (m * s) - 1 = (Fintype.card G : ℚ) + q * (q ^ ((m - 1) * s) - 1) at he
      linarith
    let V' := I → Fin m → F
    let W (a : V') := IsUnit (ANTLocal.Ch18.gcdFamily 0 (List.ofFn fun i => ANTLocal.Ch18.boundedPolynomial (a i)))
    have hW (a : V') : W a ↔ IsUnit (D ((eU m) a).val) := by
      have h := hunit ((eU m) a).val
      change IsUnit (ANTLocal.Ch18.gcdFamily 0 (List.ofFn fun i => Polynomial.ofFn m (a i))) ↔ _ at h
      simpa only [W, Polynomial.ofFn_eq_sum_monomial, ANTLocal.Ch18.boundedPolynomial] using h
    let eG : {a : V' // W a} ≃ G := Equiv.subtypeEquiv (eU m) hW
    have hc := Fintype.card_congr eG
    have hh : (Finset.univ.filter W).card = Fintype.card G := by
      rw [← Fintype.card_subtype, hc]
    change ANTLocal.Ch18.lambdaDegree (F := F) m s = _
    unfold ANTLocal.Ch18.lambdaDegree
    rw [Nat.mul_comm s m]
    change ((Finset.univ.filter W).card : ℚ) / q^(m*s) = 1 - 1/q^(s-1) + (q-1)/q^(m*s)
    rw [hh, hcG]
    have hmul : m * s = (m - 1) * s + (s - 1) + 1 := by
      rw [Nat.sub_mul, one_mul]
      have hle : s ≤ m * s := Nat.le_mul_of_pos_left s hm
      omega
    have he : q ^ (m*s) = q ^ ((m-1)*s) * q ^ (s-1) * q := by
      rw [hmul, pow_add, pow_add, pow_one]
    rw [he]
    field_simp [ne_of_gt hq]
    ring

end ANTLocal.Ch18.Theorem_18_3_2
