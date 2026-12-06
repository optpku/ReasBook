/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Theorem_17_2_1
@[expose] public section
open Polynomial
namespace ANTLocal.Ch17
noncomputable def bezoutPairs {F : Type*} [Field F] (q : ℕ → F[X]) :
    ℕ → (F[X] × F[X]) × (F[X] × F[X])
  | 0 => ((1,0),(0,1))
  | n+1 => let old := bezoutPairs q n
           (old.2,(old.1.1-old.2.1*q (n+1),old.1.2-old.2.2*q (n+1)))
noncomputable def bezoutS {F : Type*} [Field F] (q : ℕ → F[X]) (i : ℕ) : F[X] :=
  (bezoutPairs q i).1.1
noncomputable def bezoutT {F : Type*} [Field F] (q : ℕ → F[X]) (i : ℕ) : F[X] :=
  (bezoutPairs q i).1.2
theorem extended_euclidean_trace_properties {F : Type*} [Field F] [DecidableEq F]
    (g h : F[X]) (hg : g ≠ 0) (hdeg : h.degree ≤ g.degree)
    (l : ℕ) (r q : ℕ → F[X]) (htrace : EuclideanTrace g h l r q) :
    (bezoutS q 0=1 ∧ bezoutT q 0=0 ∧ bezoutS q 1=0 ∧ bezoutT q 1=1) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ l →
      bezoutS q (i+1)=bezoutS q (i-1)-bezoutS q i*q i ∧
      bezoutT q (i+1)=bezoutT q (i-1)-bezoutT q i*q i) ∧
    (∀ i : ℕ, i ≤ l+1 → g*bezoutS q i+h*bezoutT q i=r i) ∧
    (∀ i : ℕ, i ≤ l →
      bezoutS q i*bezoutT q (i+1)-bezoutT q i*bezoutS q (i+1)=(-1:F[X])^i) ∧
    (∀ i : ℕ, i ≤ l+1 → (EuclideanDomain.gcd (bezoutS q i) (bezoutT q i) *
        Polynomial.C (EuclideanDomain.gcd (bezoutS q i) (bezoutT q i)).leadingCoeff⁻¹)=1) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ l+1 →
      (bezoutT q i).degree+(r (i-1)).degree=g.degree) ∧
    (∀ i : ℕ, 2 ≤ i → i ≤ l+1 →
      (bezoutS q i).degree+(r (i-1)).degree=h.degree) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ l+1 →
      (bezoutT q i).degree ≤ g.degree ∧ (bezoutS q i).degree ≤ h.degree) ∧
    (0 < g.natDegree → h ≠ 0 →
      (bezoutT q l).degree < g.degree ∧ (bezoutS q l).degree < h.degree) := by
        classical
        obtain ⟨hr0, hr1, hrl, hstop, hzero, hstep⟩ := htrace
        have hs0 : bezoutS q 0 = 1 := rfl
        have ht0 : bezoutT q 0 = 0 := rfl
        have hs1 : bezoutS q 1 = 0 := rfl
        have ht1 : bezoutT q 1 = 1 := rfl
        have hrec (i : ℕ) :
            bezoutS q (i + 2) = bezoutS q i - bezoutS q (i + 1) * q (i + 1) ∧
            bezoutT q (i + 2) = bezoutT q i - bezoutT q (i + 1) * q (i + 1) := ⟨rfl, rfl⟩
        have hbez : ∀ i ≤ l + 1, g * bezoutS q i + h * bezoutT q i = r i := by
          intro i
          induction i using Nat.twoStepInduction with
          | zero =>
            intro _
            simp [hs0, ht0, hr0]
          | one =>
            intro _
            simp [hs1, ht1, hr1]
          | more n ih ih' =>
            intro hn
            have hdiv := (hstep (n + 1) (by omega) (by omega)).1
            change r n = r (n + 1) * q (n + 1) + r (n + 2) at hdiv
            rw [(hrec n).1, (hrec n).2]
            calc
              _ = (g * bezoutS q n + h * bezoutT q n) -
                (g * bezoutS q (n + 1) + h * bezoutT q (n + 1)) * q (n + 1) := by ring
              _ = r (n + 2) := by
                rw [ih (by omega), ih' (by omega), hdiv]
                ring
        have hdet : ∀ i, bezoutS q i * bezoutT q (i + 1) -
            bezoutT q i * bezoutS q (i + 1) = (-1 : F[X]) ^ i := by
          intro i
          induction i with
          | zero => simp [hs0, ht0, hs1, ht1]
          | succ n ih =>
            change bezoutS q (n + 1) * bezoutT q (n + 2) -
              bezoutT q (n + 1) * bezoutS q (n + 2) = (-1 : F[X]) ^ (n + 1)
            rw [(hrec n).1, (hrec n).2]
            calc
              _ = -(bezoutS q n * bezoutT q (n + 1) -
                bezoutT q n * bezoutS q (n + 1)) := by ring
              _ = _ := by rw [ih, pow_succ] <;> ring
        have hnorm : ∀ i, EuclideanDomain.gcd (bezoutS q i) (bezoutT q i) *
            C (EuclideanDomain.gcd (bezoutS q i) (bezoutT q i)).leadingCoeff⁻¹ = 1 := by
          intro i
          let D := EuclideanDomain.gcd (bezoutS q i) (bezoutT q i)
          have hSu : D ∣ bezoutS q i := EuclideanDomain.gcd_dvd_left _ _
          have hTu : D ∣ bezoutT q i := EuclideanDomain.gcd_dvd_right _ _
          have hunit : IsUnit D := by
            cases i with
            | zero =>
              apply isUnit_of_dvd_unit hSu
              rw [hs0]
              exact isUnit_one
            | succ n =>
              have hdiv : D ∣ (-1 : F[X]) ^ n := by
                rw [← hdet n]
                exact dvd_sub (dvd_mul_of_dvd_right hTu _) (dvd_mul_of_dvd_right hSu _)
              exact isUnit_of_dvd_unit hdiv (isUnit_neg_one.pow n)
          change D * C D.leadingCoeff⁻¹ = 1
          have hf : normalize D = D * C D.leadingCoeff⁻¹ := by
            rw [normalize_apply, Polynomial.coe_normUnit, CommGroupWithZero.coe_normUnit]
            exact leadingCoeff_ne_zero.mpr hunit.ne_zero
          rw [← hf]
          exact normalize_eq_one.mpr hunit
        have hnonzero (i : ℕ) (hi : i ≤ l) : r i ≠ 0 := by
          cases i with
          | zero => simpa [hr0] using hg
          | succ n =>
            intro he
            have hbad := (hstep (n + 1) (by omega) hi).2
            rw [he, degree_zero] at hbad
            exact (not_lt_bot hbad)
        have hquot (i : ℕ) (hi : 1 ≤ i) (hil : i ≤ l) :
            q i ≠ 0 ∧ (q i).degree + (r i).degree = (r (i - 1)).degree ∧
            (1 < i → 0 < (q i).natDegree) := by
          obtain ⟨hdiv, hls⟩ := hstep i hi hil
          have hle : (r i).degree ≤ (r (i - 1)).degree := by
            by_cases he : i = 1
            · subst i
              simpa [hr0, hr1] using hdeg
            · have hh := (hstep (i - 1) (by omega) (by omega)).2
              rw [show i - 1 + 1 = i by omega] at hh
              exact hh.le
          have hq : q i ≠ 0 := by
            intro hz
            rw [hz, mul_zero, zero_add] at hdiv
            rw [hdiv] at hle
            exact (not_lt_of_ge hle) hls
          have hp : (r (i + 1)).degree < (r i * q i).degree := hls.trans_le (degree_le_mul_left _ hq)
          have hqdeg : (q i).degree + (r i).degree = (r (i - 1)).degree := by
            rw [hdiv, degree_add_eq_left_of_degree_lt hp, degree_mul, add_comm]
          refine ⟨hq, hqdeg, ?_⟩
          intro hi'
          have hlt := (hstep (i - 1) (by omega) (by omega)).2
          rw [show i - 1 + 1 = i by omega, ← hqdeg,
            degree_eq_natDegree (hnonzero i hil), degree_eq_natDegree hq,
            ← Nat.cast_add, Nat.cast_lt] at hlt
          omega
        have hgrowth (u : ℕ → F[X]) (k : ℕ) (hz : u k = 0) (ho : u (k + 1) = 1)
            (hru : ∀ i, 1 ≤ i → i ≤ l → u (i + 1) = u (i - 1) - u i * q i) :
            ∀ j, k + j ≤ l → u (k + j + 1) ≠ 0 ∧
              (u (k + j + 1)).degree + (r (k + j)).degree = (r k).degree ∧
              (u (k + j)).degree ≤ (u (k + j + 1)).degree := by
          intro j
          induction j with
          | zero =>
            intro _
            simp [hz, ho, degree_one]
          | succ j ih =>
            intro hj
            let i := k + j + 1
            have hcalc : k + (j + 1) = i := by omega
            rw [hcalc] at hj
            rw [hcalc]
            have hprev : k + j = i - 1 := by omega
            obtain ⟨hn, hdeg', hm⟩ := ih (by omega)
            rw [hprev, show i - 1 + 1 = i by omega] at hdeg' hm
            obtain ⟨hq, hqd, hpos⟩ := hquot i (by omega) hj
            have hprod : u i * q i ≠ 0 := mul_ne_zero hn hq
            have hlt : (u (i - 1)).degree < (u i * q i).degree := by
              by_cases hj0 : j = 0
              · have hkv : i - 1 = k := by omega
                rw [hkv, hz, degree_zero]
                exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hprod)
              · have hstrict : (u i).degree < (u i * q i).degree := by
                  rw [degree_eq_natDegree hn, degree_eq_natDegree hprod, Nat.cast_lt,
                    natDegree_mul hn hq]
                  have hqpos := hpos (by omega)
                  omega
                exact hm.trans_lt hstrict
            have hnew : (u (i + 1)).degree = (u i * q i).degree := by
              rw [hru i (by omega) hj]
              exact degree_sub_eq_right_of_degree_lt hlt
            have hnon : u (i + 1) ≠ 0 := by
              intro h0
              rw [h0, degree_zero] at hnew
              exact (degree_ne_bot.mpr hprod) hnew.symm
            refine ⟨hnon, ?_, hnew ▸ degree_le_mul_left (u i) hq⟩
            rw [hnew, degree_mul, add_assoc, hqd, hdeg']
        have hrecS (i : ℕ) (hi : 1 ≤ i) (hil : i ≤ l) :
            bezoutS q (i + 1) = bezoutS q (i - 1) - bezoutS q i * q i := by
          obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          simpa only [Nat.add_sub_cancel] using (hrec j).1
        have hrecT (i : ℕ) (hi : 1 ≤ i) (hil : i ≤ l) :
            bezoutT q (i + 1) = bezoutT q (i - 1) - bezoutT q i * q i := by
          obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          simpa only [Nat.add_sub_cancel] using (hrec j).2
        have hs2 : bezoutS q 2 = 1 := by
          rw [(hrec 0).1, hs0, hs1]
          simp
        have hT (i : ℕ) (hi : 1 ≤ i) (hil : i ≤ l + 1) :
            bezoutT q i ≠ 0 ∧ (bezoutT q i).degree + (r (i - 1)).degree = g.degree := by
          have hres := hgrowth (bezoutT q) 0 ht0 ht1 hrecT (i - 1) (by omega)
          rw [zero_add, show i - 1 + 1 = i by omega, hr0] at hres
          exact ⟨hres.1, hres.2.1⟩
        have hS (i : ℕ) (hi : 2 ≤ i) (hil : i ≤ l + 1) :
            bezoutS q i ≠ 0 ∧ (bezoutS q i).degree + (r (i - 1)).degree = h.degree := by
          have hres := hgrowth (bezoutS q) 1 hs1 hs2 hrecS (i - 2) (by omega)
          rw [show 1 + (i - 2) = i - 1 by omega, show i - 1 + 1 = i by omega, hr1] at hres
          exact ⟨hres.1, hres.2.1⟩
        have hbound (u v w : F[X]) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
            (heq : u.degree + v.degree = w.degree) : u.degree ≤ w.degree ∧
            (0 < v.natDegree → u.degree < w.degree) := by
          rw [degree_eq_natDegree hu, degree_eq_natDegree hv, degree_eq_natDegree hw,
            ← Nat.cast_add, Nat.cast_inj] at heq
          rw [degree_eq_natDegree hu, degree_eq_natDegree hw, Nat.cast_le, Nat.cast_lt]
          exact ⟨by omega, fun hpos => by omega⟩
        refine ⟨⟨hs0, ht0, hs1, ht1⟩, ?_, hbez, (fun i _ => hdet i), (fun i _ => hnorm i),
          (fun i hi hil => (hT i hi hil).2), (fun i hi hil => (hS i hi hil).2), ?_, ?_⟩
        · intro i hi hil
          exact ⟨hrecS i hi hil, hrecT i hi hil⟩
        · intro i hi hil
          have hrprev := hnonzero (i - 1) (by omega)
          have ht := hT i hi hil
          refine ⟨(hbound _ _ _ ht.1 hrprev hg ht.2).1, ?_⟩
          by_cases he : i = 1
          · subst i
            simp [hs1]
          · have hs := hS i (by omega) hil
            have hh : h ≠ 0 := by
              intro hh0
              have hh1 := hzero.mp hh0
              omega
            exact (hbound _ _ _ hs.1 hrprev hh hs.2).1
        · intro hgp hhn
          have hlp : 1 ≤ l := by
            by_contra hl
            exact hhn (hzero.mpr (by omega))
          by_cases he : l = 1
          · rw [he, ht1, hs1, degree_one, degree_zero]
            exact ⟨natDegree_pos_iff_degree_pos.mp hgp, bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hhn)⟩
          · have hl' : 2 ≤ l := by omega
            have hp := (hstep (l - 1) (by omega) (by omega)).2
            have hrprev := hnonzero (l - 1) (by omega)
            rw [show l - 1 + 1 = l by omega, degree_eq_natDegree hrl,
              degree_eq_natDegree hrprev, Nat.cast_lt] at hp
            have hnpos : 0 < (r (l - 1)).natDegree := by omega
            have ht := hT l hlp (by omega)
            have hs := hS l hl' (by omega)
            exact ⟨(hbound _ _ _ ht.1 hrprev hg ht.2).2 hnpos, (hbound _ _ _ hs.1 hrprev hhn hs.2).2 hnpos⟩
end ANTLocal.Ch17
