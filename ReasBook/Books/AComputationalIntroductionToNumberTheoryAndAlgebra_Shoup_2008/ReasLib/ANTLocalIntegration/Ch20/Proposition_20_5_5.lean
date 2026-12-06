/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Definition_20_5_2
import Mathlib.Data.Sym.Card
import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section
open scoped ENNReal
namespace ANTLocal.Ch20.EDFPartitions.Proposition_20_5_5
theorem pair_tail (r n : ℕ) (i j : Fin r) (h : i ≠ j) :
    probability r n (fun a ↦ SamePrefix a i j)=1/(2:ℚ)^n := by
      classical
      let K := { k : Fin r // k ≠ j }
      let e : {a : Prefix r n // SamePrefix a i j} ≃ (Fin n → K → Bool) :=
        { toFun := fun a s k ↦ a.1 s k.1
          invFun := fun f ↦ ⟨(fun s k ↦ if hk : k = j then f s ⟨i,h⟩ else f s ⟨k,hk⟩), by
            intro t
            simp [h]⟩
          left_inv := by
            intro a
            apply Subtype.ext
            funext t k
            change (if hk : k = j then a.1 t i else a.1 t k) = a.1 t k
            by_cases hj : k = j
            · subst k
              simpa using a.property t
            · simp [hj]
          right_inv := by
            intro f
            funext t k
            simp [k.property] }
      have hc : Fintype.card K = r-1 := by
        change Fintype.card {k : Fin r // ¬k=j} = _
        rw [Fintype.card_subtype_compl]
        simp
      have hcard : (Finset.univ.filter fun a : Prefix r n ↦ SamePrefix a i j).card = 2^((r-1)*n) := by
        rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fun, hc,
          Fintype.card_fin, Fintype.card_bool, ← pow_mul]
      change ((Finset.univ.filter fun a : Prefix r n ↦ SamePrefix a i j).card : ℚ) / 2^(r*n) = _
      rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
      have hr : 1 ≤ r := by omega
      have he : r*n = (r-1)*n+n := by
        calc
          r * n = ((r-1)+1) * n := by rw [Nat.sub_add_cancel hr]
          _ = (r-1)*n+n := by simp [Nat.add_mul]
      rw [he, pow_add]
      field_simp
theorem loop_tail (r n : ℕ) (hn : 1 ≤ n) :
    activeProbability r (n-1) ≤ (r:ℚ)^2/(2:ℚ)^n := by
      classical
      let m := n-1
      let J := {p : Sym2 (Fin r) // ¬p.IsDiag}
      let E : J → Finset (Prefix r m) := fun p ↦ Finset.univ.filter fun a ↦
        ∃ i j : Fin r, p.val = Sym2.mk i j ∧ SamePrefix a i j
      have hE (a b : Fin r) (hab : a ≠ b) :
          E ⟨Sym2.mk a b, fun h => hab (Sym2.mk_isDiag_iff.mp h)⟩ =
            Finset.univ.filter (fun w : Prefix r m ↦ SamePrefix w a b) := by
        ext w
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, fun hw => ⟨a,b,rfl,hw⟩⟩
        rintro ⟨i,j,he,hw⟩
        have he' : Sym2.mk a b = Sym2.mk i j := he
        obtain ha | hb := (Sym2.mk_eq_mk_iff (p := (a,b)) (q := (i,j))).mp he'
        · have h1 := congrArg Prod.fst ha
          have h2 := congrArg Prod.snd ha
          intro t
          exact (congrArg (w t) h1).trans ((hw t).trans (congrArg (w t) h2).symm)
        · have h1 := congrArg Prod.fst hb
          have h2 := congrArg Prod.snd hb
          intro t
          exact (congrArg (w t) h1).trans ((hw t).symm.trans (congrArg (w t) h2).symm)
      have hU : (Finset.univ.filter fun a : Prefix r m ↦ Active a) = Finset.univ.biUnion E := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a,b,hab,he⟩
          exact ⟨⟨Sym2.mk a b, fun h => hab (Sym2.mk_isDiag_iff.mp h)⟩, by
            rw [hE a b hab]
            simpa using he⟩
        · rintro ⟨p,hp⟩
          obtain ⟨i,j,heq,he⟩ := (Finset.mem_filter.mp hp).2
          exact ⟨i,j,fun h => p.property (heq.symm ▸ Sym2.mk_isDiag_iff.mpr h),he⟩
      have hmass (p : J) : ((E p).card : ℚ) / 2^(r*m) = 1/2^m := by
        obtain ⟨q,hq⟩ := p
        revert hq
        induction q using Sym2.ind with
        | _ a b =>
          intro h
          have hab : a ≠ b := fun he => h (Sym2.mk_isDiag_iff.mpr he)
          change ((E ⟨Sym2.mk a b, h⟩).card : ℚ) / 2^(r*m) = 1/2^m
          rw [hE a b hab]
          exact pair_tail r m a b hab
      change ((Finset.univ.filter fun a : Prefix r m ↦ Active a).card : ℚ) / 2^(r*m) ≤ _
      rw [hU]
      calc
        _ ≤ (∑ p : J, (E p).card : ℕ) / (2:ℚ)^(r*m) := by
          gcongr
          exact Finset.card_biUnion_le
        _ = ((r.choose 2 : ℕ) : ℚ) * (1 / 2^m) := by
          push_cast
          rw [Finset.sum_div]
          simp only [hmass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, J,
            Sym2.card_subtype_not_diag, Fintype.card_fin]
        _ ≤ (r:ℚ)^2/2^n := by
          have hchoose : 2 * r.choose 2 = r * (r - 1) := by
            rw [Nat.choose_two_right, mul_comm 2, Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self r)]
          have hc : 2 * r.choose 2 ≤ r^2 := by
            rw [hchoose, pow_two]
            exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
          have hcast : 2 * (r.choose 2 : ℚ) ≤ (r:ℚ)^2 := by exact_mod_cast hc
          have he : n = m + 1 := by omega
          rw [he, pow_succ (2:ℚ) m]
          apply (le_div_iff₀ (by positivity)).mpr
          calc
            _ = 2 * (r.choose 2 : ℚ) := by field_simp <;> ring
            _ ≤ _ := hcast
theorem loop_expectation_as_tails (r : ℕ) :
    expectedLoops r=∑' n : ℕ,
      if 1 ≤ n then ENNReal.ofReal (activeProbability r (n-1):ℝ) else 0 := by
        let f := fun n : ℕ ↦ if 1 ≤ n then ENNReal.ofReal (activeProbability r (n - 1) : ℝ) else 0
        change (∑' n : ℕ, ENNReal.ofReal (activeProbability r n : ℝ)) = ∑' n, f n
        rw [tsum_eq_zero_add' (f := f) ENNReal.summable]
        simp [f]
theorem logarithmic_loop_expectation (r : ℕ) (hr : 2 ≤ r) :
    expectedLoops r ≤ ENNReal.ofReal (2*Real.log r/Real.log 2+2) := by
      classical
      let x : ℝ := 2 * Real.log r / Real.log 2
      let k : ℕ := ⌈x⌉₊
      let f : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (activeProbability r n : ℝ)
      have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
      have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hx : 0 ≤ x :=
        div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) hlog.le
      have hp : (r : ℝ)^2 ≤ (2 : ℝ)^k := by
        apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
        rw [Real.log_pow, Real.log_pow]
        exact (div_le_iff₀ hlog).mp (Nat.le_ceil x)
      have hhead (n : ℕ) : f n ≤ 1 := by
        have hc : (Finset.univ.filter fun a : Prefix r n ↦ Active a).card ≤ 2^(r*n) := by
          calc
            _ ≤ Fintype.card (Prefix r n) := Finset.card_le_univ _
            _ = _ := by
              rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
                Fintype.card_bool, ← pow_mul]
        have hq : activeProbability r n ≤ 1 := by
          change ((Finset.univ.filter fun a : Prefix r n ↦ Active a).card : ℚ) / (2 : ℚ)^(r*n) ≤ 1
          rw [div_le_iff₀ (by positivity), one_mul]
          exact_mod_cast hc
        have hre : (activeProbability r n : ℝ) ≤ 1 := by exact_mod_cast hq
        exact ENNReal.ofReal_le_one.mpr hre
      have htail (n : ℕ) : f (n+k) ≤ 2 ^ (-1-n : ℤ) := by
        have hq := loop_tail r (n+k+1) (by omega)
        rw [Nat.add_sub_cancel] at hq
        have hre : (activeProbability r (n+k) : ℝ) ≤ (r : ℝ)^2 / 2^(n+k+1) := by
          have hc := Rat.cast_mono (K := ℝ) hq
          push_cast at hc
          exact hc
        have hp' : (r : ℝ)^2 / 2^(n+k+1) ≤ 1 / (2 : ℝ)^(n+1) := by
          calc
            _ ≤ (2 : ℝ)^k / 2^(n+k+1) := by gcongr
            _ = _ := by
              have he : n+k+1 = k+(n+1) := by omega
              rw [he, pow_add]
              field_simp
        refine le_trans (ENNReal.ofReal_le_ofReal (hre.trans hp')) ?_
        have he : (-1 - (n : ℤ)) = -((n+1 : ℕ) : ℤ) := by omega
        rw [he, ENNReal.zpow_neg, zpow_natCast, one_div,
          ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_ofNat]
      have hfin : ∑ n ∈ Finset.range k, f n ≤ (k : ℝ≥0∞) := by
        calc
          _ ≤ ∑ _ ∈ Finset.range k, (1 : ℝ≥0∞) := Finset.sum_le_sum fun _ _ ↦ hhead _
          _ = _ := by simp
      have hsum : ∑' n : ℕ, f (n+k) ≤ 1 :=
        (ENNReal.tsum_le_tsum htail).trans_eq ENNReal.tsum_two_zpow_neg_add_one
      change (∑' n : ℕ, f n) ≤ _
      calc
        _ = (∑ n ∈ Finset.range k, f n) + ∑' n : ℕ, f (n+k) :=
          ((ENNReal.summable (f := fun n : ℕ ↦ f (n+k))).hasSum.sum_range_add
            (f := f) (k := k)).tsum_eq
        _ ≤ (k : ℝ≥0∞) + 1 := add_le_add hfin hsum
        _ = ENNReal.ofReal ((k : ℝ)+1) := by
          rw [ENNReal.ofReal_add (Nat.cast_nonneg k) (by norm_num : (0 : ℝ) ≤ 1),
            ENNReal.ofReal_natCast, ENNReal.ofReal_one]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          change (k : ℝ)+1 ≤ x+2
          have hk := Nat.ceil_lt_add_one hx
          linarith)
end ANTLocal.Ch20.EDFPartitions.Proposition_20_5_5
