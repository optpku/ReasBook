/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.SEDL
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Lemma_15_2_1_Refusal

@[expose] public section
noncomputable section
open scoped ENNReal BigOperators

namespace Ch15

theorem sedlFailureProbability_eq_one_div (p q k : ℕ) (hp : p.Prime) (hq : q.Prime)
    (c : sedlCoefficient q k) (hc : sedlCoefficientsNonzero c) :
    sedlFailureProbability p q k c = 1 / (q : ENNReal) := by
      classical
      letI : Fact q.Prime := ⟨hq⟩
      letI : NeZero p := ⟨hp.ne_zero⟩
      letI : NeZero q := ⟨hq.ne_zero⟩
      obtain ⟨i,hi⟩ := (sedlCoefficientsNonzero_iff (c := c)).mp hc
      let V := sedlRefusalSpace p q k
      let R := sedlHFactors p k × ({j : Fin (k + 1) // j ≠ i} → Fin q)
      let e := ZMod.finEquiv q
      let rest (t : R) : ZMod q := ∑ j ∈ Finset.univ.erase i,
        if hj : j ≠ i then (c j : ZMod q) * (t.2 ⟨j,hj⟩ : ZMod q) else 0
      let pr : V → R := fun x => ⟨x.1,fun j => x.2 j⟩
      let val (t : R) : Fin q := e.symm (-rest t / (c i : ZMod q))
      let ins (t : R) : V := ⟨t.1, fun j => if h : j = i then val t else t.2 ⟨j,h⟩⟩
      have hrest (x : V) : rest (pr x) = ∑ j ∈ Finset.univ.erase i,
          (c j : ZMod q) * (x.2 j : ZMod q) := by
        dsimp only [rest]
        apply Finset.sum_congr rfl
        intro j hj
        simp only [dif_pos (Finset.mem_erase.mp hj).1, pr]
      have he (v : Fin q) : e v = (v : ZMod q) := by
        change ZMod.finEquiv q v = (v : ZMod q)
        obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
        change v = Fin.ofNat (m + 1) v.val
        exact Fin.ext (Nat.mod_eq_of_lt v.isLt).symm
      have hval (t : R) : (val t : ZMod q) = -rest t / (c i : ZMod q) := by
        rw [← he]
        exact e.apply_symm_apply _
      have hpr (t : R) : pr (ins t) = t := by
        apply Prod.ext
        · rfl
        · funext j
          simp [pr, ins, j.property]
      let E := {x : V // x ∈ sedlRefusalEvent c}
      have hsum (x : V) : (∑ j, (c j : ZMod q) * (x.2 j : ZMod q)) =
          rest (pr x) + (c i : ZMod q) * (x.2 i : ZMod q) := by
        rw [hrest, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      let er : E ≃ R := {
        toFun := fun x => pr x.val
        invFun := fun t => ⟨ins t, by
          apply (sedlRefusalEvent_mem_iff c (ins t)).mpr
          rw [hsum, hpr]
          have hh : (ins t).2 i = val t := by simp [ins]
          rw [hh,hval]
          field_simp [hi]
          ring⟩
        left_inv := by
          intro x
          apply Subtype.ext
          apply Prod.ext
          · rfl
          · funext j
            change (if hj : j = i then val (pr x.val) else x.val.2 j) = x.val.2 j
            by_cases hj : j = i
            · subst j
              simp only [dif_pos rfl]
              apply e.injective
              simp only [he, dif_pos rfl, dif_pos trivial, hval]
              have hz := (sedlRefusalEvent_mem_iff c x.val).mp x.property
              rw [hsum] at hz
              apply (div_eq_iff hi).mpr
              linear_combination -hz
            · rw [dif_neg hj]
        right_inv := hpr }
      let ev : V ≃ Fin q × R :=
        (Equiv.prodCongr (Equiv.refl _) (Equiv.funSplitAt i (Fin q))).trans
          ((Equiv.prodAssoc _ _ _).symm.trans
            ((Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))
      have hcard : Fintype.card V = q * Fintype.card E := by
        rw [Fintype.card_congr ev, Fintype.card_prod, Fintype.card_fin, Fintype.card_congr er]
      rw [sedlFailureProbability_def, ProbabilityTheory.uniformOn_univ]
      let S : Set V := sedlRefusalEvent c
      have hf : S.Finite := S.toFinite
      letI : MeasurableSingletonClass (ZMod p)ˣ := ⟨fun u => by
        change @MeasurableSet (ZMod p)ˣ (MeasurableSpace.comap (fun a : (ZMod p)ˣ => (a : ZMod p)) inferInstance) {u}
        refine ⟨{u.val}, measurableSet_singleton _, ?_⟩
        ext z
        exact Units.val_injective.eq_iff⟩
      rw [show MeasureTheory.Measure.count S = (Fintype.card E : ENNReal) by
        rw [MeasureTheory.Measure.count_apply_finite S hf]
        congr 1
        have hs : hf.toFinset = S.toFinset := by
          ext a
          simp
        rw [hs]
        exact Set.toFinset_card S]
      have hne : Fintype.card E ≠ 0 := by
        let r0 : R := ⟨fun _ => 1,fun _ => ⟨0,hq.pos⟩⟩
        letI : Nonempty E := ⟨er.symm r0⟩
        exact Fintype.card_ne_zero
      rw [hcard, Nat.cast_mul, mul_comm (q : ENNReal)]
      have hd : (Fintype.card E : ENNReal) ≠ 0 := by exact_mod_cast hne
      have ht : (Fintype.card E : ENNReal) ≠ ⊤ := by simp
      simpa only [mul_one] using ENNReal.mul_div_mul_left 1 (q : ENNReal) hd ht

end Ch15

namespace ANTLocal.Ch15.SEDLAnalysis
open ANTLocal.SmoothRelations
attribute [local instance] Classical.propDecidable

/-- Coefficients are chosen using only the accepted candidate representatives.
Conditional on those representatives, the accepted s exponents remain mutually
independent and uniform, so a nonzero linear combination vanishes with mass 1/q. -/
theorem sedl_actual_failure_probability (p q y : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hq : q ∣ p-1) (hq₂ : ¬ q^2 ∣ p-1)
    (γ α : (ZMod p)ˣ) (hγ : orderOf γ = q) (hα : α ∈ Subgroup.zpowers γ)
    (choose : (Fin ((primeBase y).card+1) → ℕ) → Fin ((primeBase y).card+1) → ZMod q)
    (hChoose : ∀ a, choose a ≠ 0) :
    let law : PMF (Fin ((primeBase y).card+1) → Trial p q) :=
      PMF.ofFintype (fun ts => ∏ i, acceptedTrial γ α y (ts i)) (by exact (by
          classical
          rw [← Fintype.prod_sum]
          have hn : ∑ t : Trial p q, acceptedTrial γ α y t = 1 := by
            simpa only [tsum_fintype] using (PMF.tsum_coe (acceptedTrial (q := q) γ α y))
          simp only [hn, Finset.prod_const_one]))
    (∑' ts, if (∑ i, choose (fun j => (candidate γ α (ts j)).val.val) i *
      (ts i).2.1) = 0 then law ts else 0) = (q : ℝ≥0∞)⁻¹ := by
        classical
        obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr hα
        let I := Fin ((primeBase y).card + 1)
        let R := ZMod q × (ZMod p)ˣ
        let X := I → R
        let Y := I → ZMod q
        let e : X × Y ≃ (I → Trial p q) := {
          toFun := fun u i => ((u.1 i).1 - (k : ZMod q) * u.2 i, u.2 i, (u.1 i).2)
          invFun := fun t => (fun i => ((t i).1 + (k : ZMod q) * (t i).2.1, (t i).2.2), fun i => (t i).2.1)
          left_inv := by
            intro u
            rcases u with ⟨r, a⟩
            simp only
            congr
            funext i
            apply Prod.ext
            · exact sub_add_cancel _ _
            · rfl
          right_inv := by
            intro t
            funext i
            apply Prod.ext
            · exact add_sub_cancel_right _ _
            · rfl }
        have hcan (r : R) (a : ZMod q) :
            candidate γ α (r.1 - (k : ZMod q) * a, a, r.2) = candidate γ α (r.1, 0, r.2) := by
          simp only [candidate, ZMod.val_zero, pow_zero, mul_one, ← hk, ← pow_mul, ← pow_add]
          have heq : (r.1 - (k : ZMod q) * a).val + k * a.val ≡ r.1.val [MOD q] := by
            apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
            push_cast
            simp
          have he : γ ^ ((r.1 - (k : ZMod q) * a).val + k * a.val) = γ ^ r.1.val := by
            rw [← pow_mod_orderOf γ ((r.1 - (k : ZMod q) * a).val + k * a.val),
              ← pow_mod_orderOf γ r.1.val, hγ, heq]
          rw [he]
        let w (r : X) : ℝ≥0∞ := ∏ i : I, acceptedTrial γ α y ((r i).1, 0, (r i).2)
        let c (r : X) : I → ZMod q := choose (fun i => (candidate γ α ((r i).1, 0, (r i).2)).val.val)
        have hc (r : X) : c r ≠ 0 := hChoose _
        have hw (r : X) (a : Y) : (∏ i : I, acceptedTrial γ α y (e (r, a) i)) = w r := by
          apply Finset.prod_congr rfl
          intro i _
          simp only [e, Equiv.coe_fn_mk, acceptedTrial, PMF.ofFintype_apply, hcan]
        have hevent (r : X) (a : Y) :
            (∑ i : I, choose (fun j => (candidate γ α (e (r, a) j)).val.val) i * (e (r, a) i).2.1) =
              ∑ i : I, c r i * a i := by
          simp only [c, e, Equiv.coe_fn_mk, hcan]
        let dot (g : I → ZMod q) (a : Y) : ZMod q := ∑ i : I, g i * a i
        have hsize (g : Y) (hg : g ≠ 0) :
            Fintype.card {a : Y // dot g a = 0} * q = Fintype.card Y := by
          obtain ⟨j, hj⟩ : ∃ j : I, g j ≠ 0 := by
            by_contra h
            push_neg at h
            apply hg
            funext i
            exact h i
          have hu (a : Y) (z : ZMod q) :
              dot g (Function.update a j z) = dot g a + g j * (z - a j) := by
            unfold dot
            have htail : (∑ i ∈ Finset.univ.erase j, g i * Function.update a j z i) =
                ∑ i ∈ Finset.univ.erase j, g i * a i := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
            rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
              ← Finset.sum_erase_add _ _ (Finset.mem_univ j), htail, Function.update_self]
            ring
          have hz (u : ZMod q) : g j * (u / g j) = u := by
            field_simp [hj]
          let ev : Y ≃ ({a : Y // dot g a = 0} × ZMod q) := {
            toFun := fun a => (⟨Function.update a j (a j - dot g a / g j), by
              rw [hu, show a j - dot g a / g j - a j = -(dot g a / g j) by ring,
                mul_neg, hz, add_neg_cancel]⟩, dot g a)
            invFun := fun x => Function.update x.1.val j (x.1.val j + x.2 / g j)
            left_inv := by
              intro a
              funext i
              by_cases hi : i = j
              · subst i
                simp only [Function.update_self]
                ring
              · simp only [Function.update_of_ne hi]
            right_inv := by
              rintro ⟨⟨a, ha⟩, z⟩
              have hh : dot g (Function.update a j (a j + z / g j)) = z := by
                rw [hu, ha, zero_add, add_sub_cancel_left, hz]
              apply Prod.ext
              · apply Subtype.ext
                funext i
                by_cases hi : i = j
                · subst i
                  simp only [Function.update_self, hh]
                  ring
                · simp only [Function.update_of_ne hi]
              · exact hh }
          rw [Fintype.card_congr ev, Fintype.card_prod, ZMod.card]
        have hm (r : X) :
            (∑ a : Y, if dot (c r) a = 0 then w r else 0) * (q : ℝ≥0∞) = ∑ _ : Y, w r := by
          simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            Finset.card_univ]
          rw [← Fintype.card_subtype]
          have hd : (Fintype.card {a : Y // dot (c r) a = 0} : ℝ≥0∞) * (q : ℝ≥0∞) =
              (Fintype.card Y : ℝ≥0∞) := by
            exact_mod_cast hsize (c r) (hc r)
          rw [mul_right_comm, hd]
        have hn : (∑ t : I → Trial p q, ∏ i : I, acceptedTrial γ α y (t i)) = 1 := by
          rw [← Fintype.prod_sum]
          have hn' : ∑ t : Trial p q, acceptedTrial γ α y t = 1 := by
            simpa only [tsum_fintype] using (PMF.tsum_coe (acceptedTrial (q := q) γ α y))
          simp only [hn', Finset.prod_const_one]
        rw [← e.sum_comp (fun t => ∏ i : I, acceptedTrial γ α y (t i)), Fintype.sum_prod_type] at hn
        simp only [hw] at hn
        dsimp only
        simp only [PMF.ofFintype_apply, tsum_fintype]
        rw [← e.sum_comp, Fintype.sum_prod_type]
        have ht :
            (∑ r : X, ∑ a : Y,
              if (∑ i : I, choose (fun j => (candidate γ α (e (r, a) j)).val.val) i *
                (e (r, a) i).2.1) = 0 then ∏ i : I, acceptedTrial γ α y (e (r, a) i) else 0) =
              ∑ r : X, ∑ a : Y, if dot (c r) a = 0 then w r else 0 := by
          apply Finset.sum_congr rfl
          intro r _
          apply Finset.sum_congr rfl
          intro a _
          rw [hevent r a, hw r a]
        change _ = _
        rw [ht]
        let P := ∑ r : X, ∑ a : Y, if dot (c r) a = 0 then w r else 0
        change P = _
        have hprod : P * (q : ℝ≥0∞) = 1 := by
          rw [show P = ∑ r : X, ∑ a : Y, if dot (c r) a = 0 then w r else 0 from rfl,
            Finset.sum_mul]
          simp only [hm, hn]
        have hq0 : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
        calc
          P = P * (q : ℝ≥0∞) * (q : ℝ≥0∞)⁻¹ := by
            rw [mul_assoc, ENNReal.mul_inv_cancel hq0 (by simp), mul_one]
          _ = _ := by rw [hprod, one_mul]

end ANTLocal.Ch15.SEDLAnalysis
