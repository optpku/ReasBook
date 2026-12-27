# Index by printed number

The 359 links in the first column follow the numbering in Frans Keune’s *Number Fields* (version 2023-01). The filenames retain the numbering of the Lean development. For example, Theorem 1.9 is in `Ch1.Theorem_1_29`.

Use `import NumberFields_Keune_2023.Book` to access all of the results. For a smaller import, follow a result link and replace slashes in its path with dots, omit `.lean` and prepend `NumberFields_Keune_2023.`. Copy a name in the second column after `#check` or `#print axioms`. Some results have several parts. The names shown are starting points for reading the proof.

[How to build](README.md) · [Statement and notation notes](NOTES.md) · [Root module](Book.lean)

[1](#chapter-1) · [2](#chapter-2) · [3](#chapter-3) · [4](#chapter-4) · [5](#chapter-5) · [6](#chapter-6) · [7](#chapter-7) · [8](#chapter-8) · [9](#chapter-9) · [10](#chapter-10) · [11](#chapter-11) · [12](#chapter-12) · [13](#chapter-13) · [14](#chapter-14) · [15](#chapter-15) · [16](#chapter-16) · [17](#chapter-17) · [18](#chapter-18) · [19](#chapter-19) · [20](#chapter-20)

## Chapter 1

**Integers in number fields** · 11 results

| Printed result | Selected Lean declarations |
| --- | --- |
| [Theorem 1.9](Ch1/Theorem_1_29.lean) | [`NumberField.Quadratic.integralClosure_mem_iff_exists_add_sqrt`](Ch1/Theorem_1_29.lean#L109)<br>[`NumberField.Quadratic.integralClosure_mem_iff_exists_half_add_sqrt`](Ch1/Theorem_1_29.lean#L135) |
| [Proposition 1.33](Ch1/Proposition_1_78.lean) | [`Algebra.discr_smulTower_of_finite_bases`](Ch1/Proposition_1_78.lean#L25)<br>[`Algebra.discr_smulTower_basis`](Ch1/Proposition_1_78.lean#L73) |
| [Proposition 1.36](Ch1/Remark_1_82.lean) | [`discr_smul_mem_span_of_mem_span_traceDual`](Ch1/Remark_1_82.lean#L40)<br>[`span_traceDual_le_map_smul_inv_discr`](Ch1/Remark_1_82.lean#L65) |
| [Corollary 1.38](Ch1/Corollary_1_84.lean) | [`NumberField.IsRelativeIntegralBasis.free`](Ch1/Corollary_1_84.lean#L81)<br>[`NumberField.IsRelativeIntegralBasis.rank`](Ch1/Corollary_1_84.lean#L86) |
| [Proposition 1.41](Ch1/Proposition_1_88.lean) | [`NumberField.discr_eq_relIndex_sq_mul_discr_of_lattices`](Ch1/Proposition_1_88.lean#L41) |
| [Theorem 1.43](Ch1/Theorem_1_94.lean) | [`NumberField.discr_eq_index_sq_mul_discr`](Ch1/Theorem_1_94.lean#L32)<br>[`NumberField.discr_minpoly_eq_index_sq_mul_discr`](Ch1/Theorem_1_94.lean#L55) |
| [Proposition 1.45](Ch1/Proposition_1_96.lean) | [`NumberField.discr_emod_four_eq_zero_or_one`](Ch1/Proposition_1_96.lean#L26)<br>[`NumberField.discr_modEq_four_zero_or_one`](Ch1/Proposition_1_96.lean#L106) |
| [Lemma 1.47](Ch1/Lemma_1_99.lean) | [`NumberField.coe_discr_of_isIntegral`](Ch1/Lemma_1_99.lean#L28)<br>[`NumberField.sq_dvd_discr_of_isCoprime`](Ch1/Lemma_1_99.lean#L40) |
| [Theorem 1.50](Ch1/Theorem_1_104.lean) | [`NumberField.intGcd_discr_smul_integralClosure_le`](Ch1/Theorem_1_104.lean#L124)<br>[`NumberField.linearDisjoint_iff_compositum_finrank`](Ch1/Theorem_1_104.lean#L132) |
| [Corollary 1.52](Ch1/Corollary_1_106.lean) | [`IsCyclotomicExtension.Rat.map_integralClosure_eq_adjoin_add_inv`](Ch1/Corollary_1_106.lean#L114)<br>[`IsCyclotomicExtension.Rat.exists_relativeIntegralBasis_add_inv`](Ch1/Corollary_1_106.lean#L133) |
| [Proposition 1.55](Ch1/Proposition_1_111.lean) · [note](NOTES.md#proposition-155) | [`IsCyclotomicExtension.Rat.discr_add_inv_prime_pow_odd`](Ch1/Proposition_1_111.lean#L137)<br>[`IsCyclotomicExtension.Rat.discr_add_inv_prime_pow_two`](Ch1/Proposition_1_111.lean#L159) |

## Chapter 2

**Dedekind domains** · 3 results

| Printed result | Selected Lean declarations |
| --- | --- |
| [Proposition 2.14](Ch2/Proposition_2_29.lean) | [`Ideal.span_gcd_eq_sup`](Ch2/Proposition_2_29.lean#L97)<br>[`Ideal.span_inf_eq_lcm`](Ch2/Proposition_2_29.lean#L101) |
| [Theorem 2.36](Ch2/Theorem_2_58.lean) | [`IsDedekindDomain.HeightOneSpectrum.fractionalIdealBasis_apply`](Ch2/Theorem_2_58.lean#L48)<br>[`IsDedekindDomain.HeightOneSpectrum.fractionalIdealBasis_repr_apply`](Ch2/Theorem_2_58.lean#L60) |
| [Lemma 2.42](Ch2/Lemma_2_69.lean) | [`FractionalIdeal.mem_inv_iff_mul_mem_one_of_noetherian`](Ch2/Lemma_2_69.lean#L109)<br>[`FractionalIdeal.exists_notMem_one_of_ne_bot_of_dedekind`](Ch2/Lemma_2_69.lean#L128) |

## Chapter 3

**Rings of integers** · 6 results

| Printed result | Selected Lean declarations |
| --- | --- |
| [Proposition 3.1](Ch3/Proposition_3_1.lean) | [`NumberField.IsNumberRing.le_integralClosure_of_isDedekindDomain`](Ch3/Proposition_3_1.lean#L31)<br>[`NumberField.IsNumberRing.integralClosure_le_of_isDedekindDomain`](Ch3/Proposition_3_1.lean#L34) |
| [Lemma 3.15](Ch3/Lemma_3_30.lean) | [`Polynomial.cyclotomic_expand_eq_cyclotomic_of_dvd`](Ch3/Lemma_3_30.lean#L43)<br>[`Polynomial.cyclotomic_expand_eq_cyclotomic_mul_of_not_dvd`](Ch3/Lemma_3_30.lean#L48) |
| [Theorem 3.16](Ch3/Theorem_3_31.lean) | [`NumberField.inertiaDegIn_eq_orderOf_unitOfCoprime`](Ch3/Theorem_3_31.lean#L47)<br>[`NumberField.cyclotomic_ramificationIdxIn_and_inertiaDegIn`](Ch3/Theorem_3_31.lean#L58) |
| [Proposition 3.21](Ch3/Proposition_3_41.lean) | [`NumberField.span_absNorm_eq_prod_galoisConj`](Ch3/Proposition_3_41.lean#L24)<br>[`NumberField.span_absNorm_eq_prod_galoisConj_of_isPrime`](Ch3/Proposition_3_41.lean#L29) |
| [Corollary 3.22](Ch3/Corollary_3_42.lean) | [`NumberField.Quadratic.conjIdeal_class_eq_inv`](Ch3/Corollary_3_42.lean#L46)<br>[`NumberField.Quadratic.conjIdeal_class_mul_eq_one`](Ch3/Corollary_3_42.lean#L57) |
| [Lemma 3.29](Ch3/Lemma_3_51.lean) | [`NumberField.dvd_discr_iff_dvd_discr_of_basis_mod_p`](Ch3/Lemma_3_51.lean#L57)<br>[`NumberField.linearIndependent_of_basis_mod_p`](Ch3/Lemma_3_51.lean#L71) |

## Chapter 4

**Quadratic fields** · 24 results

| Printed result | Selected Lean declarations |
| --- | --- |
| [Lemma 4.10](Ch4/Lemma_4_25.lean) | [`Int.OddPrimeFactorization.exists_unique`](Ch4/Lemma_4_25.lean#L18) |
| [Proposition 4.11](Ch4/Proposition_4_26.lean) | [`legendreSym.eq_of_modEq_quadraticDiscriminant`](Ch4/Proposition_4_26.lean#L39)<br>[`legendreSym.eq_of_natModEq_quadraticDiscriminant`](Ch4/Proposition_4_26.lean#L57) |
| [Lemma 4.17](Ch4/Lemma_4_36.lean) | [`NumberField.Quadratic.primitiveQuadraticNumber_lattice_spec`](Ch4/Lemma_4_36.lean#L28) |
| [Theorem 4.18](Ch4/Theorem_4_37.lean) | [`NumberField.Quadratic.span_one_isFractionalIdeal_iff_disc_eq_fieldDisc`](Ch4/Theorem_4_37.lean#L31) |
| [Proposition 4.20](Ch4/Proposition_4_39.lean) | [`Complex.coe_moebius_smul`](Ch4/Proposition_4_39.lean#L37) |
| [Proposition 4.24](Ch4/Proposition_4_44.lean) | [`RealQuadratic.disc_neg`](Ch4/Proposition_4_44.lean#L362)<br>[`RealQuadratic.disc_inv_neg`](Ch4/Proposition_4_44.lean#L365) |
| [Theorem 4.28](Ch4/Theorem_4_51.lean) | [`ModularGroup.existsUnique_mem_fdReps_of_orbit`](Ch4/Theorem_4_51.lean#L23) |
| [Proposition 4.29](Ch4/Proposition_4_56.lean) | [`NumberField.Quadratic.mem_range_gammaOfNormalizedForm_iff`](Ch4/Proposition_4_56.lean#L230)<br>[`NumberField.Quadratic.exists_bijective_classMap_Gm`](Ch4/Proposition_4_56.lean#L243) |
| [Theorem 4.40](Ch4/Theorem_4_83.lean) | [`Continuant.cfEval_eq_p_div_q`](Ch4/Theorem_4_83.lean#L25)<br>[`Continuant.cfEval_mul_q_eq_p`](Ch4/Theorem_4_83.lean#L87) |
| [Proposition 4.44](Ch4/Proposition_4_86.lean) | [`Rat.exists_cfEval_eq`](Ch4/Proposition_4_86.lean#L61)<br>[`Real.cfEval_append_sub_one_one`](Ch4/Proposition_4_86.lean#L70) |
| [Lemma 4.48](Ch4/Lemma_4_90.lean) | [`ContinuedFraction.floor_cfValue`](Ch4/Lemma_4_90.lean#L18) |
| [Lemma 4.51](Ch4/Lemma_4_91.lean) | [`Real.cfEval_gaussMap_iterate`](Ch4/Lemma_4_91.lean#L19) |
| [Proposition 4.55](Ch4/Proposition_4_96.lean) | [`isQuadratic_of_hasPurelyPeriodicExpansion`](Ch4/Proposition_4_96.lean#L91)<br>[`isQuadratic_of_hasEventuallyPeriodicExpansion`](Ch4/Proposition_4_96.lean#L112) |
| [Proposition 4.56](Ch4/Proposition_4_97.lean) | [`RealQuadratic.disc_gaussMap`](Ch4/Proposition_4_97.lean#L18) |
| [Theorem 4.57](Ch4/Theorem_4_100.lean) | [`RealQuadratic.gaussMap_conj_of_floor_eq`](Ch4/Theorem_4_100.lean#L29)<br>[`RealQuadratic.exists_domain_conj_iterate`](Ch4/Theorem_4_100.lean#L34) |
| [Theorem 4.59](Ch4/Theorem_4_102.lean) | [`isReduced_iff_hasPurelyPeriodicExpansion`](Ch4/Theorem_4_102.lean#L18) |
| [Theorem 4.60](Ch4/Theorem_4_103.lean) | [`RealQuadratic.negInvConj_isReduced'`](Ch4/Theorem_4_103.lean#L22)<br>[`RealQuadratic.digits_negInvConj_reverse`](Ch4/Theorem_4_103.lean#L25) |
| [Proposition 4.63](Ch4/Proposition_4_106.lean) | [`Real.exists_gaussMap_iterate_mobius_eq`](Ch4/Proposition_4_106.lean#L117) |
| [Theorem 4.69](Ch4/Theorem_4_122.lean) | [`RealQuadratic.orbitProduct_pow_eq_of_one_lt`](Ch4/Theorem_4_122.lean#L26) |
| [Lemma 4.74](Ch4/Lemma_4_139.lean) | [`RealQuadratic.exists_typeA_iff_sq_add_sq`](Ch4/Lemma_4_139.lean#L139)<br>[`RealQuadratic.sq_add_sq_fieldDisc_iff`](Ch4/Lemma_4_139.lean#L156) |
| [Theorem 4.75](Ch4/Theorem_4_140.lean) | [`RealQuadratic.eq_prod_primes_mod_four_or_two_mul_of_sq_add_sq`](Ch4/Theorem_4_140.lean#L100)<br>[`RealQuadratic.forall_primeFactors_eq_two_or_mod_four_eq_one_of_norm_neg_one`](Ch4/Theorem_4_140.lean#L119) |
| [Lemma 4.77](Ch4/Lemma_4_144.lean) | [`NumberField.E_eq_card_ideals`](Ch4/Lemma_4_144.lean#L78) |
| [Proposition 4.78](Ch4/Proposition_4_145.lean) | [`RealQuadratic.E_eq_pow_card_odd_primeFactors`](Ch4/Proposition_4_145.lean#L222)<br>[`RealQuadratic.card_typeA`](Ch4/Proposition_4_145.lean#L362) |
| [Theorem 4.81](Ch4/Theorem_4_149.lean) | [`twoRank_classGroup_realQuadratic_of_sq_add_sq`](Ch4/Theorem_4_149.lean#L336)<br>[`twoRank_classGroup_realQuadratic_of_not_sq_add_sq`](Ch4/Theorem_4_149.lean#L354) |

## Chapter 5

**Geometry of numbers** · 15 results

| Printed result | Selected Lean declarations |
| --- | --- |
| [Proposition 5.3](Ch5/Proposition_5_5.lean) | [`IsZLatticeInSubspace.tfae`](Ch5/Proposition_5_5.lean#L81)<br>[`isZLatticeInSubspace_iff_discreteTopology`](Ch5/Proposition_5_5.lean#L92) |
| [Proposition 5.4](Ch5/Proposition_5_6.lean) | [`ZLattice.exists_ne_sub_mem_of_covolume_lt_measureReal`](Ch5/Proposition_5_6.lean#L56)<br>[`ZLattice.exists_ne_sub_mem_of_covolume_lt_volume`](Ch5/Proposition_5_6.lean#L65) |
| [Proposition 5.9](Ch5/Proposition_5_14.lean) | [`NumberField.mixedEmbedding.exists_ne_zero_mem_zlattice_norm_le_of_body`](Ch5/Proposition_5_14.lean#L23) |
| [Lemma 5.11](Ch5/Lemma_5_19.lean) | [`NumberField.mixedEmbedding.convexBodySum_finrank_measurableSet`](Ch5/Lemma_5_19.lean#L70)<br>[`NumberField.mixedEmbedding.convexBodySum_finrank_norm_le_one`](Ch5/Lemma_5_19.lean#L74) |
| [Proposition 5.14](Ch5/Proposition_5_25.lean) | [`NumberField.mixedEmbedding.convexBodySum_finrank_volume`](Ch5/Proposition_5_25.lean#L25)<br>[`NumberField.mixedEmbedding.convexBodySum_finrank_volume_toReal`](Ch5/Proposition_5_25.lean#L41) |
| [Corollary 5.15](Ch5/Corollary_5_26.lean) | [`NumberField.mixedEmbedding.exists_ne_zero_mem_zlattice_norm_le_factorial`](Ch5/Corollary_5_26.lean#L24) |
| [Lemma 5.27](Ch5/Lemma_5_49.lean) | [`isBounded_preimage_mixedLog`](Ch5/Lemma_5_49.lean#L17)<br>[`isBounded_preimage_mixedLog_singleton`](Ch5/Lemma_5_49.lean#L44) |
| [Proposition 5.28](Ch5/Proposition_5_50.lean) | [`NumberField.Units.psiUnitHom_ker`](Ch5/Proposition_5_50.lean#L26)<br>[`NumberField.Units.psiUnit_eq_zero_iff`](Ch5/Proposition_5_50.lean#L28) |
| [Lemma 5.30](Ch5/Lemma_5_52.lean) | [`NumberField.Units.sum_eq_zero_of_mem_psiUnitLattice`](Ch5/Lemma_5_52.lean#L56)<br>[`NumberField.Units.psiUnitLattice_inter_closedBall_finite`](Ch5/Lemma_5_52.lean#L61) |
| [Lemma 5.32](Ch5/Lemma_5_55.lean) | [`NumberField.Units.exists_unit_psiUnit_neg`](Ch5/Lemma_5_55.lean#L27) |
| [Lemma 5.33](Ch5/Lemma_5_56.lean) | [`Matrix.rank_eq_card_sub_one_of_sum_eq_zero_of_pos_diagonal_of_offDiag_neg`](Ch5/Lemma_5_56.lean#L19) |
| [Lemma 5.40](Ch5/Lemma_5_68.lean) | [`NumberField.abs_discr_lt_four_mul_cube_add_twenty_four`](Ch5/Lemma_5_68.lean#L104) |
| [Corollary 5.41](Ch5/Corollary_5_69.lean) | [`NumberField.pow_discr_bound_lt_unit_cube`](Ch5/Corollary_5_69.lean#L21) |
| [Proposition 5.48](Ch5/Proposition_5_82.lean) | [`NumberField.IsCMField.mem_realUnits_sup_torsion_iff`](Ch5/Proposition_5_82.lean#L33)<br>[`NumberField.IsCMField.indexRealUnits_le_two`](Ch5/Proposition_5_82.lean#L39) |
| [Theorem 5.51](Ch5/Theorem_5_86.lean) | [`NumberField.IsCMField.indexRealUnits_cyclotomicField_of_isPrimePow`](Ch5/Theorem_5_86.lean#L187)<br>[`NumberField.IsCMField.indexRealUnits_cyclotomicField_of_not_isPrimePow`](Ch5/Theorem_5_86.lean#L198) |

## Chapter 6

**Localization** · 4 results

| Printed result | Selected Lean declarations |
| --- | --- |
| [Proposition 6.25](Ch6/Proposition_6_41.lean) | [`IsDedekindDomain.mem_map_localizationAt_iff`](Ch6/Proposition_6_41.lean#L131)<br>[`IsDedekindDomain.image_map_localizationAt_eq_setOf_idealValuation_le`](Ch6/Proposition_6_41.lean#L139) |
| [Corollary 6.26](Ch6/Corollary_6_42.lean) | [`IsDedekindDomain.comap_map_localizationAt_eq_maxPowDividingProd`](Ch6/Corollary_6_42.lean#L27) |
| [Corollary 6.27](Ch6/Corollary_6_43.lean) | [`IsDedekindDomain.quotientEquivMapLocalizationAt_symm_apply_mk`](Ch6/Corollary_6_43.lean#L231)<br>[`IsDedekindDomain.map_localizationAt_eq_top_of_notMem_of_dvd`](Ch6/Corollary_6_43.lean#L240) |
| [Proposition 6.29](Ch6/Proposition_6_46.lean) | [`IsDedekindDomain.valuation_eq_of_extended_prime`](Ch6/Proposition_6_46.lean#L17) |

## Chapter 7

**Extensions of Dedekind domains** · 31 results

| Printed result | Selected Lean declarations |
| --- | --- |
| [Lemma 7.4](Ch7/Remark_7_7.lean) | [`Ideal.norm_notMem_of_liesOver`](Ch7/Remark_7_7.lean#L80)<br>[`Ideal.intNorm_mem_iff_exists_mem_primesOver`](Ch7/Remark_7_7.lean#L86) |
| [Lemma 7.5](Ch7/Lemma_7_8.lean) | [`NumberFieldText.Ch7.above_single_prime_eq_baseLocalization_mul`](Ch7/Lemma_7_8.lean#L24) |
| [Theorem 7.7](Ch7/Theorem_7_10.lean) | [`NumberFieldText.Ch7.above_family_eq_baseLocalization_mul`](Ch7/Theorem_7_10.lean#L58)<br>[`NumberFieldText.Ch7.above_family_eq_integralClosure_of_baseLocalization`](Ch7/Theorem_7_10.lean#L154) |
| [Lemma 7.10](Ch7/Lemma_7_13.lean) | [`KummerDedekind.span_aeval_isMaximal_and_liesOver_of_dvr_powerBasis`](Ch7/Lemma_7_13.lean#L51) |
| [Proposition 7.11](Ch7/Proposition_7_14.lean) | [`NumberFieldText.Ch7.factorization_and_residue_degree_of_monic_lifts`](Ch7/Proposition_7_14.lean#L25) |
| [Theorem 7.12](Ch7/Theorem_7_15.lean) | [`KummerDedekind.inertiaDeg_eq_natDegree_map`](Ch7/Theorem_7_15.lean#L265)<br>[`KummerDedekind.factorization_of_local_integralClosure_adjoin`](Ch7/Theorem_7_15.lean#L340) |
| [Theorem 7.20](Ch7/Theorem_7_34.lean) | [`Ideal.exists_isMonicEisensteinAt_minpoly_adjoin_eq_top_of_totallyRamified`](Ch7/Theorem_7_34.lean#L273)<br>[`Ideal.exists_isMonicEisensteinAt_minpoly_of_totallyRamified`](Ch7/Theorem_7_34.lean#L282) |
| [Theorem 7.21](Ch7/Theorem_7_36.lean) | [`Ideal.adjoin_eq_top_of_totallyRamified`](Ch7/Theorem_7_36.lean#L49)<br>[`Ideal.integralClosure_eq_adjoin_of_totallyRamified`](Ch7/Theorem_7_36.lean#L175) |
| [Corollary 7.24](Ch7/Corollary_7_45.lean) | [`IsDedekindDomain.discriminantLocalFactor_eq_maxPowDividing`](Ch7/Corollary_7_45.lean#L30)<br>[`IsDedekindDomain.discriminant_eq_finprod_localFactor`](Ch7/Corollary_7_45.lean#L41) |
| [Theorem 7.25](Ch7/Theorem_7_46.lean) | [`Ideal.discriminant_eq_span_iff`](Ch7/Theorem_7_46.lean#L59)<br>[`Ideal.linearIndependent_of_basis`](Ch7/Theorem_7_46.lean#L122) |
| [Lemma 7.27](Ch7/Lemma_7_48.lean) | [`NumberFieldText.Ch7.prime_dvd_discriminant_iff_basis_discr_mem`](Ch7/Lemma_7_48.lean#L27) |
| [Proposition 7.29](Ch7/Remark_7_50.lean) | [`Ideal.discriminant_add_smul_le_mul`](Ch7/Remark_7_50.lean#L107) |
| [Theorem 7.30](Ch7/Theorem_7_51.lean) | [`NumberFieldText.Ch7.discr_prime_exponent_of_compositum`](Ch7/Theorem_7_51.lean#L139) |
| [Proposition 7.35](Ch7/Proposition_7_68.lean) · [note](NOTES.md#proposition-735) | [`Ideal.ramificationIdxIn_under_decompositionField`](Ch7/Proposition_7_68.lean#L61)<br>[`Ideal.inertiaDegIn_under_decompositionField`](Ch7/Proposition_7_68.lean#L87) |
| [Lemma 7.39](Ch7/Lemma_7_75.lean) · [note](NOTES.md#lemma-739) | [`NumberFieldText.Ch7.prime_totally_ramifies_over_inertia_field`](Ch7/Lemma_7_75.lean#L20) |
| [Proposition 7.46](Ch7/Proposition_7_82.lean) | [`Ideal.stabilizerOnQuotient_apply_spec`](Ch7/Proposition_7_82.lean#L66)<br>[`Ideal.inertiaOnQuotient_apply_spec`](Ch7/Proposition_7_82.lean#L87) |
| [Corollary 7.47](Ch7/Corollary_7_83.lean) | [`Ideal.fixedField_stabilizer_map_restrictNormalHom`](Ch7/Corollary_7_83.lean#L27)<br>[`Ideal.fixedField_inertia_map_restrictNormalHom`](Ch7/Corollary_7_83.lean#L35) |
| [Theorem 7.48](Ch7/Theorem_7_84.lean) | [`Ideal.splitsCompletely_iff_le_fixedField`](Ch7/Theorem_7_84.lean#L32) |
| [Theorem 7.50](Ch7/Theorem_7_86.lean) | [`Ideal.splitsCompletely_sup`](Ch7/Theorem_7_86.lean#L44)<br>[`Ideal.isRamified_of_isRamified_sup`](Ch7/Theorem_7_86.lean#L53) |
| [Corollary 7.51](Ch7/Corollary_7_87.lean) | [`Ideal.splitsCompletely_iff_of_isNormalClosure`](Ch7/Corollary_7_87.lean#L102)<br>[`Ideal.isRamified_iff_of_isNormalClosure`](Ch7/Corollary_7_87.lean#L116) |
| [Lemma 7.52](Ch7/Lemma_7_103.lean) | [`QuotientGroup.rightCosetOrbitMk_ncard_eq_relIndex`](Ch7/Lemma_7_103.lean#L22) |
| [Proposition 7.54](Ch7/Remark_7_106.lean) · [note](NOTES.md#proposition-754) | [`Ideal.ncard_primesOver_fixedField_inertiaDeg_eq_one_eq_relIndex_normalizer`](Ch7/Remark_7_106.lean#L40) |
| [Proposition 7.56](Ch7/Proposition_7_110.lean) | [`Ideal.normal_ramificationGroup_succ`](Ch7/Proposition_7_110.lean#L60)<br>[`Ideal.exists_ramificationGroup_eq_bot`](Ch7/Proposition_7_110.lean#L65) |
| [Proposition 7.58](Ch7/Proposition_7_116.lean) | [`Ideal.inertiaUnitsHom_range`](Ch7/Proposition_7_116.lean#L33)<br>[`Ideal.inertiaUnitsHom_ker`](Ch7/Proposition_7_116_Coordinate.lean#L335) |
| [Proposition 7.59](Ch7/Proposition_7_117.lean) | [`Ideal.exists_addSubgroup_mulEquiv_quotient_inertia_pow`](Ch7/Proposition_7_117.lean#L43) |
| [Proposition 7.60](Ch7/Proposition_7_120.lean) | [`NumberFieldText.Ch7.tame_inertia_embeds_in_base_residue_units`](Ch7/Proposition_7_120.lean#L21) |
| [Theorem 7.61](Ch7/Theorem_7_122.lean) | [`NumberFieldText.Ch7.wildInertia_p_group_sylow_and_decomposition_solvable`](Ch7/Theorem_7_122.lean#L24) |
| [Proposition 7.69](Ch7/Proposition_7_140.lean) | [`FractionalIdeal.relNormOfIsIntegralClosure_extendedHom_eq_pow`](Ch7/Proposition_7_140.lean#L38)<br>[`FractionalIdeal.extendedHom_relNormOfIsIntegralClosure_eq_prod`](Ch7/Proposition_7_140.lean#L145) |
| [Theorem 7.72](Ch7/Theorem_7_145.lean) | [`NumberFieldText.Ch7.cyclotomic_real_class_group_extension_injective`](Ch7/Theorem_7_145.lean#L24) |
| [Corollary 7.76](Ch7/Corollary_7_157.lean) · [note](NOTES.md#corollary-776) | [`Ideal.arithFrobAt_congr_map`](Ch7/Corollary_7_157.lean#L31)<br>[`Ideal.frobenius_congr_map`](Ch7/Corollary_7_157.lean#L93) |
| [Proposition 7.80](Ch7/Proposition_7_167.lean) | [`NumberField.frobenius_isUnramifiedAt_of_isUnramified`](Ch7/Proposition_7_167.lean#L31)<br>[`NumberField.frobenius_restrict_eq_pow_of_isUnramified`](Ch7/Proposition_7_167.lean#L106) |

## Chapter 8

**Analytic methods** · 13 results

| Printed result | Selected Lean declarations |
| --- | --- |
| [Theorem 8.12](Ch8/Theorem_8_39.lean) | [`NumberTheory.LSeries.converges_of_sum_isBigO`](Ch8/Theorem_8_39.lean#L22)<br>[`NumberTheory.LSeries.abscissaOfConvergence_le_of_sum_isBigO`](Ch8/Theorem_8_39.lean#L80) |
| [Theorem 8.14](Ch8/Theorem_8_44.lean) | [`riemannZeta_simplePole_at_one`](Ch8/Theorem_8_44.lean#L60)<br>[`riemannZeta_residue_at_one`](Ch8/Theorem_8_44.lean#L67) |
| [Theorem 8.16](Ch8/Theorem_8_52.lean) | [`ArithmeticFunction.IsMultiplicativeOfCoprime.isMultiplicative_or_eq_zero_of_summable_norm`](Ch8/Theorem_8_52.lean#L35)<br>[`ArithmeticFunction.IsMultiplicativeOfCoprime.eulerProduct_hasProd_LSeries`](Ch8/Theorem_8_52.lean#L46) |
| [Corollary 8.17](Ch8/Corollary_8_56.lean) | [`NumberTheory.LSeries.LSeries_eq_tprod_of_completelyMultiplicative`](Ch8/Corollary_8_56.lean#L44)<br>[`NumberTheory.LSeries.LSeriesHasSum_eulerProduct`](Ch8/Corollary_8_56.lean#L52) |
| [Theorem 8.20](Ch8/Theorem_8_65.lean) | [`NumberField.tendsto_sub_one_mul_partialZeta_nhdsGT`](Ch8/Theorem_8_65.lean#L130)<br>[`NumberField.dedekindZeta_residue_eq_classNumber_mul_partialZetaResidue`](Ch8/Theorem_8_65.lean#L142) |
| [Theorem 8.23](Ch8/Theorem_8_70.lean) | [`NumberField.Ideal.dirichletSeriesOfIdeal_hasProd_eulerProduct`](Ch8/Theorem_8_70.lean#L242)<br>[`NumberField.Ideal.dirichletSeriesOfIdeal_eq_eulerProduct`](Ch8/Theorem_8_70.lean#L286) |
| [Proposition 8.27](Ch8/Proposition_8_80.lean) | [`NumberField.hasDirichletDensity_union_of_disjoint`](Ch8/Proposition_8_80.lean#L131)<br>[`NumberField.hasDirichletDensity_mono`](Ch8/Proposition_8_80.lean#L141) |
| [Proposition 8.31](Ch8/Proposition_8_86.lean) | [`NumberField.Ideal.exp_idealCharacterEulerLog`](Ch8/Proposition_8_86.lean#L115)<br>[`NumberField.Ideal.idealCharacter_log_boundedDifference`](Ch8/Proposition_8_86.lean#L138) |
| [Corollary 8.35](Ch8/Corollary_8_90.lean) | [`NumberField.hasDirichletDensity_zero_of_finite`](Ch8/Corollary_8_90.lean#L225)<br>[`NumberField.elog_bound`](Ch8/Corollary_8_90.lean#L344) |
| [Proposition 8.36](Ch8/Proposition_8_93.lean) | [`NumberField.hasDirichletDensity_absoluteResidueClassDegree_eq_one`](Ch8/Proposition_8_93.lean#L125) |
| [Corollary 8.38](Ch8/Corollary_8_95.lean) | [`NumberField.intermediateField_le_iff_splitPrimes_superset_of_isGalois`](Ch8/Corollary_8_95.lean#L33)<br>[`NumberField.intermediateField_le_iff_splitPrimes_superset`](Ch8/Corollary_8_95.lean#L85) |
| [Theorem 8.39](Ch8/Theorem_8_97.lean) | [`NumberField.CyclicCount.frob_fiber_iff`](Ch8/Theorem_8_97.lean#L143)<br>[`NumberField.hasDirichletDensity_frobenius_generates`](Ch8/Theorem_8_97.lean#L186) |
| [Lemma 8.42](Ch8/Lemma_8_100.lean) | [`NumberField.card_zpowers_generators_eq_totient`](Ch8/Lemma_8_100.lean#L67)<br>[`NumberField.ncard_divisionOfZpowers`](Ch8/Lemma_8_100.lean#L99) |

## Chapter 9

**Abelian number fields** · 33 results

| Printed result | Selected Lean declarations |
| --- | --- |
| [Lemma 9.1](Ch9/Lemma_9_2.lean) | [`NumberFieldText.Ch9.inertia_three`](Ch9/Lemma_9_2.lean#L209)<br>[`NumberFieldText.Ch9.secondRamificationGroup_discr_of_onlyPrimeRamifies`](Ch9/Lemma_9_2.lean#L256) |
| [Lemma 9.2](Ch9/Lemma_9_3.lean) | [`Ideal.count_discriminant_eq_padicValInt_sub`](Ch9/Lemma_9_3.lean#L39) |
| [Lemma 9.4](Ch9/Lemma_9_5.lean) | [`NFUnique.away_sup`](Ch9/Lemma_9_5.lean#L36)<br>[`NumberFieldText.Ch9.exists_cyclotomic_subfield_unique_onlyPrimeRamifies`](Ch9/Lemma_9_5.lean#L64) |
| [Lemma 9.6](Ch9/Lemma_9_6.lean) | [`NumberField.discr_eq_neg_eight_of_countNotUnramifiedIn`](Ch9/Lemma_9_6.lean#L94)<br>[`ConductorDiscriminant.conductorDiscriminant_eq_iff`](Ch9/Lemma_9_6.lean#L105) |
| [Proposition 9.7](Ch9/Proposition_9_7.lean) | [`NumberField.existsUnique_algEquiv_realCyclotomicPow_of_isRealAbelianOfDegree`](Ch9/Proposition_9_7.lean#L65)<br>[`NumberField.realCyclotomicPow_satisfies_source_hypotheses`](Ch9/Proposition_9_7.lean#L78) |
| [Proposition 9.8](Ch9/Proposition_9_8.lean) | [`NumberFieldText.Ch9.transfer_complex`](Ch9/Proposition_9_8.lean#L24)<br>[`NumberFieldText.Ch9.totallyComplex_abelian_onlyTwoRamifies_iff`](Ch9/Proposition_9_8.lean#L43) |
| [Proposition 9.9](Ch9/Proposition_9_10.lean) | [`NFPrimary.primary`](Ch9/Proposition_9_10.lean#L22)<br>[`NumberFieldText.Ch9.exists_cyclotomic_algHom_of_isPGroup`](Ch9/Proposition_9_10.lean#L58) |
| [Theorem 9.10](Ch9/Theorem_9_11.lean) | [`NumberField.inside_by_degree`](Ch9/Theorem_9_11.lean#L23)<br>[`NumberField.exists_cyclotomic_algHom`](Ch9/Theorem_9_11.lean#L65) |
| [Proposition 9.13](Ch9/Proposition_9_17.lean) | [`IsCyclotomicExtension.Rat.quadraticField_level`](Ch9/Proposition_9_17.lean#L24)<br>[`IsCyclotomicExtension.Rat.quadraticField_conductor`](Ch9/Proposition_9_17.lean#L42) |
| [Proposition 9.17](Ch9/Proposition_9_27.lean) | [`CharacterGroup.dual_mulExact`](Ch9/Proposition_9_27.lean#L65)<br>[`CharacterGroup.dual_surjective_of_injective`](Ch9/Proposition_9_27.lean#L84) |
| [Corollary 9.18](Ch9/Corollary_9_28.lean) | [`CharacterGroup.productEquiv_snd`](Ch9/Corollary_9_28.lean#L44)<br>[`CharacterGroup.productEquiv_symm_apply`](Ch9/Corollary_9_28.lean#L48) |
| [Proposition 9.19](Ch9/Proposition_9_29.lean) | [`CharacterGroup.nonempty_mulEquiv_rootsOfUnity`](Ch9/Proposition_9_29.lean#L30)<br>[`CharacterGroup.nonempty_mulEquiv_self`](Ch9/Proposition_9_29.lean#L38) |
| [Theorem 9.20](Ch9/Theorem_9_30.lean) | [`CharacterGroup.nonempty_mulEquiv_self_of_finite`](Ch9/Theorem_9_30.lean#L18) |
| [Proposition 9.22](Ch9/Proposition_9_39.lean) | [`CategoryTheory.BicartesianSq.bicartesianSq_dual`](Ch9/Proposition_9_39.lean#L88) |
| [Lemma 9.28](Ch9/Lemma_9_58.lean) | [`DirichletCharacter.factorsThrough_gcd_of_two`](Ch9/Lemma_9_58.lean#L18) |
| [Proposition 9.38](Ch9/Proposition_9_76.lean) | [`NumberField.IsTotallyReal.of_forall_even_char`](Ch9/Proposition_9_76.lean#L104)<br>[`NumberField.IsTotallyReal.iff_le_maximalRealSubfield`](Ch9/Proposition_9_76.lean#L110) |
| [Theorem 9.40](Ch9/Theorem_9_79.lean) | [`NumberField.inertia_and_decomposition_fields_characterValues`](Ch9/Theorem_9_79.lean#L27) |
| [Proposition 9.46](Ch9/Proposition_9_92.lean) | [`DirichletCharacter.tendsto_sum_range_LSeries_of_ne_one`](Ch9/Proposition_9_92.lean#L213)<br>[`DirichletCharacter.exists_analyticOnNhd_tendsto_sum_range_LSeries_of_ne_one`](Ch9/Proposition_9_92.lean#L232) |
| [Lemma 9.51](Ch9/Lemma_9_107.lean) | [`DirichletCharacter.sum_apply_int_eq_totient_of_modEq_one`](Ch9/Lemma_9_107.lean#L25)<br>[`DirichletCharacter.sum_apply_int_eq_zero_of_not_modEq_one`](Ch9/Lemma_9_107.lean#L30) |
| [Theorem 9.52](Ch9/Theorem_9_108.lean) | [`NumberField.infinite_primesInAP_modEq`](Ch9/Theorem_9_108.lean#L296)<br>[`NumberField.primesInAP_span_nat_iff`](Ch9/Theorem_9_108.lean#L304) |
| [Proposition 9.64](Ch9/Proposition_9_120.lean) | [`DirichletCharacter.gaussSum_sq_eq_quadraticDiscriminant`](Ch9/Proposition_9_120.lean#L29)<br>[`quadraticDiscriminant_natAbs_neZero`](Ch9/Proposition_9_120.lean#L50) |
| [Proposition 9.67](Ch9/Proposition_9_123.lean) · [note](NOTES.md#proposition-967) | [`Kronecker.quadraticGaussSum_mul_eq_signCorrection`](Ch9/Proposition_9_123.lean#L24) |
| [Proposition 9.68](Ch9/Proposition_9_124.lean) | [`DirichletCharacter.gaussSum_chiTwo_eq_sqrt_eight`](Ch9/Proposition_9_124.lean#L50)<br>[`DirichletCharacter.gaussSum_chiNegTwo_eq_sqrt_neg_eight`](Ch9/Proposition_9_124.lean#L113) |
| [Theorem 9.70](Ch9/Theorem_9_141.lean) | [`NFSign.signed_root`](Ch9/Theorem_9_141.lean#L49)<br>[`DirichletCharacter.gaussSum_quadratic_eq_discriminant_sqrt`](Ch9/Theorem_9_141.lean#L66) |
| [Theorem 9.72](Ch9/Theorem_9_146.lean) | [`DirichletCharacter.LFunction_one_eq_conjGaussSum_inv_finiteSum`](Ch9/Theorem_9_146.lean#L26)<br>[`DirichletCharacter.LFunction_one_eq_conjGaussSum_inv_finiteSum_star`](Ch9/Theorem_9_146.lean#L179) |
| [Lemma 9.78](Ch9/Lemma_9_158.lean) | [`kroneckerValue_quadraticDiscriminant_sub_two_mul_eq_neg`](Ch9/Lemma_9_158.lean#L114) |
| [Theorem 9.79](Ch9/Theorem_9_159.lean) | [`NumberField.classNumber_imaginaryQuadratic_eq_sum_chi_of_mod_four_eq_two_or_three`](Ch9/Theorem_9_159.lean#L30) |
| [Theorem 9.80](Ch9/Theorem_9_161.lean) | [`NumberField.classNumber_imaginaryQuadratic_eq_sum_chi_of_mod_four_eq_one`](Ch9/Theorem_9_161.lean#L26) |
| [Corollary 9.82](Ch9/Corollary_9_164.lean) | [`NumberField.quadraticDiscriminant_neg_of_mod_four_eq_three`](Ch9/Corollary_9_164.lean#L108)<br>[`NumberField.legendreSum_eq_excess`](Ch9/Corollary_9_164.lean#L112) |
| [Theorem 9.83](Ch9/Theorem_9_165.lean) | [`NumberField.classNumber_imaginaryQuadratic_quarter_sum`](Ch9/Theorem_9_165.lean#L62)<br>[`NumberField.classNumber_imaginaryQuadratic_quarter_sum_level`](Ch9/Theorem_9_165.lean#L76) |
| [Corollary 9.84](Ch9/Corollary_9_167.lean) | [`NumberField.legendreSym_quarterSum_eq_twice_classNumber`](Ch9/Corollary_9_167.lean#L29) |
| [Lemma 9.90](Ch9/Remark_9_175.lean) | [`GroupDeterminant.det_matrix_ne_one_sub_eq_prod_coeff`](Ch9/Remark_9_175.lean#L150)<br>[`GroupDeterminant.det_matrix_ne_one_eq_prod_coeff_of_sum_eq_zero`](Ch9/Remark_9_175.lean#L186) |
| [Proposition 9.91](Ch9/Proposition_9_176.lean) | [`NumberField.natAbs_discr_eq_prod_conductor_of_isCyclotomic`](Ch9/Proposition_9_176.lean#L60)<br>[`IsCyclotomicExtension.Rat.intermediateFieldEquivSubgroupChar_top`](Ch9/Proposition_9_176.lean#L72) |

## Chapter 10

**Completions** · 14 results

| Printed result | Selected Lean declarations |
| --- | --- |
| [Proposition 10.6](Ch10/Proposition_10_17.lean) | [`AbsoluteValue.prop17_intCast_le_one_iff_ultrametric`](Ch10/Proposition_10_17.lean#L63)<br>[`AbsoluteValue.prop17_intCast_le_one_iff_exists_two_le_and_ultrametric`](Ch10/Proposition_10_17.lean#L66) |
| [Theorem 10.8](Ch10/Theorem_10_21.lean) | [`Rat.AbsoluteValue.equiv_real_of_isArchimedean`](Ch10/Theorem_10_21.lean#L17)<br>[`Rat.AbsoluteValue.isArchimedean_iff_not_forall_le_one`](Ch10/Theorem_10_21.lean#L23) |
| [Proposition 10.9](Ch10/Proposition_10_23.lean) | [`AbsoluteValue.closedUnitBall_isLocalRing`](Ch10/Proposition_10_23.lean#L22)<br>[`AbsoluteValue.mem_maximalIdeal_closedUnitBall_iff`](Ch10/Proposition_10_23.lean#L25) |
| [Proposition 10.11](Ch10/Proposition_10_25.lean) | [`AbsoluteValue.exists_isEquiv_adicAbv_of_isNonarchimedean`](Ch10/Proposition_10_25.lean#L26)<br>[`AbsoluteValue.exists_isEquiv_of_isNonarchimedean`](Ch10/Proposition_10_25.lean#L110) |
| [Theorem 10.12](Ch10/Theorem_10_27.lean) | [`NumberField.FinitePlace.equivMaximalIdeal_symm_apply_adicAbv`](Ch10/Theorem_10_27.lean#L69)<br>[`NumberField.FinitePlace.isNonarchimedean_equivMaximalIdeal_symm`](Ch10/Theorem_10_27.lean#L79) |
| [Corollary 10.22](Ch10/Corollary_10_46.lean) | [`NumberField.exists_isEquiv_place_of_isArchimedean`](Ch10/Corollary_10_46.lean#L33)<br>[`NumberField.exists_isEquiv_place_iff_exists_isEquiv_infinitePlace`](Ch10/Corollary_10_46.lean#L122) |
| [Proposition 10.26](Ch10/Proposition_10_65.lean) | [`NumberField.InfinitePlace.mem_placesOver_iff`](Ch10/Proposition_10_65.lean#L48)<br>[`NumberField.InfinitePlace.sum_ramificationIndex_mul_inertiaDeg`](Ch10/Proposition_10_65.lean#L57) |
| [Proposition 10.33](Ch10/Proposition_10_83.lean) | [`Valued.surjective_powerQuotientMapCompletion`](Ch10/Proposition_10_83.lean#L267)<br>[`Valued.powerQuotientEquivCompletion_mk`](Ch10/Proposition_10_83.lean#L281) |
| [Corollary 10.36](Ch10/Corollary_10_90.lean) | [`Valuation.existsUnique_hasSum_uniformizer_zpow`](Ch10/Corollary_10_90.lean#L21) |
| [Theorem 10.40](Ch10/Theorem_10_99.lean) | [`Valued.integralClosure_dvr_and_complete_extension`](Ch10/Theorem_10_99.lean#L32) |
| [Theorem 10.41](Ch10/Theorem_10_101.lean) | [`Valuation.inertiaDeg'_eq_finrank_residueField`](Ch10/Theorem_10_101.lean#L307)<br>[`Valuation.algebraMap_valuation_eq_pow_ramificationIdx'`](Ch10/Theorem_10_101.lean#L312) |
| [Proposition 10.44](Ch10/Proposition_10_111.lean) | [`NumberField.HeightOneSpectrum.adicCompletion_free_and_finrank_dedekind`](Ch10/Proposition_10_111.lean#L197)<br>[`NumberField.HeightOneSpectrum.adicCompletion_free_and_finrank_eq_ramification_mul_inertia`](Ch10/Proposition_10_111.lean#L238) |
| [Proposition 10.46](Ch10/Remark_10_116.lean) | [`NumberField.HeightOneSpectrum.adicCompletionCompletionEquiv_tmul`](Ch10/Remark_10_116.lean#L403)<br>[`NumberField.HeightOneSpectrum.adicCompletionMapDedekind_bijective`](Ch10/Remark_10_116.lean#L418) |
| [Corollary 10.47](Ch10/Corollary_10_117.lean) | [`NumberField.HeightOneSpectrum.norm_trace_eq_adicCompletion_prod_sum`](Ch10/Corollary_10_117.lean#L100)<br>[`NumberField.HeightOneSpectrum.norm_trace_eq_adicCompletion_prod_sum_dedekind`](Ch10/Corollary_10_117.lean#L131) |

## Chapter 11

**Local fields** · 9 results

| Printed result | Selected Lean declarations |
| --- | --- |
| [Proposition 11.4](Ch11/Proposition_11_5.lean) | [`Padic.exists_isAlgebraic_adjoin_eq`](Ch11/Proposition_11_5.lean#L26) |
| [Corollary 11.5](Ch11/Corollary_11_6.lean) | [`Padic.exists_numberField_adicCompletion_algEquiv`](Ch11/Corollary_11_6.lean#L33) |
| [Lemma 11.10](Ch11/Lemma_11_17.lean) | [`NumberField.LocalField.cyclotomic_primeTo_residueChar`](Ch11/Lemma_11_17.lean#L30) |
| [Theorem 11.11](Ch11/Theorem_11_19.lean) | [`NumberField.LocalField.rootsOfUnity_adjoin_maximal_unramified`](Ch11/Theorem_11_19.lean#L34) |
| [Corollary 11.13](Ch11/Corollary_11_21.lean) | [`NumberField.LocalField.existsUnique_unramified_intermediateField_finrank`](Ch11/Corollary_11_21.lean#L24) |
| [Theorem 11.22](Ch11/Theorem_11_38.lean) | [`ValuationSubring.exists_pow_eq_of_mem_higherPrincipalUnitGroup`](Ch11/Theorem_11_38.lean#L462)<br>[`ramificationThreshold_iff_rat`](Ch11/Theorem_11_38.lean#L477) |
| [Lemma 11.24](Ch11/Lemma_11_39.lean) | [`ValuationSubring.principalUnitGroup_tendsto_zpow`](Ch11/Lemma_11_39.lean#L29)<br>[`ValuationSubring.principalUnitGroup_zpow_limit_eq`](Ch11/Lemma_11_39.lean#L36) |
| [Lemma 11.26](Ch11/Lemma_11_41.lean) | [`ValuationSubring.higherPrincipalUnitGroupModule_spec`](Ch11/Lemma_11_41.lean#L255)<br>[`ValuationSubring.higherPrincipalUnitGroupModule_intCast_smul`](Ch11/Lemma_11_41.lean#L269) |
| [Theorem 11.27](Ch11/Theorem_11_42.lean) | [`IsNonarchimedeanLocalField.nonempty_mulEquiv_units_prod_int_zmod_padicInt`](Ch11/Theorem_11_42.lean#L56)<br>[`IsNonarchimedeanLocalField.nonempty_mulEquiv_units_prod_torsion`](Ch11/Theorem_11_42.lean#L72) |

## Chapter 12

**Galois modules** · 17 results

| Printed result | Selected Lean declarations |
| --- | --- |
| [Lemma 12.4](Ch12/Lemma_12_9.lean) | [`MonoidAlgebra.normElement_mul_of_mul_eq_sup`](Ch12/Lemma_12_9.lean#L49)<br>[`MonoidAlgebra.normElement_mul_self_of_le`](Ch12/Lemma_12_9.lean#L183) |
| [Proposition 12.12](Ch12/Proposition_12_31.lean) | [`Rep.FiniteCyclicGroup.herbrandQuotient_mul_of_left_and_middle`](Ch12/Proposition_12_31.lean#L258)<br>[`Rep.FiniteCyclicGroup.herbrandQuotient_mul_of_middle_and_right`](Ch12/Proposition_12_31.lean#L267) |
| [Proposition 12.13](Ch12/Proposition_12_32.lean) | [`Rep.FiniteCyclicGroup.card_homology_eq`](Ch12/Proposition_12_32.lean#L24)<br>[`Rep.FiniteCyclicGroup.herbrandQuotient_eq_one`](Ch12/Proposition_12_32.lean#L66) |
| [Proposition 12.15](Ch12/Proposition_12_33.lean) | [`Rep.FiniteCyclicGroup.h1_permuteCoordinatesRep_subsingleton`](Ch12/Proposition_12_33.lean#L23)<br>[`Rep.FiniteCyclicGroup.h0_permuteCoordinatesRep_nonempty_iso_quotient`](Ch12/Proposition_12_33.lean#L127) |
| [Theorem 12.16](Ch12/Theorem_12_35.lean) | [`GaloisModule.subsingleton_tateH0_and_tateH1_additive`](Ch12/Theorem_12_35.lean#L20) |
| [Theorem 12.17](Ch12/Theorem_12_36.lean) | [`GaloisModule.tateH0_units_iso_quotient_norm`](Ch12/Theorem_12_36.lean#L25)<br>[`GaloisModule.subsingleton_tateH1_units`](Ch12/Theorem_12_36.lean#L94) |
| [Corollary 12.19](Ch12/Corollary_12_43.lean) | [`FractionalIdeal.idealRepSupportedAbove_h1_subsingleton`](Ch12/Corollary_12_43.lean#L27)<br>[`FractionalIdeal.idealRepSupportedAbove_h0_iso_cokernel`](Ch12/Corollary_12_43.lean#L33) |
| [Proposition 12.21](Ch12/Remark_12_45.lean) · [note](NOTES.md#proposition-1221) | [`LocalField.herbrandQuotient_integerUnits_eq_one`](Ch12/Remark_12_45.lean#L34) |
| [Theorem 12.22](Ch12/Theorem_12_46.lean) | [`LocalField.norm_index_aux`](Ch12/Theorem_12_46.lean#L35)<br>[`LocalField.card_units_quotient_norm_range`](Ch12/Theorem_12_46.lean#L70) |
| [Theorem 12.23](Ch12/Remark_12_47.lean) | [`LocalField.card_homology_normHomCompSub_integerUnits_eq_ramificationIdx`](Ch12/Remark_12_47.lean#L35)<br>[`LocalField.card_homology_subCompNormHom_integerUnits_eq_ramificationIdx`](Ch12/Remark_12_47.lean#L42) |
| [Theorem 12.24](Ch12/Theorem_12_59.lean) | [`NumberField.GaloisUnits.herbrandQuotient_galoisUnits`](Ch12/Theorem_12_59.lean#L34)<br>[`NumberField.GaloisUnits.herbrandQuotient_units_eq_finrank_div_two_pow`](Ch12/Theorem_12_59.lean#L45) |
| [Proposition 12.38](Ch12/Proposition_12_78.lean) | [`GaloisModule.exists_isCompl_iff_exists_retraction`](Ch12/Proposition_12_78.lean#L80)<br>[`GaloisModule.exists_isCompl_fixedSubgroup_of_isAcyclic`](Ch12/Proposition_12_78.lean#L95) |
| [Lemma 12.44](Ch12/Lemma_12_105.lean) | [`Metacyclic.normElement_zpowers_theta_mul_sigmaPow_mul_normElement_eq_neg`](Ch12/Lemma_12_105.lean#L102) |
| [Proposition 12.45](Ch12/Proposition_12_106.lean) | [`Metacyclic.quotientEpsilon_completeOrthogonalIdempotents_12_106`](Ch12/Proposition_12_106.lean#L133) |
| [Lemma 12.47](Ch12/Lemma_12_109.lean) | [`MonoidAlgebra.CyclicNormalForm.linearMap_mulLeft_cyclicNonidentity_range_eq_top`](Ch12/Lemma_12_109.lean#L26)<br>[`Representation.normImage_zpowers_eq_top_of_norm_eq_zero`](Ch12/Lemma_12_109.lean#L39) |
| [Proposition 12.48](Ch12/Proposition_12_110.lean) | [`Metacyclic.nonempty_addEquiv_quotient_fixedBy_pow_zLocalizationAway`](Ch12/Proposition_12_110.lean#L49)<br>[`Metacyclic.normImage_top_le_normImage_zpowers`](Ch12/Proposition_12_110.lean#L59) |
| [Proposition 12.49](Ch12/Proposition_12_111.lean) | [`Metacyclic.nonempty_addEquiv_pow_fixedBy_prod_fixedByQuotient_zLocalizationAway`](Ch12/Proposition_12_111.lean#L58)<br>[`Metacyclic.nonempty_addEquiv_quotientInvariants_pow_fixedByQuotient_zLocalizationAway`](Ch12/Proposition_12_111.lean#L75) |

## Chapter 13

**Ray class groups and Dirichlet characters** · 23 results

| Printed result | Selected Lean declarations |
| --- | --- |
| [Lemma 13.4](Ch13/Lemma_13_17.lean) | [`NumberField.Modulus.nonempty_residueUnits_equiv_localUnitQuotient`](Ch13/Lemma_13_17.lean#L27) |
| [Lemma 13.5](Ch13/Lemma_13_18.lean) | [`NumberField.Modulus.oneModSubgroupSequenceInclusion_injective`](Ch13/Lemma_13_18.lean#L125)<br>[`NumberField.Modulus.oneModSubgroupSign_surjective`](Ch13/Lemma_13_18.lean#L129) |
| [Proposition 13.6](Ch13/Proposition_13_19.lean) | [`NumberField.Modulus.residueClassGroupEquivFiniteResidueUnitsProdRealSigns`](Ch13/Proposition_13_19.lean#L27)<br>[`NumberField.Modulus.residueClassGroupEquivFiniteResidueUnitsProdRealSigns_apply`](Ch13/Proposition_13_19.lean#L62) |
| [Corollary 13.7](Ch13/Corollary_13_20.lean) | [`NumberField.Modulus.residueClassMapOfLe_surjective_mk`](Ch13/Corollary_13_20.lean#L29)<br>[`NumberField.Modulus.residueClassMapOfLe_surjective`](Ch13/Corollary_13_20.lean#L48) |
| [Lemma 13.9](Ch13/Lemma_13_24.lean) | [`NumberField.ArithmeticProjectiveSystem.isMultiplicative_iff_isQuasiMultiplicative_and_isZero`](Ch13/Lemma_13_24.lean#L327) |
| [Proposition 13.10](Ch13/Proposition_13_25.lean) | [`NumberField.Modulus.isMultiplicative_projectiveResidueClassGroup`](Ch13/Proposition_13_25.lean#L143) |
| [Proposition 13.15](Ch13/Proposition_13_35.lean) | [`NumberField.Modulus.RayClassGroup.transition_surjective_mk_of_dvd`](Ch13/Proposition_13_35.lean#L159)<br>[`NumberField.Modulus.RayClassGroup.transition_surjective_of_dvd`](Ch13/Proposition_13_35.lean#L180) |
| [Corollary 13.18](Ch13/Corollary_13_39.lean) | [`NumberField.ArithmeticProjectiveSystem.isMultiplicative_X₃_of_shortExact`](Ch13/Corollary_13_39.lean#L192)<br>[`NumberField.ArithmeticProjectiveSystem.isZero_component_one_iff_of_shortExact`](Ch13/Corollary_13_39.lean#L204) |
| [Lemma 13.19](Ch13/Lemma_13_40.lean) | [`NumberField.Modulus.isQuasiMultiplicative_projectiveOneModSubgroup`](Ch13/Lemma_13_40.lean#L518)<br>[`NumberField.Modulus.isQuasiMultiplicative_projectiveOneModSubgroup_iff`](Ch13/Lemma_13_40.lean#L531) |
| [Proposition 13.20](Ch13/Proposition_13_41.lean) | [`NumberField.Modulus.rayClassGroup_isPushout_of_inf_sup`](Ch13/Proposition_13_41.lean#L126)<br>[`NumberField.Modulus.exists_rayClassGroup_transition_eq`](Ch13/Proposition_13_41.lean#L185) |
| [Lemma 13.29](Ch13/Lemma_13_58.lean) | [`NumberField.Modulus.RayClassGroup.mk_integral_surjective`](Ch13/Lemma_13_58.lean#L68)<br>[`NumberField.Modulus.rayCharacterPullback_eq_of_integralIdeal_agreement`](Ch13/Lemma_13_58.lean#L316) |
| [Proposition 13.31](Ch13/Proposition_13_61.lean) | [`NumberField.Modulus.map_norm_oneModUnitSubgroup_le`](Ch13/Proposition_13_61_NormSubgroup.lean#L73)<br>[`NumberField.Modulus.map_induceExtended_coprimeSubgroup_le`](Ch13/Proposition_13_61_InducedExtension.lean#L92)<br>[`NumberField.Modulus.map_relNorm_coprimeSubgroup_le`](Ch13/Proposition_13_63_RelativeNorm.lean#L283)<br>[`NumberField.Modulus.map_relNorm_raySubgroup_le`](Ch13/Proposition_13_63_RelativeNorm.lean#L467) |
| [Lemma 13.35](Ch13/Lemma_13_72.lean) | [`NumberField.Modulus.DirichletChar.mem_conormKernel_of_tower`](Ch13/Lemma_13_72.lean#L50)<br>[`NumberField.Modulus.extensionRayCharacters_le_of_tower`](Ch13/Lemma_13_72.lean#L58) |
| [Proposition 13.41](Ch13/Proposition_13_97.lean) | [`NumberField.Modulus.summable_dirichletCharLSeries`](Ch13/Proposition_13_97.lean#L30)<br>[`NumberField.Modulus.exists_analyticOn_dirichletCharLSeries_halfPlane`](Ch13/Proposition_13_97.lean#L36) |
| [Proposition 13.42](Ch13/Proposition_13_99.lean) | [`NumberField.Modulus.exists_hasDirichletDensity_trivialPrimes`](Ch13/Proposition_13_99.lean#L28)<br>[`NumberField.Modulus.hasDirichletDensity_le_inv_card_trivialPrimes`](Ch13/Proposition_13_99.lean#L34) |
| [Theorem 13.44](Ch13/Theorem_13_101.lean) | [`NumberField.ArtinAtModulus.finite_set_bound`](Ch13/Theorem_13_101.lean#L60)<br>[`NumberField.ArtinAtModulus.finite_normTrivialPrimitiveCharacter_and_card_le_finrank`](Ch13/Theorem_13_101.lean#L94) |
| [Theorem 13.48](Ch13/Theorem_13_111.lean) | [`NumberField.ArtinAtModulus.restrictedArtinMap_surjective`](Ch13/Theorem_13_111.lean#L23) |
| [Proposition 13.50](Ch13/Proposition_13_114.lean) | [`NumberField.Modulus.normSubgroup_le_comap_ker`](Ch13/Proposition_13_114.lean#L108)<br>[`NumberField.Modulus.normHom_apply_mem_ker`](Ch13/Proposition_13_114.lean#L119) |
| [Theorem 13.51](Ch13/Theorem_13_116.lean) | [`NumberField.Modulus.surj_coprime_of_artin`](Ch13/Theorem_13_116.lean#L75)<br>[`NumberField.Modulus.ker_artinOnCoprime_eq_relativeRaySubgroup`](Ch13/Theorem_13_116.lean#L93) |
| [Corollary 13.52](Ch13/Corollary_13_117.lean) | [`NumberField.Modulus.nonempty_relativeRayClassGroup_mulEquiv_gal`](Ch13/Corollary_13_117.lean#L27) |
| [Lemma 13.53](Ch13/Lemma_13_118.lean) | [`NumberField.unramifiedIdealGroup_le_intermediateField`](Ch13/Lemma_13_118.lean#L148)<br>[`NumberField.canonicalArtinMap_restrict_intermediateField`](Ch13/Lemma_13_118.lean#L156) |
| [Lemma 13.54](Ch13/Lemma_13_119.lean) | [`NumberField.ArtinAtModulus.restrictedArtinMap_norm_of_compatible_restriction`](Ch13/Lemma_13_119.lean#L101)<br>[`NumberField.ArtinAtModulus.restrictedArtinMap_baseChange_norm`](Ch13/Lemma_13_119.lean#L187) |
| [Proposition 13.55](Ch13/Proposition_13_120.lean) | [`NumberField.ArtinAtModulus.exists_artinModulus_of_exists_cyclic`](Ch13/Proposition_13_120.lean#L63) |

## Chapter 14

**Artin reciprocity** · 16 results

| Printed result | Selected Lean declarations |
| --- | --- |
| [Proposition 14.1](Ch14/Proposition_14_10.lean) | [`NumberField.Modulus.isMultiplicative_artinUnitSystem`](Ch14/Proposition_14_10.lean#L154) |
| [Lemma 14.2](Ch14/Lemma_14_12.lean) | [`NumberField.exists_global_element_with_local_norm`](Ch14/Lemma_14_12.lean#L61)<br>[`NumberField.exists_global_unit_with_infinite_local_norm`](Ch14/Lemma_14_12.lean#L91) |
| [Lemma 14.3](Ch14/Lemma_14_13.lean) · [note](NOTES.md#lemma-143) | [`NumberField.Modulus.normUnitsOneModQuotientMulEquiv`](Ch14/Lemma_14_13.lean#L110)<br>[`NumberField.Modulus.bijective_finiteLocalNormQuotientMap`](Ch14/Lemma_14_13.lean#L120) |
| [Lemma 14.4](Ch14/Lemma_14_14.lean) | [`NumberField.InfinitePlace.injective_normQuotientMap`](Ch14/Lemma_14_14.lean#L154)<br>[`NumberField.InfinitePlace.exists_mulEquiv_normQuotient`](Ch14/Lemma_14_14.lean#L158) |
| [Theorem 14.10](Ch14/Theorem_14_39.lean) | [`NumberField.mem_normUnitsSubgroup_iff_isLocalNormEverywhere_of_cyclic`](Ch14/Theorem_14_39.lean#L28) |
| [Proposition 14.11](Ch14/Proposition_14_42.lean) | [`NumberField.Modulus.isArtinMapFor_baseChange`](Ch14/Proposition_14_42.lean#L30) |
| [Proposition 14.12](Ch14/Proposition_14_43.lean) | [`NumberField.Modulus.IsFor.intermediateField`](Ch14/Proposition_14_43.lean#L101)<br>[`NumberField.Modulus.IsModulusForExtension.intermediateField`](Ch14/Proposition_14_43.lean#L111) |
| [Proposition 14.13](Ch14/Proposition_14_44.lean) | [`NumberField.Modulus.exists_artinMapFor_cyclotomicModulus`](Ch14/Proposition_14_44.lean#L37) |
| [Lemma 14.14](Ch14/Lemma_14_45.lean) | [`ZMod.exists_pow_prime_orderOf_dvd`](Ch14/Lemma_14_45.lean#L86)<br>[`ZMod.unitOfCoprime_orderOf_dvd_of_cyclotomic_root`](Ch14/Lemma_14_45.lean#L93) |
| [Lemma 14.15](Ch14/Lemma_14_46.lean) | [`NumberField.infinite_auxiliary_cyclotomic_primePowers`](Ch14/Lemma_14_46.lean#L31) |
| [Theorem 14.16](Ch14/Theorem_14_47.lean) | [`NumberField.Modulus.exists_isRamificationModulus_and_isArtinClassIso`](Ch14/Theorem_14_47.lean#L39) |
| [Proposition 14.19](Ch14/Proposition_14_59.lean) | [`NumberField.Modulus.dualArtinMulEquiv_restrictNormalHom`](Ch14/Proposition_14_59.lean#L25) |
| [Corollary 14.20](Ch14/Corollary_14_60.lean) | [`NumberField.extensionRayCharacters_inf_sup`](Ch14/Corollary_14_60.lean#L25) |
| [Proposition 14.22](Ch14/Proposition_14_62.lean) | [`NumberField.intermediateField_le_iff_extensionRayCharacters_le`](Ch14/Proposition_14_62.lean#L25) |
| [Corollary 14.23](Ch14/Corollary_14_63.lean) | [`NumberField.IntermediateField.subextensionCorrespondence`](Ch14/Corollary_14_63.lean#L25) |
| [Theorem 14.24](Ch14/Theorem_14_64.lean) | [`exists_intermediateField_isAbelianGalois_cyclotomic`](Ch14/Theorem_14_64.lean#L23)<br>[`exists_algHom_isAbelianGalois_cyclotomic`](Ch14/Theorem_14_64.lean#L31) |

## Chapter 15

**Classification** · 39 results

| Printed result | Selected Lean declarations |
| --- | --- |
| [Lemma 15.2](Ch15/Lemma_15_7.lean) | [`NumberField.conorm_comp_fractionalIdealCharacterPullback`](Ch15/Lemma_15_7.lean#L139)<br>[`NumberField.exists_rayCharacter_conorm_transport`](Ch15/Lemma_15_7.lean#L398) |
| [Lemma 15.5](Ch15/Remark_15_11.lean) · [note](NOTES.md#lemma-155) | [`NumberField.exists_canonicalArtinTransport`](Ch15/Remark_15_11.lean#L176) |
| [Proposition 15.6](Ch15/Proposition_15_12.lean) | [`NumberField.map_conj_artinClassGroup_eq`](Ch15/Proposition_15_12.lean#L93)<br>[`NumberField.star_eq_self_of_conj_eq_one`](Ch15/Proposition_15_12.lean#L111) |
| [Theorem 15.7](Ch15/Theorem_15_13.lean) | [`NumberField.HasClassField.of_map_conorm`](Ch15/Theorem_15_13.lean#L22)<br>[`NumberField.HasClassFieldFor.of_map_conorm`](Ch15/Theorem_15_13.lean#L37) |
| [Proposition 15.10](Ch15/Proposition_15_18.lean) | [`NumberField.exists_adjoin_kummer_generators`](Ch15/Proposition_15_18.lean#L22) |
| [Proposition 15.11](Ch15/Proposition_15_19.lean) | [`NumberField.kummer_pow_eq_sup_closure`](Ch15/Proposition_15_19.lean#L20)<br>[`NumberField.mem_kummer_pow_eq_sup_closure`](Ch15/Proposition_15_19.lean#L30) |
| [Theorem 15.12](Ch15/Remark_15_20.lean) | [`NumberField.exists_kummerCorrespondence`](Ch15/Remark_15_20.lean#L207) |
| [Theorem 15.14](Ch15/Theorem_15_22.lean) | [`NumberField.exists_kummerDuality`](Ch15/Theorem_15_22.lean#L22) |
| [Lemma 15.15](Ch15/Lemma_15_24.lean) | [`NumberField.LocalField.isUnramifiedLocalExtension_adjoin_nthRoot_unit`](Ch15/Lemma_15_24.lean#L54) |
| [Corollary 15.16](Ch15/Corollary_15_25.lean) | [`NumberField.unramified_at_of_primitive_derivative`](Ch15/Corollary_15_25.lean#L30)<br>[`NumberField.isUnramifiedIn_adjoin_nthRoot_unit`](Ch15/Corollary_15_25.lean#L70) |
| [Proposition 15.17](Ch15/Proposition_15_27.lean) | [`NumberField.card_unitsModNthPowers_eq_pow_residue_valuation`](Ch15/Proposition_15_27.lean#L28) |
| [Proposition 15.19](Ch15/Proposition_15_29.lean) | [`NumberField.natCard_nthPowerOneModQuotient`](Ch15/Proposition_15_29.lean#L31) |
| [Proposition 15.25](Ch15/Proposition_15_38.lean) | [`NumberField.NFSKummer.root_group`](Ch15/Proposition_15_38.lean#L63)<br>[`NumberField.galois_nthRootSUnits_of_saturated`](Ch15/Proposition_15_38.lean#L93) |
| [Theorem 15.26](Ch15/Theorem_15_39.lean) | [`NumberField.isClassField_nthRootSUnits`](Ch15/Theorem_15_39.lean#L72)<br>[`NumberField.hasClassField_nthTorsionCharacters`](Ch15/Theorem_15_39.lean#L95) |
| [Theorem 15.31](Ch15/Theorem_15_46.lean) | [`NumberField.Modulus.exists_analytic_dirichletSeries_nonzero_at_one`](Ch15/Theorem_15_46.lean#L26) |
| [Lemma 15.32](Ch15/Lemma_15_47.lean) | [`NumberField.Modulus.sum_eq_card_of_forall_eq_one`](Ch15/Lemma_15_47.lean#L52)<br>[`NumberField.Modulus.sum_eq_zero_of_exists_ne_one`](Ch15/Lemma_15_47.lean#L73) |
| [Theorem 15.33](Ch15/Theorem_15_48.lean) | [`NumberField.hasDirichletDensity_equal_character_values`](Ch15/Theorem_15_48.lean#L32) |
| [Theorem 15.34](Ch15/Theorem_15_49.lean) | [`NumberField.hasDirichletDensity_frobenius_eq`](Ch15/Theorem_15_49.lean#L33) |
| [Theorem 15.35](Ch15/Theorem_15_50.lean) | [`NumberField.hasDirichletDensity_frobenius_conjugacyClass`](Ch15/Theorem_15_50.lean#L32) |
| [Proposition 15.37](Ch15/Proposition_15_56.lean) | [`NumberField.splitsCompletely_of_kummer_of_dirichletCharKernel_trivialAtPrime`](Ch15/Proposition_15_56.lean#L22) |
| [Proposition 15.38](Ch15/Proposition_15_57.lean) | [`NumberField.InfinitePlace.isUnramifiedIn_of_isKummerExtension_of_notMem_infinitePart`](Ch15/Proposition_15_57.lean#L27) |
| [Theorem 15.40](Ch15/Theorem_15_59.lean) | [`NumberField.InfinitePlace.isUnramifiedIn_of_isAbelianGalois_of_notMem_infinitePart`](Ch15/Theorem_15_59.lean#L21) |
| [Theorem 15.42](Ch15/Theorem_15_66.lean) | [`NumberField.Modulus.shiftedArtin_range_eq_finiteDecomposition`](Ch15/Theorem_15_66.lean#L75)<br>[`NumberField.Modulus.shiftedArtin_range_eq_infiniteDecomposition`](Ch15/Theorem_15_66.lean#L93) |
| [Proposition 15.44](Ch15/Proposition_15_74.lean) | [`NumberField.LocalArtinMap.apply_eq_frobenius_zpow`](Ch15/Proposition_15_74.lean#L26)<br>[`NumberField.LocalArtinMap.toFun_eq_one_of_adicValuation_eq_zero`](Ch15/Proposition_15_74.lean#L40) |
| [Proposition 15.45](Ch15/Proposition_15_75.lean) | [`NumberField.Modulus.finiteArtinAt_restrict`](Ch15/Proposition_15_75.lean#L255)<br>[`NumberField.Modulus.infiniteArtinAt_restrict`](Ch15/Proposition_15_75.lean#L294) |
| [Proposition 15.46](Ch15/Proposition_15_76.lean) | [`NumberField.Modulus.finiteArtinAt_baseChange_norm`](Ch15/Proposition_15_76.lean#L25) |
| [Proposition 15.47](Ch15/Proposition_15_77.lean) | [`NumberField.localNormSubgroup_index_eq_finrank`](Ch15/Proposition_15_77.lean#L27) |
| [Theorem 15.48](Ch15/Theorem_15_78.lean) | [`NumberField.ker_of_isFiniteArtinAt`](Ch15/Theorem_15_78.lean#L42)<br>[`NumberField.ker_localArtinMap_eq_localNormSubgroup`](Ch15/Theorem_15_78.lean#L58) |
| [Theorem 15.49](Ch15/Theorem_15_79.lean) | [`NumberField.localArtin_normQuotient_shortExact`](Ch15/Theorem_15_79.lean#L25) |
| [Lemma 15.50](Ch15/Lemma_15_80.lean) | [`NumberField.isUnramifiedIn_iff_completionUnits_le_normGroup`](Ch15/Lemma_15_80.lean#L26) |
| [Theorem 15.51](Ch15/Theorem_15_81.lean) | [`NumberField.dvd_extensionConductor_finitePart_of_ramified`](Ch15/Theorem_15_81.lean#L25)<br>[`NumberField.mem_extensionConductor_infinitePart_of_ramified`](Ch15/Theorem_15_81.lean#L46) |
| [Proposition 15.58](Ch15/Proposition_15_90.lean) | [`NumberField.isClassField_fixedField_commutator`](Ch15/Proposition_15_90.lean#L52)<br>[`NumberField.isClassFieldFor_dirichletCharKernel_fixedField_commutator`](Ch15/Proposition_15_90.lean#L67) |
| [Proposition 15.63](Ch15/Proposition_15_103.lean) | [`NumberField.transfer_generalizedArtinMap_square_15_103`](Ch15/Proposition_15_103.lean#L14) |
| [Proposition 15.66](Ch15/Proposition_15_108.lean) | [`NumberField.exists_surjective_classGroup_cyclotomic_maximalRealSubfield`](Ch15/Proposition_15_108.lean#L26)<br>[`NumberField.cyclotomicRealClassNumber_dvd_of_oddPrime`](Ch15/Proposition_15_108.lean#L41) |
| [Proposition 15.67](Ch15/Proposition_15_110.lean) | [`NumberField.map_star_dualArtin_eq_of_isHilbertClassField`](Ch15/Proposition_15_110.lean#L59)<br>[`NumberField.exists_hilbertClassField_artin_conjugation_square`](Ch15/Proposition_15_110.lean#L72) |
| [Proposition 15.69](Ch15/Proposition_15_118.lean) | [`NumberField.isGalois_of_isHilbertClassField`](Ch15/Proposition_15_118.lean#L279)<br>[`NumberField.fixedField_commutator_eq_of_isHilbertClassField`](Ch15/Proposition_15_118.lean#L284) |
| [Lemma 15.70](Ch15/Lemma_15_123.lean) | [`MonoidAlgebra.augmentationCotangentEquiv_bijective`](Ch15/Lemma_15_123.lean#L78)<br>[`MonoidAlgebra.augmentationCotangentEquiv_apply`](Ch15/Lemma_15_123.lean#L177) |
| [Lemma 15.71](Ch15/Lemma_15_125.lean) | [`MonoidAlgebra.augmentationSubmoduleCotangentEquiv_apply`](Ch15/Lemma_15_125.lean#L38) |
| [Theorem 15.73](Ch15/Theorem_15_129.lean) | [`Subgroup.transfer_commutator_trivial`](Ch15/Theorem_15_129.lean#L23) |

## Chapter 16

**Local class fields and symbols** · 22 results

| Printed result | Selected Lean declarations |
| --- | --- |
| [Lemma 16.2](Ch16/Lemma_16_5.lean) | [`NumberField.completionImage_eq_padicSpan`](Ch16/Lemma_16_5.lean#L166)<br>[`NumberField.completion_compositum_eq`](Ch16/Lemma_16_5.lean#L214) |
| [Lemma 16.3](Ch16/Lemma_16_7.lean) | [`LocalField.exists_numberField_completion_of_isGalois`](Ch16/Lemma_16_7.lean#L23) |
| [Proposition 16.4](Ch16/Proposition_16_8.lean) | [`NumberField.localArtinMap_eq_of_same_completed_extension`](Ch16/Proposition_16_8.lean#L30) |
| [Proposition 16.10](Ch16/Proposition_16_14.lean) | [`LocalField.intermediateField_le_iff_normGroup_ge`](Ch16/Proposition_16_14.lean#L19) |
| [Proposition 16.18](Ch16/Proposition_16_23.lean) | [`LocalField.normGroup_eq_unitGroup_sup_nthPowerUnits`](Ch16/Proposition_16_23.lean#L31)<br>[`LocalField.mem_normGroup_iff_exists_unitGroup_mul_pow`](Ch16/Proposition_16_23.lean#L47) |
| [Proposition 16.19](Ch16/Proposition_16_24.lean) | [`LocalField.normGroup_contains_uniformizer`](Ch16/Proposition_16_24.lean#L23) |
| [Theorem 16.20](Ch16/Theorem_16_25.lean) | [`LocalField.finiteArithmeticReciprocity_unramified`](Ch16/Theorem_16_25.lean#L190)<br>[`LocalField.finiteArithmeticReciprocity_eq_arithmetic`](Ch16/Theorem_16_25.lean#L197) |
| [Theorem 16.22](Ch16/Theorem_16_27.lean) | [`NumberField.artinSymbolFamily_nonempty`](Ch16/Theorem_16_27.lean#L176)<br>[`NumberField.ArtinSymbolFamily.prod_eq_one`](Ch16/Theorem_16_27.lean#L197) |
| [Theorem 16.27](Ch16/Theorem_16_37.lean) | [`NumberField.HilbertSymbolProduct.prod_eq_one`](Ch16/Theorem_16_37.lean#L27) |
| [Proposition 16.29](Ch16/Proposition_16_39.lean) | [`HilbertSymbol.oneSub_map`](Ch16/Proposition_16_39.lean#L149)<br>[`HilbertSymbol.realQuadratic_steinberg`](Ch16/Proposition_16_39.lean#L157) |
| [Theorem 16.31](Ch16/Theorem_16_43.lean) | [`SteinbergSymbol.self_eq_negOne`](Ch16/Theorem_16_43.lean#L83)<br>[`SteinbergSymbol.self_add`](Ch16/Theorem_16_43.lean#L90) |
| [Theorem 16.34](Ch16/Theorem_16_47.lean) | [`LocalField.reduce_hilbertSymbol_eq_tameSymbol`](Ch16/Theorem_16_47.lean#L40) |
| [Lemma 16.38](Ch16/Remark_16_63.lean) | [`NumberField.existsUnique_powerResidueValue`](Ch16/Remark_16_63.lean#L38)<br>[`NumberField.hilbertSymbol_eq_powerResidueValue_pow_order`](Ch16/Remark_16_63.lean#L54) |
| [Lemma 16.46](Ch16/Lemma_16_77.lean) | [`RationalHilbertSymbol.neg_one_pow_div_two_eq_chi_four`](Ch16/Lemma_16_77.lean#L107)<br>[`RationalHilbertSymbol.neg_one_pow_div_eight_eq_chi_eight`](Ch16/Lemma_16_77.lean#L110) |
| [Proposition 16.47](Ch16/Proposition_16_78.lean) | [`NumberField.quadraticHilbertSymbol_two_odd_integer_formulas`](Ch16/Proposition_16_78.lean#L16) |
| [Lemma 16.50](Ch16/Lemma_16_82.lean) | [`IsCyclotomicExtension.Rat.Three.rootsOfUnity_six_eq_top`](Ch16/Lemma_16_82.lean#L135)<br>[`IsCyclotomicExtension.Rat.Three.rootsOfUnityMapQuot_bijective`](Ch16/Lemma_16_82.lean#L171) |
| [Lemma 16.52](Ch16/Lemma_16_84.lean) | [`IsCyclotomicExtension.Rat.Three.pow_mul_congr_mod_nine`](Ch16/Lemma_16_84.lean#L138)<br>[`IsCyclotomicExtension.Rat.Three.pow_mul_congr_mod_nine_iff`](Ch16/Lemma_16_84.lean#L158) |
| [Lemma 16.56](Ch16/Lemma_16_87.lean) | [`GaussianInt.existsUnique_mul_congr_mod_lambda_cube`](Ch16/Lemma_16_87.lean#L41)<br>[`GaussianInt.unitsMapToQuotLambdaCubed_injective`](Ch16/Lemma_16_87.lean#L201) |
| [Lemma 16.58](Ch16/Lemma_16_89.lean) | [`GaussianInt.existsUnique_primary_exponents_mod_lambda_seven`](Ch16/Lemma_16_89.lean#L17) |
| [Proposition 16.59](Ch16/Proposition_16_90.lean) | [`GaussianInt.quarticHilbert_symbol_primary_at_iota_eq_pow_neg`](Ch16/Proposition_16_90.lean#L54)<br>[`GaussianInt.quarticHilbert_symbol_primary_at_lambda`](Ch16/Proposition_16_90.lean#L60) |
| [Lemma 16.60](Ch16/Lemma_16_95.lean) | [`IsPrimitiveRoot.existsUnique_factorization_mod_lambda_sq`](Ch16/Lemma_16_95.lean#L113)<br>[`IsPrimitiveRoot.mul_congr_mod_lambda_sq_iff`](Ch16/Lemma_16_95.lean#L160) |
| [Lemma 16.63](Ch16/Lemma_16_99.lean) | [`IsPrimitiveRoot.lambdaPowProd_congr_iff`](Ch16/Lemma_16_99.lean#L179)<br>[`IsPrimitiveRoot.existsUnique_factorization_mod_lambda_pow`](Ch16/Lemma_16_99.lean#L193) |

## Chapter 17

**Conductors and discriminants** · 21 results

| Printed result | Selected Lean declarations |
| --- | --- |
| [Lemma 17.3](Ch17/Lemma_17_21.lean) | [`NumberField.Ramification.subextensionIndex_eq_sum_relIndex`](Ch17/Lemma_17_21.lean#L30)<br>[`NumberField.Ramification.subextensionIndexTop_eq_sum_relIndex`](Ch17/Lemma_17_21.lean#L73) |
| [Proposition 17.6](Ch17/Proposition_17_27.lean) | [`NumberField.Ramification.ramificationQuotientAt_eq_ramificationGroupAt`](Ch17/Proposition_17_27.lean#L27) |
| [Lemma 17.8](Ch17/Lemma_17_32.lean) | [`NumberField.Ramification.psi_natCast_mem_nat`](Ch17/Lemma_17_32.lean#L26)<br>[`NumberField.Ramification.psi_herbrandPhi_natCast_apply`](Ch17/Lemma_17_32.lean#L35) |
| [Theorem 17.11](Ch17/Theorem_17_36.lean) | [`NumberField.Ramification.map_upperRamificationGroup_eq`](Ch17/Theorem_17_36.lean#L59)<br>[`NumberField.Ramification.upperRamificationQuotientEquiv_apply`](Ch17/Theorem_17_36.lean#L116) |
| [Proposition 17.22](Ch17/Proposition_17_59.lean) | [`NumberFieldText.Ch17.different_semilocalization_eq_extension`](Ch17/Proposition_17_59.lean#L112) |
| [Proposition 17.24](Ch17/Proposition_17_62.lean) | [`NumberFieldText.Ch17.differentIdeal_map_of_monogenic_factor`](Ch17/Proposition_17_62.lean#L31)<br>[`NumberFieldText.Ch17.different_completion_eq_extension`](Ch17/Proposition_17_62.lean#L464) |
| [Corollary 17.25](Ch17/Corollary_17_63.lean) | [`NumberFieldText.Ch17.different_eq_finprod_contracted_local_differents`](Ch17/Corollary_17_63.lean#L22) |
| [Theorem 17.28](Ch17/Theorem_17_69.lean) | [`Ideal.discriminant_tower`](Ch17/Theorem_17_69.lean#L72) |
| [Proposition 17.30](Ch17/Remark_17_73.lean) | [`NumberField.Different.aeval_derivative_minpoly_mem_differentIdeal_of_adjoin`](Ch17/Remark_17_73.lean#L66)<br>[`NumberField.Different.algebraMap_aeval_derivative_minpoly_eq_differentElem`](Ch17/Remark_17_73.lean#L72) |
| [Theorem 17.34](Ch17/Theorem_17_77.lean) | [`NumberFieldText.Ch17.sum_depth_eq_tsum_card_sub_one`](Ch17/Theorem_17_77.lean#L254)<br>[`NumberFieldText.Ch17.local_different_exponent_eq_ramification_sum`](Ch17/Theorem_17_77.lean#L326) |
| [Corollary 17.35](Ch17/Corollary_17_78.lean) | [`NumberField.Ramification.globalDifferentExponent_eq_tsum_ramificationGroupAt`](Ch17/Corollary_17_78.lean#L75)<br>[`NumberField.Ramification.tsum_ramificationGroupAt_eq_globalDifferentExponent`](Ch17/Corollary_17_78.lean#L116) |
| [Theorem 17.37](Ch17/Theorem_17_83.lean) | [`NumberFieldText.Ch17.local_different_exponent_eq_upper_ramification_sum`](Ch17/Theorem_17_83.lean#L38) |
| [Lemma 17.40](Ch17/Proposition_17_94.lean) | [`NumberField.Ramification.norm_one_add_congr_traceIdeal`](Ch17/Proposition_17_94.lean#L601)<br>[`NumberField.Ramification.norm_one_add_congr_traceIdeal_quotient`](Ch17/Proposition_17_94.lean#L675) |
| [Lemma 17.41](Ch17/Lemma_17_95.lean) | [`DVRTrace.trace_ideal_from_containment`](Ch17/Lemma_17_95.lean#L341)<br>[`NumberField.Ramification.traceValuation_eq_floor`](Ch17/Lemma_17_95.lean#L380) |
| [Lemma 17.43](Ch17/Lemma_17_99.lean) | [`NumberFieldText.Ch17.inverseHerbrandDerivativeRatio_eq_psiRatio`](Ch17/Lemma_17_99.lean#L81)<br>[`NumberFieldText.Ch17.unit_norm_indices_cyclic_prime`](Ch17/Lemma_17_99.lean#L111) |
| [Lemma 17.44](Ch17/Lemma_17_107.lean) | [`NumberField.Ramification.norm_unitFiltration_succ_subset`](Ch17/Lemma_17_107.lean#L54)<br>[`NumberField.Ramification.relIndex_sup_normUnitFiltration_le_psiRatio`](Ch17/Lemma_17_107.lean#L60) |
| [Lemma 17.45](Ch17/Lemma_17_108.lean) | [`NumberField.Ramification.NormChain.equality`](Ch17/Lemma_17_108.lean#L177)<br>[`NumberFieldText.Ch17.abelian_local_norm_unit_index_eq_herbrand_ratio`](Ch17/Lemma_17_108.lean#L210) |
| [Lemma 17.47](Ch17/Lemma_17_110.lean) | [`NumberFieldText.Ch17.upper_artin_image_card`](Ch17/Lemma_17_110.lean#L23)<br>[`NumberFieldText.Ch17.upper_artin_image_trivial_iff_upper_ramification_trivial`](Ch17/Lemma_17_110.lean#L44) |
| [Theorem 17.48](Ch17/Theorem_17_111.lean) | [`NumberField.Ramification.unitFiltrationImage_eq_upperRamification`](Ch17/Theorem_17_111.lean#L97)<br>[`NumberField.Ramification.unitFiltrationImage_eq_of_family`](Ch17/Theorem_17_111.lean#L105) |
| [Theorem 17.50](Ch17/Theorem_17_113.lean) | [`NumberFieldText.Ch17.local_discriminant_exponent_eq_sum_character_conductors`](Ch17/Theorem_17_113.lean#L23) |
| [Corollary 17.52](Ch17/Corollary_17_116.lean) | [`Ideal.discriminant_eq_prod_fixedField`](Ch17/Corollary_17_116.lean#L28)<br>[`IntermediateField.finrank_fixedField_eq_prime`](Ch17/Corollary_17_116.lean#L40) |

## Chapter 18

**Zeta function relations** · 29 results

| Printed result | Selected Lean declarations |
| --- | --- |
| [Lemma 18.3](Ch18/Lemma_18_13.lean) | [`NumberField.mem_ker_cyclicSubgroupSum_iff`](Ch18/Lemma_18_13.lean#L67)<br>[`NumberField.mem_ker_cyclicSubgroupSum_iff_normMap`](Ch18/Lemma_18_13.lean#L74) |
| [Lemma 18.4](Ch18/Lemma_18_14.lean) | [`NumberField.cyclicSubgroupSum_moebiusSubgroupSum_apply`](Ch18/Lemma_18_14.lean#L172)<br>[`NumberField.cyclicSubgroupSum_moebiusSubgroupSum_of`](Ch18/Lemma_18_14.lean#L177) |
| [Lemma 18.9](Ch18/Lemma_18_20.lean) | [`NumberField.mul_trivialCoeff_le_invariantSum`](Ch18/Lemma_18_20.lean#L22) |
| [Proposition 18.17](Ch18/Proposition_18_32.lean) | [`NumberField.normRelationFunctor_map_comp_law`](Ch18/Proposition_18_32.lean#L33)<br>[`NumberField.normRelationFunctor_sigmaMap_comp`](Ch18/Proposition_18_32.lean#L37) |
| [Lemma 18.19](Ch18/Lemma_18_34.lean) | [`NumberField.characterIdempotent_orthogonal`](Ch18/Lemma_18_34.lean#L34)<br>[`NumberField.localizedCharacterIdempotents_orthogonal`](Ch18/Lemma_18_34.lean#L41) |
| [Lemma 18.20](Ch18/Lemma_18_35.lean) | [`NumberField.characterIdempotentBasis_repr_apply`](Ch18/Lemma_18_35.lean#L42)<br>[`NumberField.localizedCharacterIdempotents_basis`](Ch18/Lemma_18_35.lean#L62) |
| [Corollary 18.32](Ch18/Corollary_18_57.lean) | [`NumberField.iSupIndep_invariantsQuotient`](Ch18/Corollary_18_57.lean#L829)<br>[`NumberField.isInternal_invariantsQuotient_zLocalizationAway`](Ch18/Corollary_18_57.lean#L841) |
| [Lemma 18.33](Ch18/Lemma_18_59.lean) | [`NumberField.normRelation_sum_card_eq_zero_of_le`](Ch18/Lemma_18_59.lean#L55)<br>[`NumberField.normRelation_sum_card_eq_zero_of_relIndex_eq_top`](Ch18/Lemma_18_59.lean#L104) |
| [Theorem 18.34](Ch18/Notation_18_60.lean) | [`NormRelation.zero_atom_block`](Ch18/Notation_18_60.lean#L605)<br>[`NumberField.nonempty_invariantMultiplicitySum_equiv_of_normRelation_18_60`](Ch18/Notation_18_60.lean#L664) |
| [Lemma 18.37](Ch18/Lemma_18_64.lean) | [`NumberField.normRelation_sum_relIndex_eq_zero`](Ch18/Lemma_18_64.lean#L25) |
| [Theorem 18.38](Ch18/Theorem_18_65.lean) | [`NumberField.normRelation_prod_dedekindZeta_zpow_eq_one`](Ch18/Theorem_18_65.lean#L26) |
| [Corollary 18.40](Ch18/Corollary_18_68.lean) | [`NumberField.dedekindZeta_ratio_eq_fixedField_mul_pow`](Ch18/Corollary_18_68.lean#L26)<br>[`NumberField.dedekindZeta_pow_eq_inv_mul_fixedField_pow`](Ch18/Corollary_18_68.lean#L41) |
| [Corollary 18.41](Ch18/Corollary_18_69.lean) | [`NumberField.prod_dedekindZeta_ratio_eq_of_nontrivialCyclicSubgroups`](Ch18/Corollary_18_69.lean#L159)<br>[`NumberField.dedekindZeta_ratio_eq_prod_of_elementaryAbelian`](Ch18/Corollary_18_69.lean#L204) |
| [Proposition 18.44](Ch18/Proposition_18_76.lean) | [`NumberField.normRelation_prod_differentIdeal_zpow_eq_one_18_76`](Ch18/Proposition_18_76.lean#L24) |
| [Theorem 18.45](Ch18/Theorem_18_77.lean) | [`NumberField.normRelation_prod_discriminant_zpow_eq_one`](Ch18/Theorem_18_77.lean#L32)<br>[`NumberField.normRelation_sum_count_discriminant_eq_zero`](Ch18/Theorem_18_77.lean#L42) |
| [Theorem 18.46](Ch18/Theorem_18_78.lean) | [`NumberField.normRelation_prod_absDiscr_zpow_eq_one_18_78`](Ch18/Theorem_18_78.lean#L22) |
| [Proposition 18.52](Ch18/Proposition_18_86.lean) | [`NumberField.classNumberRegulator_mul_pow_eq_fixedField`](Ch18/Proposition_18_86.lean#L29) |
| [Proposition 18.57](Ch18/Proposition_18_111.lean) | [`NumberField.artinL_trivial_eq_dedekindZeta`](Ch18/Proposition_18_111.lean#L55)<br>[`NumberField.artinRepresentationL_eq_dirichletLSeries`](Ch18/Proposition_18_111.lean#L64) |
| [Proposition 18.58](Ch18/Proposition_18_112.lean) · [note](NOTES.md#proposition-1858) | [`NumberField.artinRepresentationL_prod`](Ch18/Proposition_18_112.lean#L83) |
| [Proposition 18.59](Ch18/Proposition_18_114.lean) · [note](NOTES.md#proposition-1859) | [`NumberField.artinRepresentationL_inflation`](Ch18/Proposition_18_114.lean#L165) |
| [Corollary 18.62](Ch18/Corollary_18_124.lean) | [`NumberField.artinL_regularCharacter`](Ch18/Corollary_18_124.lean#L24) |
| [Theorem 18.64](Ch18/Theorem_18_129.lean) | [`NumberField.normRelation_sum_induced_trivialCharacter_eq_zero_18_129`](Ch18/Theorem_18_129.lean#L20) |
| [Lemma 18.66](Ch18/Remark_18_132.lean) | [`NumberField.cyclicSubgroupCount_def`](Ch18/Remark_18_132.lean#L31)<br>[`NumberField.trivialNormCoeff_eq_sum_moebius_mul_cyclicSubgroupCount`](Ch18/Remark_18_132.lean#L37) |
| [Proposition 18.68](Ch18/Proposition_18_134.lean) | [`NumberField.exceptional_pGroup_iff_unique_subgroup_of_order`](Ch18/Proposition_18_134.lean#L53)<br>[`NumberField.stronglyExceptional_of_exceptional_pGroup`](Ch18/Proposition_18_134.lean#L68) |
| [Theorem 18.71](Ch18/Theorem_18_140.lean) | [`NumberField.exceptional_of_isExceptionalCollection`](Ch18/Theorem_18_140.lean#L19) |
| [Proposition 18.75](Ch18/Proposition_18_144.lean) | [`NumberField.mem_dSubgroup_iff_unique_central_zpowers_of_prime_order`](Ch18/Proposition_18_144.lean#L18) |
| [Theorem 18.77](Ch18/Theorem_18_147.lean) | [`NumberField.PrimePairs.strongly_of_good`](Ch18/Theorem_18_147.lean#L87)<br>[`NumberField.stronglyExceptional_iff_no_noncyclic_subgroup_order_mul_primes`](Ch18/Theorem_18_147.lean#L96) |
| [Corollary 18.78](Ch18/Corollary_18_148.lean) · [note](NOTES.md#corollary-1878) | [`NumberField.nonStronglyExceptional_eq_primitiveCoeff_or_prime_smul_le`](Ch18/Corollary_18_148.lean#L143) |
| [Corollary 18.79](Ch18/Corollary_18_149.lean) | [`NumberField.PrimePairs.transfer_log`](Ch18/Corollary_18_149.lean#L127)<br>[`NumberField.exists_dedekindZeta_product_of_not_stronglyExceptional`](Ch18/Corollary_18_149.lean#L162) |

## Chapter 19

**Infinite extensions** · 14 results

| Printed result | Selected Lean declarations |
| --- | --- |
| [Proposition 19.28](Ch19/Proposition_19_42.lean) | [`TopGrp.topologicalColimit_extension_unique`](Ch19/Proposition_19_42.lean#L127)<br>[`TopGrp.colimitTypeHomeomorph_apply`](Ch19/Proposition_19_42.lean#L154) |
| [Proposition 19.35](Ch19/Proposition_19_48.lean) | [`TopCat.isInducing_projectiveLimit_carrier`](Ch19/Proposition_19_48.lean#L38)<br>[`TopCat.continuous_projectiveLimit_π`](Ch19/Proposition_19_48.lean#L46) |
| [Theorem 19.42](Ch19/Theorem_19_55.lean) | [`nonempty_projectiveLimitCone_of_compact_t2`](Ch19/Theorem_19_55.lean#L18) |
| [Theorem 19.45](Ch19/Theorem_19_60.lean) | [`CategoryTheory.ι_colimit_subset_iso_hom`](Ch19/Theorem_19_60.lean#L30)<br>[`CategoryTheory.ι_colimit_subset_iso_inv`](Ch19/Theorem_19_60.lean#L37) |
| [Theorem 19.50](Ch19/Theorem_19_68.lean) | [`TopGrp.colimitComponentExact`](Ch19/Theorem_19_68.lean#L24) |
| [Theorem 19.52](Ch19/Theorem_19_70.lean) | [`NumberFieldText.Ch19.projectiveLimit_exact`](Ch19/Theorem_19_70.lean#L24) |
| [Lemma 19.58](Ch19/Lemma_19_78.lean) · [note](NOTES.md#lemma-1958) | [`Ch19.isTopologicalBasis_kernelCosetFamily`](Ch19/Lemma_19_78.lean#L103) |
| [Theorem 19.59](Ch19/Theorem_19_79.lean) · [note](NOTES.md#theorem-1959) | [`NumberFieldText.Ch19.dense_projectiveLimit_iff_full_coordinate_images`](Ch19/Theorem_19_79.lean#L51)<br>[`Ch19.dense_finiteGroupLimit_iff_full_coordinate_images`](Ch19/Theorem_19_79.lean#L97) |
| [Proposition 19.63](Ch19/Proposition_19_83.lean) | [`ProfiniteGrp.abelianizationLimitIso_hom_π`](Ch19/Proposition_19_83.lean#L160)<br>[`ProfiniteGrp.abelianizationLimitIso_apply`](Ch19/Proposition_19_83.lean#L169) |
| [Proposition 19.67](Ch19/Proposition_19_89.lean) | [`FiniteGaloisIntermediateFields.galoisLimitColimitCollapse_spec`](Ch19/Proposition_19_89.lean#L43)<br>[`FiniteGaloisIntermediateFields.exists_mem_finiteGaloisIntermediateField`](Ch19/Proposition_19_89.lean#L48) |
| [Proposition 19.69](Ch19/Proposition_19_91.lean) | [`IntermediateField.exists_algHom_of_isAlgClosure`](Ch19/Proposition_19_91.lean#L20) |
| [Theorem 19.80](Ch19/Theorem_19_105.lean) | [`NumberFieldText.Ch19.abelianizedStageGaloisEquiv_restrict`](Ch19/Theorem_19_105.lean#L37)<br>[`NumberFieldText.Ch19.maximalAbelianGaloisEquivCommutatorFixedStageLimit`](Ch19/Theorem_19_105.lean#L75) |
| [Proposition 19.86](Ch19/Proposition_19_116.lean) | [`NumberField.PontryaginDual.finite_additiveDual`](Ch19/Proposition_19_116.lean#L39)<br>[`NumberField.PontryaginDual.colimit_character_profinite`](Ch19/Proposition_19_116.lean#L54) |
| [Proposition 19.87](Ch19/Proposition_19_118.lean) | [`NumberField.PontryaginDual.isLocallyConstant_profinite_character`](Ch19/Proposition_19_118.lean#L75)<br>[`NumberField.PontryaginDual.projectiveLimitCharacterIso`](Ch19/Proposition_19_118.lean#L104) |

## Chapter 20

**Idèlic class field theory** · 15 results

| Printed result | Selected Lean declarations |
| --- | --- |
| [Lemma 20.2](Ch20/Lemma_20_3.lean) | [`NumberField.locallyCompactSpace_sAdeleRing`](Ch20/Lemma_20_3.lean#L26) |
| [Lemma 20.5](Ch20/Lemma_20_9.lean) | [`NumberField.locallyCompactSpace_adeleRing`](Ch20/Lemma_20_9.lean#L27) |
| [Proposition 20.7](Ch20/Proposition_20_13.lean) | [`NumberField.AdeleRing.principalSubgroup_sup_SAdeleRingBase_empty`](Ch20/Proposition_20_13.lean#L75)<br>[`NumberField.AdeleRing.principalSubgroup_sup_SAdeleRingBase_empty_iff`](Ch20/Proposition_20_13.lean#L99) |
| [Theorem 20.8](Ch20/Theorem_20_14.lean) | [`NumberField.existsUnique_adele_fundamental_representative`](Ch20/Theorem_20_14.lean#L30)<br>[`NumberField.compactSpace_adeleRing_quotient`](Ch20/Theorem_20_14.lean#L95) |
| [Proposition 20.11](Ch20/Proposition_20_19.lean) | [`NumberField.principalIdeleSubgroup_discrete`](Ch20/Proposition_20_19.lean#L24)<br>[`NumberField.isDiscrete_principalIdeleSubgroup`](Ch20/Proposition_20_19.lean#L43) |
| [Proposition 20.18](Ch20/Proposition_20_29.lean) | [`NumberField.exists_nonzero_le_place_bounds`](Ch20/Proposition_20_29.lean#L79) |
| [Theorem 20.19](Ch20/Theorem_20_30.lean) | [`NumberField.IdeleBounds.compact_fiber`](Ch20/Theorem_20_30.lean#L235)<br>[`NumberField.compactSpace_ideleClassGroupNormKernel`](Ch20/Theorem_20_30.lean#L252) |
| [Lemma 20.20](Ch20/Lemma_20_31.lean) | [`IsNonarchimedeanLocalField.exists_higherUnitGroup_le_of_isOpen`](Ch20/Lemma_20_31.lean#L55)<br>[`NumberField.isOpen_infiniteCompletionUnitSubgroup_iff`](Ch20/Lemma_20_31.lean#L65) |
| [Lemma 20.22](Ch20/Lemma_20_34.lean) | [`NumberField.Modulus.rayIdeleSubgroup_isOpen`](Ch20/Lemma_20_34.lean#L26) |
| [Proposition 20.23](Ch20/Proposition_20_35.lean) | [`NumberField.isOpen_ideleSubgroup_iff_exists_rayIdeleSubgroup`](Ch20/Proposition_20_35.lean#L87) |
| [Lemma 20.25](Ch20/Lemma_20_40.lean) | [`NumberField.Modulus.oneModIdeleSubgroup_inf_principalIdeleSubgroup`](Ch20/Lemma_20_40.lean#L221)<br>[`NumberField.Modulus.oneModIdeleSubgroup_mk_surjective`](Ch20/Lemma_20_40.lean#L235) |
| [Lemma 20.26](Ch20/Lemma_20_41.lean) | [`NumberField.Modulus.oneModIdeleSubgroup_quotientMulEquiv_one`](Ch20/Lemma_20_41.lean#L88)<br>[`NumberField.Modulus.oneModIdeleSubgroup_quotientMulEquiv_two`](Ch20/Lemma_20_41.lean#L93) |
| [Theorem 20.29](Ch20/Theorem_20_50.lean) | [`NumberField.exists_ideleGlobalReciprocity_openSubgroup_orderIso`](Ch20/Theorem_20_50.lean#L25) |
| [Proposition 20.31](Ch20/Proposition_20_66.lean) · [note](NOTES.md#proposition-2031) | [`NumberField.AdeleRing.canonical_fixedPoints_eq`](Ch20/Proposition_20_66.lean#L36)<br>[`NumberField.IdeleGroup.canonical_fixedPoints_eq`](Ch20/Proposition_20_66.lean#L59) |
| [Proposition 20.37](Ch20/Proposition_20_73.lean) | [`NumberField.IdeleNormDescent.ker_at_level`](Ch20/Proposition_20_73.lean#L305)<br>[`NumberField.ideleGlobalReciprocity_restrict_ker_eq_norm_range`](Ch20/Proposition_20_73.lean#L343) |
