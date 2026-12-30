/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_12.ch3_sec3_12_theorem_3_37.PointedCore
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_12.ch3_sec3_12_theorem_3_37.Recession
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_10.ch3_sec3_10_theorem_3_33
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_11.ch3_sec3_11_theorem_3_35

#check mem_extremePoints_iff_left
#check IsExtreme.left_mem_of_mem_openSegment
#check IsExtreme.right_mem_of_mem_openSegment
#check LinearMap.image_convexHull
#check Set.image_add
#check Set.image_image
#check is_polyhedron_iff_eq_polytope_add_finitely_generated_cone
#check polyhedron_recessionCone_eq_finitely_generated_cone
#check vectorSpan_eq_span_vsub_set_right
#check Submodule.finrank_sup_span_singleton
#check Submodule.finrank_quotient_add_finrank
#check LinearMap.ker_eq_bot
#check isMinimalFaceOf_iff
#check isExtreme_singleton
#check Set.Nonempty.image
#check PointedCone.subset_hull
#check Matrix.mulVec_smul
#check Fin.snoc_init_self
#check Fin.init_snoc
#check Fin.snoc_last
#check Fin.snoc_castSucc
#check is_polyhedral_cone_iff
#check mem_active_constraint_face_iff
#check finrank_matrix_kernel_eq_ambient_sub_rank
#check LinearIndependent.rank_matrix
#check exists_smul_eq_of_finrank_eq_one
#check Submodule.mem_span_singleton
-- The decomposition proof uses these concrete quotient and face operations.
#check Set.extremePoints
#check IsExposed.isExtreme
#check IsExposed.refl
#check mem_openSegment_iff_div
#check Submodule.eq_of_le_of_finrank_eq
#check LinearMap.finrank_range_add_finrank_ker
#check LinearMap.ker_eq_bot'
#check Fin.init
#check Fin.snoc
#check polyhedron_recessionCone_eq_homogeneous_solution_set
#check linealityQuotientCoordinateMap_ker
#check recessionCone_linearImage_eq_image_recessionCone_of_polyhedron
#check mem_cone_add_lineality_of_linealityQuotientCoordinateMap_mem_coneImage
