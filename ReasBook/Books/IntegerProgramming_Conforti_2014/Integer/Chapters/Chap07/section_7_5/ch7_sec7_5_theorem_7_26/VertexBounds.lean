/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap07.section_7_5.ch7_sec7_5_theorem_7_26.LoopCost
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap03.section_3_13.ch3_sec3_13_theorem_3_38

/-! Bounded members of a well-described family. The vertex bound from
Theorem 3.38 is chosen once, independently of the dimension and the input.
The vertex set is used only in the proof of the size parameters. -/
namespace EllipsoidCut.Grid
open EncodingSize
open scoped Matrix
variable {n m : ℕ}

def countBits (n H : ℕ) := (1+H+H)*n

/-- Rational numerator magnitudes, denominator magnitudes and signs suffice
to encode distinct vertices. In particular the logarithm of the count is
bounded independently of the number of inequalities. -/
lemma vertex_list {P : Set (V n)} (hc : Convex ℝ P) (hcomp : IsCompact P)
    {H : ℕ} (small : ∀ x ∈ P.extremePoints ℝ, ∃ v : Vec n,
      x = FixedQuery.realVec v ∧ rationalVector v ≤ H) :
    ∃ k : ℕ, ∃ v : Fin k → Vec n,
      P = convexHull ℝ (Set.range fun i => FixedQuery.realVec (v i)) ∧
      (∀ i, rationalVector (v i) ≤ H) ∧ k ≤ 2^countBits n H := by
  classical
  let X := ↥(P.extremePoints ℝ)
  choose v hv hw using (fun x : X => small x x.property)
  let C := Fin n → Bool × Fin (2^H) × Fin (2^H)
  have hbits (x : X) (i : Fin n) : (v x i).num.natAbs < 2^H ∧ (v x i).den < 2^H := by
    have h := (coord_bits (v x) i).trans (hw x)
    rw [rational_eq] at h
    exact ⟨Nat.size_le.mp (by omega),Nat.size_le.mp (by omega)⟩
  let code : X → C := fun x i =>
    (decide ((v x i).num < 0),⟨_,(hbits x i).1⟩,⟨_,(hbits x i).2⟩)
  have inj : Function.Injective code := by
    intro x y e
    have he : v x = v y := by
      funext i
      have hi := congrFun e i
      simp only [code,Prod.mk.injEq,Fin.mk.injEq,decide_eq_decide] at hi
      exact Rat.ext (by omega) hi.2.2
    exact Subtype.ext ((hv x).trans (by rw [he,← hv y]))
  letI : Finite X := Finite.of_injective code inj
  letI : Fintype X := Fintype.ofFinite X
  let f := (Fintype.equivFin X).symm
  refine ⟨Fintype.card X,fun i => v (f i),?_,fun i => hw (f i),?_⟩
  · have he : (Set.range fun i => FixedQuery.realVec (v (f i))) = P.extremePoints ℝ := by
      ext x
      constructor
      · rintro ⟨i,rfl⟩
        dsimp only
        rw [← hv]
        exact (f i).property
      · intro hx
        obtain ⟨i,hi⟩ := f.surjective ⟨x,hx⟩
        exact ⟨i,by dsimp only; rw [hi,← hv]⟩
    have hf := Set.finite_range (fun i => FixedQuery.realVec (v (f i)))
    rw [he] at hf ⊢
    have h := closure_convexHull_extremePoints hcomp hc
    rw [(hf.isCompact_convexHull ℝ).isClosed.closure_eq] at h
    exact h.symm
  · apply (Fintype.card_le_of_injective code inj).trans
    simp only [C,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,
      countBits,pow_mul,pow_add,pow_one,mul_assoc,le_refl]

lemma compact_matrix (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (hb : Bornology.IsBounded (rational_matrix_polyhedron A b)) :
    IsCompact (rational_matrix_polyhedron A b) := by
  apply Metric.isCompact_of_isClosed_isBounded _ hb
  have e : rational_matrix_polyhedron A b =
      ⋂ i, {x : V n | FixedQuery.realVec (A i) ⬝ᵥ x ≤ (b i:ℝ)} := by
    ext x
    rw [mem_rational_matrix_polyhedron,Set.mem_iInter]
    rfl
  rw [e]
  exact isClosed_iInter fun i => isClosed_le (by unfold dotProduct; fun_prop) continuous_const

theorem bounded_generators :
    ∃ π : Polynomial ℕ, ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
      (L : ℕ), (∀ i j, rational (A i j) ≤ L) → (∀ i, rational (b i) ≤ L) →
      Bornology.IsBounded (rational_matrix_polyhedron A b) →
      ∃ k : ℕ, ∃ v : Fin k → Vec n,
        rational_matrix_polyhedron A b = convexHull ℝ (Set.range fun i => FixedQuery.realVec (v i)) ∧
        (∀ i, rationalVector (v i) ≤ π.eval (n+L)) ∧ k ≤ 2^countBits n (π.eval (n+L)) := by
  obtain ⟨π,hπ⟩ := rational_vertices_have_polynomially_bounded_encoding_size
  refine ⟨π,?_⟩
  intro m n A b L hA hb hbounded
  exact vertex_list (convex_polyhedron_le_set_local _ _) (compact_matrix A b hbounded)
    (hπ A b L hA hb)

/-- The bounded case of Remark 7.25 with the polynomial outside the family. -/
theorem family_generators {ι : Type*} {length dim : ι → ℕ}
    {P : ∀ i, Set (Fin (dim i) → ℝ)} (h : IsWellDescribedFamily length dim P) :
    ∃ σ : Polynomial ℕ, ∀ i, Bornology.IsBounded (P i) →
      ∃ k : ℕ, ∃ v : Fin k → Vec (dim i),
        P i = convexHull ℝ (Set.range fun j => FixedQuery.realVec (v j)) ∧
        (∀ j, rationalVector (v j) ≤ σ.eval (length i)) ∧
        k ≤ 2^countBits (dim i) (σ.eval (length i)) := by
  obtain ⟨π,hπ⟩ := bounded_generators
  obtain ⟨p,hp⟩ := (isWellDescribedFamily_iff length dim P).mp h
  refine ⟨π.comp (Polynomial.X + p),fun i hb => ?_⟩
  obtain ⟨hd,m,A,b,e,ha,hb'⟩ := hp i
  rw [e] at hb ⊢
  obtain ⟨k,v,hv,hw,hk⟩ := hπ A b _ ha hb' hb
  simp only [Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X]
  have hu := poly_mono π (Nat.add_le_add_right hd (p.eval (length i)))
  refine ⟨k,v,hv,fun j => (hw j).trans hu,hk.trans ?_⟩
  unfold countBits
  gcongr; norm_num

lemma abs_le_pow {v : ℚ} {H : ℕ} (h : rational v ≤ H) : |(v:ℝ)| ≤ 2^H := by
  rw [rational_eq] at h
  have ha : v.num.natAbs < 2^H := Nat.size_le.mp (by omega)
  rw [Rat.cast_def,abs_div,abs_of_pos (by exact_mod_cast v.den_pos : (0:ℝ)<v.den)]
  apply le_trans (div_le_self (abs_nonneg _) (by exact_mod_cast (show 1 ≤ v.den from v.den_pos)))
  rw [← Int.cast_abs,← Int.natCast_natAbs]
  exact_mod_cast ha.le

lemma outer {P : Set (V n)} {v : Fin m → Vec n} {H : ℕ}
    (e : P = convexHull ℝ (Set.range fun j => FixedQuery.realVec (v j)))
    (hw : ∀ i, rationalVector (v i) ≤ H) : P ⊆ ball 0 (2^(n+H)) := by
  intro x hx
  have bound (j : Fin n) : |x j| ≤ (2:ℝ)^H := by
    rw [e] at hx
    change x ∈ {x : V n | |x j| ≤ (2:ℝ)^H}
    apply convexHull_min _ _ hx
    · rintro _ ⟨i,rfl⟩
      exact abs_le_pow ((coord_bits (v i) j).trans (hw i))
    · intro x hx y hy a b ha hb hab
      simp only [Set.mem_setOf_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at *
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
      exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by rw [← add_mul,hab,one_mul])
  simp only [ball,Set.mem_setOf_eq,sub_zero,dotProduct,← pow_two]
  calc
    _ ≤ ∑ _ : Fin n, ((2:ℝ)^H)^2 :=
      Finset.sum_le_sum fun i _ => by simpa using pow_le_pow_left₀ (abs_nonneg _) (bound i) 2
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,pow_add,mul_pow]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (show (n:ℝ) ≤ 2^n by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le).trans
        (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))

end EllipsoidCut.Grid

namespace EllipsoidCut.Grid
open EncodingSize
open scoped Matrix
variable {n m k : ℕ}

def gapBits (n L H : ℕ) := 4*(L+(2*(n*L+H)+3)+2)+15
def insideBits (n L H : ℕ) := (n+L) + (countBits n H + gapBits n L H)

/-- A strictly positive rational slack cannot be arbitrarily small. -/
lemma positive_gap {q : ℚ} {H : ℕ} (h : rational q ≤ H) (hp : 0 < q) :
    ((2:ℝ)^H)⁻¹ ≤ (q:ℝ) := by
  have hd : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
  have hn : (1:ℝ) ≤ q.num := by exact_mod_cast (show (1:ℤ) ≤ q.num from Rat.num_pos.mpr hp)
  have hb : q.den < 2^H := Nat.size_le.mp (by rw [rational_eq] at h; omega)
  rw [Rat.cast_def,← one_div]
  exact (one_div_le_one_div_of_le hd (by exact_mod_cast hb.le)).trans
    (div_le_div_of_nonneg_right hn hd.le)

lemma slack {a v : Vec n} {b : ℚ} {L H : ℕ}
    (ha : ∀ j, rational (a j) ≤ L) (hb : rational b ≤ L) (hv : rationalVector v ≤ H)
    (hs : FixedQuery.realVec a ⬝ᵥ FixedQuery.realVec v < (b:ℝ)) :
    ((2:ℝ)^gapBits n L H)⁻¹ ≤ (b:ℝ) - FixedQuery.realVec a ⬝ᵥ FixedQuery.realVec v := by
  have hd := (dot_bits a v).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add (vec_le ha) hv)) 3)
  have h := ((Cell.read_safe hb).sub (Cell.read_safe hd)).1
  rw [Cell.sub_val] at h
  rw [← FixedQuery.cast_dot] at hs ⊢
  rw [← Rat.cast_sub]
  exact positive_gap h (sub_pos.mpr (by exact_mod_cast hs))

/-- An open set cannot lie in a nontrivial affine hyperplane. -/
lemma strict_generator {a : V n} {b : ℝ} {P : Set (V n)}
    {v : Fin k → Vec n} (hP : P = convexHull ℝ (Set.range fun j => FixedQuery.realVec (v j)))
    (hi : (interior P).Nonempty) (ha : a ≠ 0) (h : ∀ x ∈ P, a ⬝ᵥ x ≤ b) :
    ∃ j, a ⬝ᵥ FixedQuery.realVec (v j) < b := by
  by_contra! hh
  have hlow : P ⊆ {x | b ≤ a ⬝ᵥ x} := by
    rw [hP]
    apply convexHull_min
    · rintro _ ⟨i,rfl⟩
      exact hh i
    · intro x hx y hy u w hu hw hw'
      simp only [Set.mem_setOf_eq,dotProduct_add,dotProduct_smul,smul_eq_mul] at *
      exact (show b = u*b+w*b by rw [← add_mul,hw',one_mul]).le.trans
        (add_le_add (mul_le_mul_of_nonneg_left hx hu) (mul_le_mul_of_nonneg_left hy hw))
  obtain ⟨x,hx⟩ := hi
  have hx' : b ≤ a ⬝ᵥ x := hlow (interior_subset hx)
  have hcont : Continuous (fun t : ℝ => x+t • a) := by fun_prop
  have h0 : (0:ℝ) ∈ (fun t : ℝ => x+t • a) ⁻¹' interior P := by simpa
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage hcont) 0 h0
  have hm : x+(r/2) • a ∈ interior P := hs (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity)]; linarith)
  have he := h _ (interior_subset hm)
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul] at he
  have hp : 0 < a ⬝ᵥ a := by simpa using positive (Q:=(1:M n)) Matrix.PosDef.one ha
  linarith only [he,hx',mul_pos hr hp]

lemma perturb {a : Vec n} {L J : ℕ} (ha : ∀ j, rational (a j) ≤ L)
    {z x : V n} (hx : x ∈ ball z ((2^((n+L)+J))⁻¹)) :
    FixedQuery.realVec a ⬝ᵥ (x-z) ≤ ((2:ℝ)^J)⁻¹ := by
  let r := ((2:ℝ)^((n+L)+J))⁻¹
  have h (i : Fin n) : |(x-z) i| ≤ r := by
    apply le_of_sq_le_sq _ (by unfold r; positivity)
    rw [sq_abs]
    exact (Finset.single_le_sum (f:=fun j => ((x-z) j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans (by
        simpa only [ball,dotProduct,pow_two] using hx)
  calc
    _ ≤ ∑ _ : Fin n, (2:ℝ)^L*r := by
      refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (abs_le_pow (ha i)) (h i) (abs_nonneg _) (by positivity)
    _ = (n:ℝ) * (2^L*r) := by simp
    _ ≤ 2^n * (2^L*r) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le) (by unfold r; positivity)
    _ = _ := by unfold r; rw [pow_add,pow_add]; field_simp

/-- Averaging *all* vertices works in the proof: the logarithm of the
number of summands is small. No enumeration is needed by the algorithm. -/
theorem inner {A : Matrix (Fin m) (Fin n) ℚ} {b : Fin m → ℚ}
    {L H : ℕ} (hA : ∀ i j, rational (A i j) ≤ L) (hb : ∀ i, rational (b i) ≤ L)
    {v : Fin k → Vec n}
    (e : rational_matrix_polyhedron A b = convexHull ℝ (Set.range fun j => FixedQuery.realVec (v j)))
    (hw : ∀ i, rationalVector (v i) ≤ H) (hk : k ≤ 2^countBits n H)
    (hi : (interior (rational_matrix_polyhedron A b)).Nonempty) :
    ∃ z : V n, ball z ((2^insideBits n L H)⁻¹) ⊆ rational_matrix_polyhedron A b := by
  let P := rational_matrix_polyhedron A b
  have hk0 : 0 < k := by
    by_contra! h
    have he : (Set.range fun j => FixedQuery.realVec (v j)) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨i,rfl⟩
      exact Nat.not_lt_of_ge (show k ≤ i.val by omega) i.isLt
    rw [e,he,convexHull_empty,interior_empty] at hi
    exact hi.ne_empty rfl
  have hkr : 0 < (k:ℝ) := by exact_mod_cast hk0
  let z := (k:ℝ)⁻¹ • ∑ j, FixedQuery.realVec (v j)
  refine ⟨z,fun x hx => (mem_rational_matrix_polyhedron A b x).mpr (fun i => ?_)⟩
  let a := FixedQuery.realVec (A i)
  have valid (u : V n) (hu : u ∈ P) : a ⬝ᵥ u ≤ (b i:ℝ) :=
    (mem_rational_matrix_polyhedron A b u).mp hu i
  change a ⬝ᵥ x ≤ (b i:ℝ)
  by_cases ha : a = 0
  · obtain ⟨y,hy⟩ := hi
    simpa [ha] using valid y (interior_subset hy)
  obtain ⟨j,hj⟩ := strict_generator e hi ha valid
  let d := fun j => (b i:ℝ) - a ⬝ᵥ FixedQuery.realVec (v j)
  have hd (j : Fin k) : 0 ≤ d j := sub_nonneg.mpr (valid _ (by
    unfold P; rw [e]; exact subset_convexHull ℝ _ ⟨j,rfl⟩))
  have hs : ((2:ℝ)^gapBits n L H)⁻¹ ≤ ∑ j, d j :=
    (slack (hA i) (hb i) (hw j) hj).trans
      (Finset.single_le_sum (f:=d) (fun i _ => hd i) (Finset.mem_univ j))
  have hm : ((2:ℝ)^(countBits n H + gapBits n L H))⁻¹ ≤ (b i:ℝ) - a ⬝ᵥ z := by
    rw [pow_add,mul_inv]
    have h1 : ((2:ℝ)^countBits n H)⁻¹ ≤ (k:ℝ)⁻¹ := inv_anti₀ hkr (by exact_mod_cast hk)
    apply (mul_le_mul h1 hs (by positivity) (by positivity)).trans_eq
    simp only [z,d,dotProduct_smul,dotProduct_sum,smul_eq_mul,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  have hpert := perturb (J:=countBits n H + gapBits n L H) (hA i) hx
  rw [dotProduct_sub] at hpert
  exact sub_le_sub_iff_right _ |>.mp (hpert.trans hm)

end EllipsoidCut.Grid
