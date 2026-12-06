/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch18.Theorem_18_1_1
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
@[expose] public section
namespace ANTLocal.Ch18
namespace FullVectorMinpoly

open Polynomial UniqueFactorizationMonoid
open scoped BigOperators
open Function

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private noncomputable abbrev act (t : Module.End F V) (p : F[X]) (v : V) : V := (aeval t p) v

private theorem act_mul (t : Module.End F V) (a b : F[X]) (v : V) :
    act t (a*b) v = act t a (act t b v) := by
  change (aeval t (a*b)) v = _
  rw [map_mul]
  rfl

private theorem act_comm (t : Module.End F V) (a b : F[X]) (v : V) :
    act t a (act t b v) = act t b (act t a v) := by
  rw [← act_mul, mul_comm, act_mul]

private theorem act_zero (t : Module.End F V) (a : F[X]) : act t a 0 = 0 :=
  map_zero (aeval t a)

private theorem act_vec_add (t : Module.End F V) (a : F[X]) (u v : V) :
    act t a (u+v) = act t a u + act t a v := map_add (aeval t a) u v

private theorem act_add (t : Module.End F V) (a b : F[X]) (v : V) :
    act t (a+b) v = act t a v + act t b v := by simp [act]

private theorem ann_of_dvd (t : Module.End F V) {a b : F[X]} {v : V}
    (h : a ∣ b) (ha : act t a v = 0) : act t b v = 0 := by
  obtain ⟨c,rfl⟩ := h
  rw [mul_comm, act_mul, ha, act_zero]

private theorem zero_of_coprime_ann (t : Module.End F V) {f g : F[X]} {v : V}
    (hcop : IsCoprime f g) (hf : act t f v = 0) (hg : act t g v = 0) : v = 0 := by
  obtain ⟨a,b,h⟩ := hcop
  have h1 : act t (a*f+b*g) v = act t 1 v := congrArg (fun q => act t q v) h
  rw [act_add, act_mul, act_mul, hf, hg, act_zero, act_zero, zero_add] at h1
  simpa [act] using h1.symm

/-- Annihilation of the sum of two coprime primary parts is equivalent
to divisibility by the product of their exact annihilators. -/
theorem add_annihilator_iff (t : Module.End F V) {f g : F[X]} {u v : V}
    (hc : IsCoprime f g) (hu : ∀ q : F[X], (aeval t q) u = 0 ↔ f ∣ q)
    (hv : ∀ q : F[X], (aeval t q) v = 0 ↔ g ∣ q) (q : F[X]) :
    (aeval t q) (u+v) = 0 ↔ f*g ∣ q := by
  have hf : act t f u = 0 := (hu _).mpr dvd_rfl
  have hg : act t g v = 0 := (hv _).mpr dvd_rfl
  constructor
  · intro h
    have hsum : act t q u + act t q v = 0 := by simpa only [map_add] using h
    have annGv : act t g (act t q v) = 0 := by rw [act_comm, hg, act_zero]
    have annFu : act t f (act t q u) = 0 := by rw [act_comm, hf, act_zero]
    have annGu : act t g (act t q u) = 0 := by
      have he : act t g (act t q u + act t q v) = act t g 0 :=
        congrArg (act t g) hsum
      simpa only [act_vec_add, annGv, add_zero, act_zero] using he
    have hu0 : act t q u = 0 := zero_of_coprime_ann t hc annFu annGu
    have hv0 : act t q v = 0 := by rwa [hu0, zero_add] at hsum
    exact hc.mul_dvd ((hu _).mp hu0) ((hv _).mp hv0)
  · intro h
    rw [map_add, (hu _).mpr ((dvd_mul_right f g).trans h),
      (hv _).mpr ((dvd_mul_left g f).trans h), add_zero]

private theorem finite_sum_annihilator_iff (t : Module.End F V) {ι : Type*}
    (s : Finset ι) (f : ι → F[X]) (v : ι → V)
    (hc : (s : Set ι).Pairwise (IsCoprime on f))
    (hv : ∀ i ∈ s, ∀ q : F[X], (aeval t q) (v i) = 0 ↔ f i ∣ q) :
    ∀ q : F[X], (aeval t q) (∑ i ∈ s, v i) = 0 ↔ (∏ i ∈ s, f i) ∣ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    intro q
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    refine add_annihilator_iff t ?_ (hv i (Finset.mem_insert_self ..)) ?_ q
    · apply IsCoprime.prod_right
      intro j hj
      exact hc (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hj) (by
        intro e; subst j; exact hi hj)
    · exact ih (hc.mono (by simp))
        (fun j hj => hv j (Finset.mem_insert_of_mem hj))

/-- If one fewer power of an irreducible does not annihilate the vector,
then every annihilator is a multiple of the full power. -/
theorem primary_annihilator_iff (t : Module.End F V) (f : F[X]) (e : ℕ)
    (hf : Irreducible f) {v : V}
    (ha : (aeval t (f ^ e)) v = 0) (hmin : (aeval t (f ^ (e - 1))) v ≠ 0)
    (q : F[X]) : (aeval t q) v = 0 ↔ f ^ e ∣ q := by
  classical
  constructor
  · intro hq
    let g := EuclideanDomain.gcd (f ^ e) q
    have hga : act t g v = 0 := by
      change act t (f ^ e) v = 0 at ha
      change act t q v = 0 at hq
      unfold g
      rw [EuclideanDomain.gcd_eq_gcd_ab, act_add, mul_comm (f ^ e) _, mul_comm q _,
        act_mul, act_mul, ha, hq, act_zero, act_zero, zero_add]
    obtain ⟨j,hj,he⟩ := (dvd_prime_pow hf.prime e).mp (EuclideanDomain.gcd_dvd_left (f ^ e) q)
    have heq : j = e := by
      by_contra hne
      have hl : j ≤ e-1 := by omega
      exact hmin (ann_of_dvd t (he.dvd.trans (pow_dvd_pow f hl)) hga)
    rw [heq] at he
    exact he.symm.dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
  · exact fun h => ann_of_dvd t h ha

/-- A nonzero operator minimal polynomial is also the exact annihilator
of one vector. This form keeps the construction independent of the
representation of a vector's normalized minimal polynomial. -/
theorem exists_vector_annihilator_iff (t : Module.End F V) (h : minpoly F t ≠ 0) :
    ∃ v : V, ∀ q : F[X], (aeval t q) v = 0 ↔ minpoly F t ∣ q := by
  classical
  let m := minpoly F t
  let fs := normalizedFactors m
  let s := fs.toFinset
  let e (f : F[X]) := fs.count f
  let power (f : F[X]) := f ^ e f
  let other (f : F[X]) := ∏ g ∈ s.erase f, power g
  have hm : m.Monic := minpoly.monic ((minpoly.ne_zero_iff (x := t)).mp h)
  have hfactor : (∏ f ∈ s, power f) = m := by
    have hprod := Polynomial.leadingCoeff_mul_prod_normalizedFactors m
    rw [hm.leadingCoeff, map_one, one_mul, Finset.prod_multiset_count] at hprod
    exact hprod
  have irr (f : F[X]) (hf : f ∈ s) : Irreducible f :=
    irreducible_of_normalized_factor _ (Multiset.mem_toFinset.mp hf)
  have sep (f : F[X]) (hf : f ∈ s) : power f * other f = m := by
    exact (Finset.mul_prod_erase s power hf).trans hfactor
  have ep (f : F[X]) (hf : f ∈ s) : 0 < e f :=
    Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hf)
  have pieces (f : F[X]) (hf : f ∈ s) :
      ∃ v : V, ∀ q : F[X], (aeval t q) v = 0 ↔ power f ∣ q := by
    let c := f ^ (e f - 1) * other f
    have cf : c*f = m := by
      calc
        c*f = f ^ (e f - 1)*f*other f := by dsimp [c]; ring
        _ = power f * other f := by rw [← pow_succ, Nat.sub_add_cancel (ep f hf)]
        _ = m := sep f hf
    have c0 : c ≠ 0 := by
      intro z
      exact h (by simpa [z] using cf.symm)
    have hn : (aeval t c : Module.End F V) ≠ 0 := by
      intro hz
      have hdvd : m ∣ c := minpoly.dvd F t hz
      have hd := Polynomial.natDegree_le_of_dvd hdvd c0
      rw [← cf, Polynomial.natDegree_mul c0 (irr f hf).ne_zero] at hd
      have hp := (irr f hf).natDegree_pos
      omega
    have hu : ∃ u : V, (aeval t c) u ≠ 0 := by
      by_contra! hh
      apply hn
      ext u
      exact hh u
    obtain ⟨u, hu⟩ := hu
    let v := (aeval t (other f)) u
    have hv0 : act t (f ^ e f) v = 0 := by
      change act t (power f) (act t (other f) u) = 0
      rw [← act_mul, sep f hf]
      change (aeval t m) u = 0
      rw [show aeval t m = 0 from minpoly.aeval F t]
      rfl
    have hv1 : act t (f ^ (e f - 1)) v ≠ 0 := by
      change act t (f ^ (e f - 1)) (act t (other f) u) ≠ 0
      rw [← act_mul]
      exact hu
    exact ⟨v,primary_annihilator_iff t f (e f) (irr f hf) hv0 hv1⟩
  let v (f : F[X]) : V := if hf : f ∈ s then Classical.choose (pieces f hf) else 0
  have hv (f : F[X]) (hf : f ∈ s) (q : F[X]) :
      (aeval t q) (v f) = 0 ↔ power f ∣ q := by
    unfold v
    rw [dif_pos hf]
    exact Classical.choose_spec (pieces f hf) q
  have hc : (s : Set F[X]).Pairwise (IsCoprime on power) := by
    intro f hf g hg hne
    have hf' : f ∈ fs := Multiset.mem_toFinset.mp hf
    have hg' : g ∈ fs := Multiset.mem_toFinset.mp hg
    have hfg : IsCoprime f g := by
      rcases (irr f hf).isCoprime_or_dvd g with hc | hd
      · exact hc
      · have ha := (irr f hf).associated_of_dvd (irr g hg) hd
        exact (hne (mem_normalizedFactors_eq_of_associated hf' hg' ha)).elim
    exact hfg.pow
  refine ⟨∑ f ∈ s, v f, fun q => ?_⟩
  simpa only [hfactor] using finite_sum_annihilator_iff t s power v hc hv q

end FullVectorMinpoly

/-- A vector whose monic annihilator generates the same ideal as the
operator minimal polynomial. The checked generator is definitionally
equal to the original vector minimal polynomial. -/
theorem exists_vector_with_full_minpoly {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (t : Module.End F V) (h : minpoly F t ≠ 0) :
    ∃ v : V, GeneratingPolynomial.checkedVectorMinpoly t v = minpoly F t := by
  obtain ⟨v,hv⟩ := FullVectorMinpoly.exists_vector_annihilator_iff t h
  let k := GeneratingPolynomial.checkedVectorMinpoly t v
  let m := minpoly F t
  have hk (q : Polynomial F) : (Polynomial.aeval t q) v = 0 ↔ k ∣ q :=
    GeneratingPolynomial.checkedVectorAnnihilator_mem_iff_dvd t v q
  have km : k ∣ m := (hk _).mp ((hv _).mpr dvd_rfl)
  have mk : m ∣ k := (hv _).mp ((hk _).mpr dvd_rfl)
  have hn : k ≠ 0 := ne_zero_of_dvd_ne_zero h km
  have hkm : k.Monic := (GeneratingPolynomial.checkedVectorMinpoly_monic_or_zero t v).resolve_right hn
  have hmm : m.Monic := minpoly.monic ((minpoly.ne_zero_iff (x := t)).mp h)
  exact ⟨v, Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmm hkm mk
    (Polynomial.natDegree_le_of_dvd km h)⟩

end ANTLocal.Ch18
