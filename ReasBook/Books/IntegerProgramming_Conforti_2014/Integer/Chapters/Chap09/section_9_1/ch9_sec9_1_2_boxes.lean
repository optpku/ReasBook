/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_theorem_9_10
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_theorem_9_7.Stream

/-! A fixed program per dimension, with unbounded coordinates. The first
stage computes the center of half-unit boxes from their upper facets.
The second stage works for any rational matrix and integral center. -/
namespace FlatnessBits
open Stream FlatnessGeometry FlatnessSupport
open scoped Matrix

variable {n : ℕ}

def centerBlock (n : ℕ) : Block :=
  skipData n n ⊙ₛ emitBit false ⊙ₛ repeatB (copyBit ⊙ₛ copyNat ⊙ₛ skipNat) n

theorem read_integers (z : Fin n → ℤ) :
    Reads (repeatB (copyBit ⊙ₛ copyNat ⊙ₛ skipNat) n)
      (rationals fun i ↦ (z i : ℚ)) (vector z) := by
  have one (u : ℤ) : Reads (copyBit ⊙ₛ copyNat ⊙ₛ skipNat) (rational u) (integer u) := by
    simpa [integer,rational] using (copy_bit (decide (u < 0))).seq
      ((copy_nat u.natAbs).seq (skip_nat 1))
  have many := mapReads (a := fun u : ℤ ↦ rational u) one (List.ofFn z)
  simpa only [List.length_ofFn,vector,rationals,List.flatMap_map,Function.comp_def,
    List.ofFn_comp' z (fun a : ℤ ↦ (a : ℚ))] using many

theorem read_center (A : Matrix (Fin n) (Fin n) ℚ) (z : Fin n → ℤ) :
    Reads (centerBlock n) (system A (fun i ↦ (z i : ℚ))) (false :: vector z) := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append,centerBlock,data,system] using
    (skip_data A).seq ((emit_bit false).seq (read_integers z))

noncomputable def centerSolver (n : ℕ) : Solver :=
  ⟨program (centerBlock n), Polynomial.C 2 * Polynomial.X + Polynomial.C 2⟩

theorem Stream.Reads.full_run {f : Block} {x y : Bits} (h : Reads f x y) :
    run (program f) x (1 + x.length + y.length) = some (y,1 + x.length + y.length) := by
  simpa using h.exact_run []

theorem center_run (A : Matrix (Fin n) (Fin n) ℚ) (z : Fin n → ℤ) :
    centerSolver n |>.Produces (system A (fun i ↦ (z i : ℚ))) (false :: vector z) := by
  have le : (vector z).length ≤ (rationals fun i ↦ (z i : ℚ)).length := by
    simp only [vector,rationals,flat_length]
    apply Finset.sum_le_sum
    intro i _
    simp [rational]
  refine ⟨_, run_mono (read_center A z |>.full_run) ?_⟩
  simp only [centerSolver,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X,system,List.length_append,List.length_cons]
  omega

theorem integral_center_execution (A : Matrix (Fin n) (Fin n) ℚ) (z : Fin n → ℤ) :
    ∃ c : IntegralPointCertificate (E A (fun i ↦ (z i : ℚ))),
      c.1 = z ∧ (centerSolver n).Produces (system A (fun i ↦ (z i : ℚ)))
        (encodeSharp (.inl c)) := by
  have hz : Int.cast ∘ z ∈ E A (fun i ↦ (z i : ℚ)) := by
    unfold E
    simp only [Rat.cast_intCast]
    exact center_mem_euclideanEllipsoid _ _
  exact ⟨⟨z,hz⟩,rfl,center_run A z⟩

namespace HalfBox

def coeff (n : ℕ) : Matrix (Fin (n + n)) (Fin n) ℚ :=
  let I : Matrix (Fin n) (Fin n) ℚ := 1
  Matrix.of (Fin.append ((2 : ℚ) • I) ((-2 : ℚ) • I))

def upper (k : ℕ) : ℚ := 2 * (k : ℚ) + 1
def rhs (v : Fin n → ℕ) : Fin (n + n) → ℚ :=
  Fin.append (fun i ↦ upper (v i)) (fun i ↦ 1 - 2 * (v i : ℚ))

def inner (n : ℕ) : Matrix (Fin n) (Fin n) ℚ := (2 : ℚ) • (1 : Matrix _ _ ℚ)
def outer (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  ((n : ℚ) + 1)⁻¹ • inner n

theorem nonsingular (n : ℕ) : IsUnit (outer n).det := by
  simp only [outer,inner,Matrix.det_smul,Matrix.det_one,isUnit_iff_ne_zero]
  positivity

theorem inner_eq (n : ℕ) : innerMatrix (outer n) = inner n := by
  rw [innerMatrix,outer,smul_smul,mul_inv_cancel₀ (by positivity),one_smul]

theorem mem_box (v : Fin n → ℕ) (x : Fin n → ℝ) :
    x ∈ rational_matrix_polyhedron (coeff n) (rhs v) ↔
      ∀ i, |2 * (x i - (v i : ℝ))| ≤ 1 := by
  rw [mem_rational_matrix_polyhedron]
  have up (i : Fin n) :
      ((coeff n).map (Rat.castHom ℝ) *ᵥ x) (Fin.castAdd n i) = 2 * x i := by
    simp only [coeff,Matrix.mulVec,Matrix.map_apply, Matrix.of_apply, Fin.append_left]
    simp [dotProduct, Matrix.smul_apply, Matrix.one_apply, apply_ite, ite_mul]
  have lo (i : Fin n) :
      ((coeff n).map (Rat.castHom ℝ) *ᵥ x) (Fin.natAdd n i) = -2 * x i := by
    simp only [coeff,Matrix.mulVec,Matrix.map_apply, Matrix.of_apply, Fin.append_right]
    simp [dotProduct, Matrix.smul_apply, Matrix.one_apply, apply_ite, ite_mul]
  constructor
  · intro h i
    have u := h (Fin.castAdd n i)
    have l := h (Fin.natAdd n i)
    simp only [up,lo,rhs,Fin.append_left,Fin.append_right] at u l
    simp [upper] at u l
    rw [abs_le]
    constructor <;> linarith
  · intro h j
    induction j using Fin.addCases with
    | left i =>
      simp only [up,rhs,Fin.append_left]
      simp [upper]
      linarith [(abs_le.mp (h i)).2]
    | right i =>
      simp only [lo,rhs,Fin.append_right]
      simp
      linarith [(abs_le.mp (h i)).1]


theorem scaled_mem (c : ℚ) (a : Fin n → ℚ) (x : Fin n → ℝ) :
    x ∈ E (c • (1 : Matrix (Fin n) (Fin n) ℚ)) a ↔
      |(c : ℝ)| * euclideanNorm (x - (fun i ↦ (a i : ℝ))) ≤ 1 := by
  have e : (c • (1 : Matrix (Fin n) (Fin n) ℚ)).map (Rat.castHom ℝ) =
      (c : ℝ) • (1 : Matrix _ _ ℝ) := by
    ext i j
    by_cases h : i = j <;> simp [h,Matrix.smul_apply]
  rw [mem_E,e,Matrix.smul_mulVec,Matrix.one_mulVec,euclideanNorm_smul]

theorem sandwich (v : Fin n → ℕ) :
    E (innerMatrix (outer n)) (fun i ↦ (v i : ℚ)) ⊆ rational_matrix_polyhedron (coeff n) (rhs v) ∧
    rational_matrix_polyhedron (coeff n) (rhs v) ⊆ E (outer n) (fun i ↦ (v i : ℚ)) := by
  let d (x : Fin n → ℝ) := x - fun i ↦ (v i : ℝ)
  constructor
  · intro x h
    rw [inner_eq,inner,scaled_mem] at h
    norm_num at h
    rw [mem_box]
    intro i
    have hi := (pi_norm_le_iff_of_nonneg (euclideanNorm_nonneg (d x))).mp
      (norm_le_euclideanNorm (d x)) i
    rw [Real.norm_eq_abs] at hi
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 2)).trans h
  · intro x h
    rw [mem_box] at h
    have hd : (2 * euclideanNorm (d x))^2 ≤ (n : ℝ) := by
      rw [mul_pow, ← dotProduct_self_eq_euclideanNorm_sq, dotProduct,Finset.mul_sum]
      calc
        _ ≤ ∑ _i : Fin n, (1:ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          have hi : |2 * d x i| ≤ 1 := h i
          nlinarith [abs_le.mp hi |>.1, abs_le.mp hi |>.2]
        _ = _ := by simp
    have he : 2 * euclideanNorm (d x) ≤ (n:ℝ) + 1 := by nlinarith [(Nat.cast_nonneg (α := ℝ) n)]
    rw [outer,inner,smul_smul,scaled_mem]
    push_cast
    rw [abs_of_pos (by positivity),mul_assoc,inv_mul_le_iff₀ (by positivity),mul_one]
    exact he

theorem valid (v : Fin n → ℕ) :
    (interior (rational_matrix_polyhedron (coeff n) (rhs v))).Nonempty ∧
    IsCompact (rational_matrix_polyhedron (coeff n) (rhs v)) := by
  constructor
  · let U := ⋂ i : Fin n, {x : Fin n → ℝ | |2 * (x i - (v i : ℝ))| < 1}
    have ho : IsOpen U := isOpen_iInter_of_finite fun i ↦
      isOpen_lt (by fun_prop) continuous_const
    have hs : U ⊆ rational_matrix_polyhedron (coeff n) (rhs v) := by
      intro x hx
      exact (mem_box v x).2 (fun i ↦ le_of_lt ((Set.mem_iInter.mp hx) i))
    exact ⟨fun i ↦ (v i : ℝ), interior_maximal hs ho (by simp [U])⟩
  · have e : rational_matrix_polyhedron (coeff n) (rhs v) =
        Set.Icc (fun i ↦ (v i : ℝ) - 1/2) (fun i ↦ (v i : ℝ) + 1/2) := by
      ext x
      rw [mem_box,Set.mem_Icc]
      constructor
      · intro h
        constructor <;> intro i <;> linarith [(abs_le.mp (h i)).1,(abs_le.mp (h i)).2]
      · rintro ⟨h,g⟩ i
        rw [abs_le]
        constructor <;> linarith [h i,g i]
    rw [e]
    exact isCompact_Icc

theorem upper_bits (k : ℕ) : rational (upper k) =
    false :: true :: true :: (natural k ++ natural 1) := by
  have e : upper k = ((Nat.bit true k : ℕ) : ℚ) := by simp [upper,Nat.bit]
  rw [e]
  have cast (m : ℕ) : rational (m : ℚ) = false :: (natural m ++ natural 1) := by
    simp [rational,integer]
  rw [cast,show natural (Nat.bit true k) = true :: true :: natural k by
    simp [natural]]
  rfl

def half (withDen : Bool) : Block :=
  dropBit ⊙ₛ dropBit ⊙ₛ dropBit ⊙ₛ emitBit false ⊙ₛ copyNat ⊙ₛ
    (if withDen then copyNat else skipNat)

theorem half_read (k : ℕ) : Reads (half true) (rational (upper k)) (rational (k : ℚ)) := by
  rw [upper_bits]
  simpa [half,rational,integer] using (drop_bit false).seq ((drop_bit true).seq
    ((drop_bit true).seq ((emit_bit false).seq ((copy_nat k).seq (copy_nat 1)))))

theorem half_point (k : ℕ) : Reads (half false) (rational (upper k)) (integer k) := by
  rw [upper_bits]
  simpa [half,integer] using (drop_bit false).seq ((drop_bit true).seq
    ((drop_bit true).seq ((emit_bit false).seq ((copy_nat k).seq (skip_nat 1)))))

def boxBlock (n : ℕ) (asPoint : Bool) : Block :=
  skipData (n + n) n ⊙ₛ write (if asPoint then [false] else data (inner n)) ⊙ₛ
    repeatB (half (!asPoint)) n ⊙ₛ repeatB skipQ n

theorem read_box (v : Fin n → ℕ) (asPoint : Bool) :
    Reads (boxBlock n asPoint) (system (coeff n) (rhs v))
      (if asPoint then false :: vector (fun i ↦ (v i : ℤ))
       else system (inner n) (fun i ↦ (v i : ℚ))) := by
  have low : Reads (repeatB skipQ n) (rationals fun i ↦ 1 - 2 * (v i : ℚ)) [] := by
    have aux (xs : List ℚ) : xs.flatMap (fun _ ↦ ([] : Bits)) = [] := by induction xs <;> simp_all
    simpa [rationals,aux] using mapReads (b := fun _ ↦ []) skip_q
      (List.ofFn fun i ↦ 1 - 2 * (v i : ℚ))
  have top (f : ℕ → Bits) (b : Bool)
      (h : ∀ k, Reads (half b) (rational (upper k)) (f k)) :
      Reads (repeatB (half b) n) (rationals fun i ↦ upper (v i)) ((List.ofFn v).flatMap f) := by
    simpa only [rationals, List.ofFn_comp' v upper,List.flatMap_map,Function.comp_def,
      List.length_ofFn] using mapReads (a := fun k ↦ rational (upper k)) h (List.ofFn v)
  have e : system (coeff n) (rhs v) = data (coeff n) ++
      (rationals (fun i ↦ upper (v i)) ++ rationals (fun i ↦ 1 - 2 * (v i : ℚ))) := by
    simp [system,rhs,data,rationals,List.ofFn_fin_append]
  rw [e]
  cases asPoint
  · simpa only [boxBlock,system,data,Bool.not_false,Bool.false_eq_true,if_false,
      rationals,List.ofFn_comp' v (fun k : ℕ ↦ (k : ℚ)),List.flatMap_map, Function.comp_def,
      List.append_nil,List.nil_append,List.append_assoc] using
      (skip_data (coeff n)).seq ((writes (data (inner n))).seq
        ((top (fun k ↦ rational k) true half_read).seq low))
  · simpa only [boxBlock,Bool.not_true,if_true,vector,List.ofFn_comp' v (fun k : ℕ ↦ (k : ℤ)),
      List.flatMap_map,Function.comp_def,List.append_nil,List.nil_append,List.cons_append,
      List.append_assoc] using (skip_data (coeff n)).seq ((writes [false]).seq
        ((top (fun k ↦ integer k) false half_point).seq low))

def input (v : Fin n → ℕ) : Bits := system (coeff n) (rhs v)
def rounded (v : Fin n → ℕ) : Bits := system (inner n) (fun i ↦ (v i : ℚ))
def answer (v : Fin n → ℕ) : Bits := false :: vector (fun i ↦ (v i : ℤ))

theorem lengths (v : Fin n → ℕ) :
    (rounded v).length ≤ (input v).length ∧ (answer v).length ≤ (rounded v).length + 1 := by
  have hd : (data (inner n)).length ≤ (data (coeff n)).length := by
    have hg := Nat.size_le_size (show n ≤ n + n by omega)
    have he : (fun i ↦ coeff n i) = Fin.append (fun i ↦ inner n i)
        (fun i ↦ ((-2:ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ)) i) := rfl
    simp only [data,he,List.ofFn_fin_append,List.flatMap_append,List.length_append,natural_length]
    omega
  have hp : (rationals fun i ↦ (v i : ℚ)).length ≤ (rationals (rhs v)).length := by
    have hu : (rationals fun i ↦ (v i : ℚ)).length ≤
        (rationals fun i ↦ upper (v i)).length := by
      simp only [rationals,flat_length]
      apply Finset.sum_le_sum
      intro i _
      rw [upper_bits]
      simp [rational,integer]
    simp only [rhs,rationals,List.ofFn_fin_append,List.flatMap_append,List.length_append]
    exact hu.trans (Nat.le_add_right _ _)
  have hv : (vector (fun i ↦ (v i : ℤ))).length ≤ (rationals fun i ↦ (v i : ℚ)).length := by
    simp only [vector,rationals,flat_length]
    apply Finset.sum_le_sum
    intro i _
    simp [rational]
  change (data (inner n) ++ rationals (fun i ↦ (v i : ℚ))).length ≤
    (data (coeff n) ++ rationals (rhs v)).length ∧
    (false :: vector (fun i ↦ (v i : ℤ))).length ≤
    (data (inner n) ++ rationals (fun i ↦ (v i : ℚ))).length + 1
  simp only [List.length_append,List.length_cons]
  omega

noncomputable def boxSolver (n : ℕ) (asPoint : Bool) : Solver :=
  ⟨program (boxBlock n asPoint), Polynomial.C 2 * Polynomial.X + Polynomial.C 2⟩

noncomputable def pipeline (n : ℕ) : Pipeline := ⟨boxSolver n false,centerSolver n⟩

theorem rounding_run (v : Fin n → ℕ) :
    (boxSolver n false).Produces (input v) (rounded v) := by
  have h : Reads (boxBlock n false) (input v) (rounded v) := read_box v false
  refine ⟨_,run_mono h.full_run ?_⟩
  simp only [boxSolver, Polynomial.eval_add, Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  have := lengths v
  omega

theorem point_run (v : Fin n → ℕ) :
    (boxSolver n true).Produces (input v) (answer v) := by
  have h : Reads (boxBlock n true) (input v) (answer v) := read_box v true
  refine ⟨_,run_mono h.full_run ?_⟩
  simp only [boxSolver, Polynomial.eval_add, Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
  have := lengths v
  omega

theorem rounding (v : Fin n → ℕ) :
    IsUnit (outer n).det ∧
    E (innerMatrix (outer n)) (fun i ↦ (v i : ℚ)) ⊆ rational_matrix_polyhedron (coeff n) (rhs v) ∧
    rational_matrix_polyhedron (coeff n) (rhs v) ⊆ E (outer n) (fun i ↦ (v i : ℚ)) ∧
    (boxSolver n false).Produces (input v) (system (innerMatrix (outer n)) (fun i ↦ (v i : ℚ))) :=
  ⟨nonsingular n,(sandwich v).1,(sandwich v).2,by rw [inner_eq]; exact rounding_run v⟩

theorem point_mem (v : Fin n → ℕ) :
    Int.cast ∘ (fun i ↦ (v i : ℤ)) ∈ rational_matrix_polyhedron (coeff n) (rhs v) := by
  rw [mem_box]
  simp

theorem box_search (v : Fin n → ℕ) :
    ∃ z : IntegralPointCertificate (rational_matrix_polyhedron (coeff n) (rhs v)),
      (boxSolver n true).Produces (input v) (false :: vector z.1) :=
  ⟨⟨_, point_mem v⟩,point_run v⟩

theorem search_execution (v : Fin n → ℕ) :
    let cost := 1 + (input v).length + (answer v).length
    run (program (boxBlock n true)) (input v) (2 * (input v).length + 2) =
      some (answer v,cost) ∧
    cost ≤ 14 * rational_linear_system_encoding_size (coeff n) (rhs v) + 6 := by
  have h : Reads (boxBlock n true) (input v) (answer v) := read_box v true
  have hl := lengths v
  have hs := compact_size_bound (coeff n) (rhs v) (valid v).2
  change (input v).length ≤ _ at hs
  exact ⟨run_mono h.full_run (by omega), by omega⟩

theorem certified (v : Fin n → ℕ) :
    ∃ c : Sum (IntegralPointCertificate (rational_matrix_polyhedron (coeff n) (rhs v)))
        (FlatDirectionCertificate (rational_matrix_polyhedron (coeff n) (rhs v))),
      encodeCertificate c = answer v ∧ (pipeline n).Produces (input v) (encodeCertificate c) := by
  refine ⟨.inl ⟨_,point_mem v⟩, rfl, ?_⟩
  apply Pipeline.compose (s := pipeline n) (rounding_run v)
  have h := center_run (inner n) (fun i ↦ (v i : ℤ))
  simp only [Int.cast_natCast] at h
  exact h

/-- Measured steps, counting both halts and both accesses to the intermediate tape. -/
theorem execution (v : Fin n → ℕ) :
    let cost := (input v).length + 2 * (rounded v).length + (answer v).length + 2
    (pipeline n).runPair (input v) ((pipeline n).bound.eval (input v).length) =
      some (answer v, cost) ∧
    cost ≤ 28 * rational_linear_system_encoding_size (coeff n) (rhs v) + 11 := by
  intro cost
  have h₁ : Reads (boxBlock n false) (input v) (rounded v) := read_box v false
  have h₂ : Reads (centerBlock n) (rounded v) (answer v) := by
    simpa only [Int.cast_natCast] using read_center (inner n) (fun i ↦ (v i : ℤ))
  have h := lengths v
  have hs := compact_size_bound (coeff n) (rhs v) (valid v).2
  change (input v).length ≤ _ at hs
  have hb : (pipeline n).bound.eval (input v).length = 6 * (input v).length + 8 := by
    simp only [pipeline,Pipeline.bound,boxSolver,centerSolver,Polynomial.eval_add,
      Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    ring
  have e := run_mono h₁.full_run
    (show _ ≤ (pipeline n).bound.eval (input v).length by omega)
  have g := run_mono h₂.full_run
    (show _ ≤ (pipeline n).bound.eval (input v).length -
      (1 + (input v).length + (rounded v).length) by omega)
  constructor
  · unfold Pipeline.runPair
    change run (pipeline n).first.code _ _ = _ at e
    change run (pipeline n).second.code _ _ = _ at g
    simp [e,g,cost]
    omega
  · dsimp [cost]
    omega

end HalfBox
end FlatnessBits

namespace FlatnessBits.IntegerRow
open Stream FlatnessGeometry FlatnessSupport
open scoped Matrix

/-! A separate family for the sharp direction branch. When the first row
is integral, its linear form lies within one unit of the center value. -/

variable {n : ℕ}

def block (n : ℕ) : Block :=
  skipNat ⊙ₛ skipNat ⊙ₛ emitBit true ⊙ₛ repeatB (copyBit ⊙ₛ copyNat ⊙ₛ skipNat) n

noncomputable def solver (n : ℕ) : Solver :=
  ⟨program (block n), Polynomial.C 2 * Polynomial.X + Polynomial.C 2⟩

theorem run_row (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (a : Fin (n + 1) → ℚ)
    (d : Fin (n + 1) → ℤ) (hr : C 0 = fun j ↦ (d j : ℚ)) :
    (solver (n + 1)).Produces (system C a) (true :: vector d) := by
  let xs := natural (n + 1) ++ (natural (n + 1) ++ rationals (fun j ↦ (d j : ℚ)))
  let tail := (List.ofFn (fun i : Fin n ↦ C i.succ)).flatMap rationals ++ rationals a
  have he : system C a = xs ++ tail := by
    simp only [system,List.ofFn_succ,List.flatMap_cons,List.append_assoc,hr,xs,tail]
  have h : Reads (block (n + 1)) xs (true :: vector d) :=
    (skip_nat _).seq ((skip_nat _).seq ((emit_bit true).seq (read_integers d)))
  have hl : (vector d).length ≤ (rationals fun j ↦ (d j : ℚ)).length := by
    simp only [vector,rationals,flat_length]
    apply Finset.sum_le_sum
    intro i _
    simp [rational]
  rw [he]
  refine ⟨_,run_mono (h.exact_run tail) ?_⟩
  simp only [solver,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    xs,List.length_append,List.length_cons]
  omega

theorem width (C : Matrix (Fin n) (Fin n) ℚ) (a : Fin n → ℚ) (i : Fin n)
    (d : Fin n → ℤ) (hr : C i = fun j ↦ (d j : ℚ)) :
    directional_width (E C a) d ≤ 2 := by
  let c := fun j ↦ (a j : ℝ)
  let f := integral_direction_linear_form d
  have ne : (f '' E C a).Nonempty := ⟨f c,c,center_mem_euclideanEllipsoid _ _,rfl⟩
  have bound (x : Fin n → ℝ) (hx : x ∈ E C a) : |f x - f c| ≤ 1 := by
    let v := C.map (Rat.castHom ℝ) *ᵥ (x - c)
    have hv : euclideanNorm v ≤ 1 := hx
    have hi := (pi_norm_le_iff_of_nonneg (euclideanNorm_nonneg v)).mp
      (norm_le_euclideanNorm v) i
    have he : v i = f x - f c := by
      have hrow : (C.map (Rat.castHom ℝ)) i = (Int.cast ∘ d : Fin n → ℝ) := by
        ext j
        simp [hr]
      change ((C.map (Rat.castHom ℝ)) i) ⬝ᵥ (x - c) = _
      rw [hrow,dotProduct_sub]
      rfl
    rw [Real.norm_eq_abs,he] at hi
    exact hi.trans hv
  have hu : sSup (f '' E C a) ≤ f c + 1 := by
    apply csSup_le ne
    rintro _ ⟨x,hx,rfl⟩
    linarith [(abs_le.mp (bound x hx)).2]
  have hl : f c - 1 ≤ sInf (f '' E C a) := by
    apply le_csInf ne
    rintro _ ⟨x,hx,rfl⟩
    linarith [(abs_le.mp (bound x hx)).1]
  change sSup (f '' E C a) - sInf (f '' E C a) ≤ 2
  linarith

theorem direction_execution (hn : 1 ≤ n)
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (a : Fin (n + 1) → ℚ)
    (hC : IsUnit C.det) (d : Fin (n + 1) → ℤ) (hr : C 0 = fun j ↦ (d j : ℚ)) :
    ∃ cert : EllipsoidFlatDirectionCertificate (E C a), cert.1.1 = d ∧
      (solver (n + 1)).Produces (system C a) (encodeSharp (.inr cert)) := by
  have hd : d ≠ 0 := by
    intro h
    exact (isUnit_iff_ne_zero.mp hC) (Matrix.det_eq_zero_of_row_eq_zero 0 (by simp [hr,h]))
  have hbound : directional_width (E C a) d ≤ ellipsoid_flatness_bound (n + 1) := by
    apply (width C a 0 d hr).trans
    have hn' : (2:ℝ) ≤ ((n + 1:ℕ):ℝ) := by exact_mod_cast (show 2 ≤ n + 1 by omega)
    apply hn'.trans
    unfold ellipsoid_flatness_bound
    apply le_mul_of_one_le_right (by positivity)
    exact Real.one_le_rpow (by norm_num) (by
      have : (0:ℝ) ≤ ((n + 1:ℕ):ℝ) - 1 := by linarith
      positivity)
  exact ⟨⟨⟨d,hd,hbound.trans (ellipsoidFlatnessBound_le_flatDirectionBound _)⟩,hbound⟩,
    rfl,run_row C a d hr⟩

end FlatnessBits.IntegerRow
