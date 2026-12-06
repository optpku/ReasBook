/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Agenda
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.SlotFrame

@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open Polynomial ANTLocal.Computation

private theorem blocks_length {α β : Type*} (ps : List α) (pack : α → List β) (w : ℕ)
    (width : ∀ p ∈ ps, (pack p).length=w) : ((ps.map pack).flatten).length=ps.length*w := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons,List.flatten_cons,List.length_append,width p (by simp), ih (fun x hx => width x (by simp [hx])),
      List.length_cons,Nat.succ_mul,Nat.add_comm]

private theorem blocks_cell {α β : Type*} (ps : List α) (pack : α → List β) (w : ℕ)
    (width : ∀ p ∈ ps, (pack p).length=w) (i : ℕ) (hi : i < ps.length) (j : ℕ) (hj : j<w) :
    ((ps.map pack).flatten)[i*w+j]'(by
      rw [blocks_length _ _ _ width]
      have bound := Nat.mul_le_mul_right w hi
      rw [Nat.succ_mul] at bound
      omega) =
      (pack ps[i])[j]'(by rw [width _ (List.getElem_mem hi)]; exact hj) := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    have first := width p (by simp)
    have rest : ∀ x ∈ ps, (pack x).length=w := fun x hx => width x (by simp [hx])
    cases i with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add,List.map_cons,List.flatten_cons,List.getElem_cons_zero]
      exact List.getElem_append_left (first.symm ▸ hj)
    | succ i =>
      have lt : i < ps.length := by simpa using hi
      have offset : (pack p).length ≤ (i+1)*w+j := by rw [first,Nat.succ_mul]; omega
      simp only [List.map_cons,List.flatten_cons,List.getElem_cons_succ]
      rw [List.getElem_append_right offset]
      have moved : (i+1)*w+j-(pack p).length=i*w+j := by rw [first,Nat.succ_mul]; omega
      exact (getElem_congr_idx moved).trans (ih rest i lt)

/-- Exact rectangular output of a physical tape that copies the common-width
slots in order and writes multiplicity one for each factor. -/
theorem output_of_read_rectangular {F : Type*} [Field F] (s : FieldRAM.State F)
    (ps : List F[X]) (k : ℕ) (degrees : ∀ p ∈ ps, p.natDegree=k)
    (nLength : s.naturals 0 = ps.length*2)
    (fLength : s.naturals 1 = ps.length*(k+1))
    (metadata : ∀ i < ps.length, s.naturals (i*2+2)=k+1 ∧ s.naturals (i*2+3)=1)
    (cells : ∀ i (hi : i < ps.length) j, j < k+1 → s.fields (i*(k+1)+j)=ps[i].coeff j) :
    FieldRAM.readOutput s = denseOutput ps k := by
  have nw : ∀ p ∈ ps, ([k+1,1] : List ℕ).length=2 := by simp
  have fw : ∀ p ∈ ps, (polynomialCoefficients p).length=k+1 := by
    intro p hp
    simp [polynomialCoefficients,degrees p hp]
  unfold FieldRAM.readOutput denseOutput
  congr 1
  · change List.ofFn (fun i : Fin (s.naturals 0) => s.naturals (i.val+2)) = (ps.map (fun _ => [k+1,1])).flatten
    apply List.ext_getElem
    · rw [List.length_ofFn,nLength,blocks_length _ _ _ nw]
    · intro x hx hy
      have len : x < ps.length*2 := by simpa only [List.length_ofFn,nLength] using hx
      let i := x/2
      let j := x%2
      have hi : i < ps.length := (Nat.div_lt_iff_lt_mul (by decide)).mpr len
      have hj : j<2 := Nat.mod_lt _ (by decide)
      have addr : i*2+j=x := by simpa [i,j,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div x 2
      obtain ⟨first,last⟩ := metadata i hi
      have packed := blocks_cell ps (fun _ => [k+1,1]) 2 nw i hi j hj
      simp only [List.getElem_ofFn]
      have bind : (((ps.map (fun _ => [k+1,1])).flatten)[x]) = ([k+1,1] : List ℕ)[j] :=
        (getElem_congr_idx addr.symm).trans packed
      rw [bind,←addr]
      rcases Nat.eq_zero_or_pos j with q|q
      · simpa [q] using first
      · have e : j=1 := by omega
        simpa [e,Nat.add_assoc] using last
  · change List.ofFn (fun i : Fin (s.naturals 1) => s.fields i.val) = (ps.map polynomialCoefficients).flatten
    apply List.ext_getElem
    · rw [List.length_ofFn,fLength,blocks_length _ _ _ fw]
    · intro x hx hy
      have len : x < ps.length*(k+1) := by simpa only [List.length_ofFn,fLength] using hx
      let i := x/(k+1)
      let j := x%(k+1)
      have hi : i < ps.length := (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr len
      have hj : j<k+1 := Nat.mod_lt _ (Nat.succ_pos _)
      have addr : i*(k+1)+j=x := by simpa [i,j,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div x (k+1)
      have packed := blocks_cell ps polynomialCoefficients (k+1) fw i hi j hj
      have bind : ((ps.map polynomialCoefficients).flatten)[x] = (polynomialCoefficients ps[i])[j]'(by
          rw [fw _ (List.getElem_mem hi)]; exact hj) :=
        (getElem_congr_idx addr.symm).trans packed
      simp only [List.getElem_ofFn, bind, polynomialCoefficients]
      exact (congrArg s.fields addr.symm).trans (cells i hi j hj)

private theorem total_same_degree {F : Type*} [Field F] (ps : List F[X]) (k : ℕ)
    (degree : ∀ p ∈ ps, p.natDegree=k) : (ps.map natDegree).sum=ps.length*k := by
  induction ps with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,degree x (by simp),
      ih (fun y hy => degree y (by simp [hy])),Nat.add_comm]

/-- The contiguous output of a finalized agenda ends below the pool. -/
theorem FactorAgenda.outputBelowPool {F : Type*} [Field F] {f : F[X]} {k : ℕ} {ps : List F[X]}
    (agenda : FactorAgenda f k ps []) : ps.length*(k+1) ≤ 128*(f.natDegree+1) := by
  have total : (ps.map natDegree).sum=f.natDegree := by simpa using agenda.totalDegree
  have count : ps.length ≤ f.natDegree := by simpa using agenda.slotCount
  rw [total_same_degree ps k (fun p hp => (agenda.leaves p hp).2)] at total
  rw [Nat.mul_add,Nat.mul_one,total]
  omega

end ANTLocal.Ch20.EDFMachine
end
