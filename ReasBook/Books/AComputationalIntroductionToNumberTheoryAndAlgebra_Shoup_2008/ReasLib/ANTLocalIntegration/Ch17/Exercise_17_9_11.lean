/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_9_10
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.FieldRAM
@[expose] public section
namespace ANTLocal.Ch17.FFT
noncomputable def fftList {R : Type*} [CommRing R] : ℕ → R → List R → List R
  | 0,_,a => [a[0]?.getD 0]
  | n+1,w,a =>
      let even := fftList n (w^2) (List.ofFn fun i : Fin (2^n) ↦ a[2*i.val]?.getD 0)
      let odd := fftList n (w^2) (List.ofFn fun i : Fin (2^n) ↦ a[2*i.val+1]?.getD 0)
      (List.ofFn fun i : Fin (2^n) ↦ even[i.val]?.getD 0+odd[i.val]?.getD 0*w^i.val) ++
      (List.ofFn fun i : Fin (2^n) ↦ even[i.val]?.getD 0-odd[i.val]?.getD 0*w^i.val)
theorem recursive_fft_correct {R : Type*} [CommRing R] [Nontrivial R]
    (h2 : IsUnit (2:R)) (n : ℕ) (w : R) (hw : PrimitiveTwoPowerRoot w n)
    (a : List R) (ha : a.length=2^n) :
    fftList n w a=List.ofFn (dft n w (fun i ↦ a[i.val]?.getD 0)) := by sorry
theorem recursive_fft_operation_count {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ (code : ANTLocal.Computation.FieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (n : ℕ) (w : R) (a : List R), IsUnit (2:R) → PrimitiveTwoPowerRoot w n →
        a.length=2^n → ∃ out : ANTLocal.Computation.FieldRAM.Output R,
          out.naturals=[] ∧ out.fields=fftList n w a ∧
          ANTLocal.Computation.FieldRAM.ComputesWithWorkspace code ⟨[n],w::a⟩ out
            (C*2^n*(n+1)) (C*2^n) := by sorry
end ANTLocal.Ch17.FFT
