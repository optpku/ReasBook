/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PolynomialEncoding

@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open Polynomial ANTLocal.Computation

variable {F : Type*} [Field F]

abbrev poolAddress (stride slot : ℕ) : ℕ := 128*stride+slot*stride
abbrev widthAddress (slot : ℕ) : ℕ := 10000+slot

structure FactorSlot (s : FieldRAM.State F) (stride slot : ℕ) (p : F[X]) : Prop where
  width : s.naturals (widthAddress slot)=p.natDegree+1
  span : p.natDegree+1 ≤ stride
  coefficients : ∀ j < p.natDegree+1, s.fields (poolAddress stride slot+j)=p.coeff j

def FactorPool (s : FieldRAM.State F) (stride : ℕ) (parts : List F[X]) : Prop :=
  ∀ i (hi : i < parts.length), FactorSlot s stride i parts[i]

theorem poolAddress_apart {stride left right : ℕ} (order : left < right) :
    poolAddress stride left+stride ≤ poolAddress stride right := by
  have h := Nat.mul_le_mul_right stride order
  rw [Nat.succ_mul] at h
  dsimp [poolAddress]
  omega

theorem poolAddress_space {stride slots i span : ℕ} (hi : i < slots) (hw : span ≤ stride) :
    poolAddress stride i+span ≤ (128+slots)*stride := by
  have h := Nat.mul_le_mul_right stride hi
  rw [Nat.succ_mul] at h
  dsimp [poolAddress]
  rw [Nat.add_mul]
  omega

theorem poolAddress_quadratic {n i span : ℕ} (hi : i < n) (hw : span ≤ n+1) :
    poolAddress (n+1) i+span ≤ 128*(n+1)^2 := by
  calc
    _ ≤ (128+n)*(n+1) := poolAddress_space hi hw
    _ ≤ (128*(n+1))*(n+1) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [pow_two, Nat.mul_assoc]

theorem FactorSlot.frame {s z : FieldRAM.State F} {stride slot : ℕ} {p : F[X]}
    (old : FactorSlot s stride slot p)
    (nat : z.naturals (widthAddress slot)=s.naturals (widthAddress slot))
    (cells : ∀ j < p.natDegree+1, z.fields (poolAddress stride slot+j)=s.fields (poolAddress stride slot+j)) :
    FactorSlot z stride slot p :=
  ⟨nat.trans old.width,old.span,fun j hj => (cells j hj).trans (old.coefficients j hj)⟩

theorem FactorPool.leaf {s : FieldRAM.State F} {stride : ℕ} {p : F[X]} {finished todo : List F[X]}
    (old : FactorPool s stride (finished++p::todo)) :
    FactorPool s stride ((finished++[p])++todo) := by
  simpa only [List.append_assoc,List.singleton_append] using old

theorem FactorPool.replace_append {s z : FieldRAM.State F} {stride i : ℕ} {a b : F[X]} {ps : List F[X]}
    (old : FactorPool s stride ps) (existing : i < ps.length)
    (first : FactorSlot z stride i a) (last : FactorSlot z stride ps.length b)
    (nat : ∀ j, j ≠ i → j ≠ ps.length →
      z.naturals (widthAddress j)=s.naturals (widthAddress j))
    (fields : ∀ t,
      (t < poolAddress stride i ∨ poolAddress stride i+a.natDegree+1 ≤ t) →
      (t < poolAddress stride ps.length ∨ poolAddress stride ps.length+b.natDegree+1 ≤ t) →
      z.fields t=s.fields t) :
    FactorPool z stride (ps.set i a ++ [b]) := by
  intro j hj
  have any : j < ps.length+1 := by simpa using hj
  by_cases fresh : j = ps.length
  · subst j
    have start : (ps.set i a).length ≤ ps.length := by simp
    rw [List.getElem_append_right start]
    simpa using last
  have oldIdx : j < ps.length := by omega
  have start : j < (ps.set i a).length := by simpa
  rw [List.getElem_append_left start]
  by_cases changed : j=i
  · subst j
    rw [List.getElem_set_self]
    exact first
  rw [List.getElem_set_ne (show i ≠ j by omega)]
  have beforeLast := poolAddress_apart (stride:=stride) oldIdx
  have data := old j oldIdx
  refine data.frame (nat j changed fresh) (fun t ht => fields _ ?_ ?_)
  · rcases lt_or_gt_of_ne changed with h|h
    · left
      have memory := poolAddress_apart (stride:=stride) h
      have d := data.span
      omega
    · right
      have memory := poolAddress_apart (stride:=stride) h
      have d := first.span
      omega
  · left
    have d := data.span
    omega

theorem FactorPool.split {s z : FieldRAM.State F} {stride : ℕ} {p a b : F[X]} {finished todo : List F[X]}
    (old : FactorPool s stride (finished++p::todo))
    (first : FactorSlot z stride finished.length a)
    (last : FactorSlot z stride (finished++p::todo).length b)
    (nat : ∀ j, j ≠ finished.length → j ≠ (finished++p::todo).length →
      z.naturals (widthAddress j)=s.naturals (widthAddress j))
    (fields : ∀ t,
      (t < poolAddress stride finished.length ∨ poolAddress stride finished.length+a.natDegree+1 ≤ t) →
      (t < poolAddress stride (finished++p::todo).length ∨
        poolAddress stride (finished++p::todo).length+b.natDegree+1 ≤ t) →
      z.fields t=s.fields t) :
    FactorPool z stride (finished++a::(todo++[b])) := by
  have existing : finished.length < (finished++p::todo).length := by
    simp only [List.length_append,List.length_cons]
    omega
  simpa only [List.set_append_right _ _ (le_refl _),Nat.sub_self,List.set_cons_zero,
    List.append_assoc,List.cons_append] using old.replace_append existing first last nat fields

end ANTLocal.Ch20.EDFMachine
end
