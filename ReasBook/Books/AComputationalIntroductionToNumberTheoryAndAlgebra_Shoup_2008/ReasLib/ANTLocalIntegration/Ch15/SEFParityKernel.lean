/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch15.SEFParityElimination
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! The augmented output of the actual SEF elimination program gives a
nonempty selection of relation rows with even exponent sums. -/
@[expose] public section
namespace AntStatements.Ch15.SEFParityRows
open ANTLocal.IntRAM
open ANT.Ch4.AdaptiveDivision.StoreSafety
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open scoped BigOperators

def modTwo : Bool → ZMod 2 | true => 1 | false => 0

private theorem modTwo_xor (a b : Bool) : modTwo (a ^^ b)=modTwo a + modTwo b := by
  cases a <;> cases b <;> decide

def used (n : ℕ) (marks : ℕ → Bool) := (Finset.range n).filter fun i => marks i=true

def weighted (n d : ℕ) (original a : ℕ → ℕ → Bool) (i j : ℕ) : ZMod 2 :=
  ∑ k : Fin n, modTwo (a i (d+k.val)) * modTwo (original k.val j)

private structure Certified (n d c : ℕ) (original a : ℕ → ℕ → Bool) (marks : ℕ → Bool) : Prop where
  count : (used n marks).card ≤ c
  cleared : ∀ i<n, marks i=false → ∀ j<c, a i j=false
  identity : ∀ i<n, ∀ j<n, marks j=false → a i (d+j)=decide (i=j)
  value : ∀ i<n, ∀ j<d, weighted n d original a i j=modTwo (a i j)

private theorem count_updated (n r : ℕ) (marks : ℕ → Bool) :
    (used n (updatedMarks r marks)).card ≤ (used n marks).card+1 := by
  have sub : used n (updatedMarks r marks) ⊆ insert r (used n marks) := by
    intro i hi
    obtain ⟨ir,hm⟩ := Finset.mem_filter.mp hi
    by_cases eq : i=r
    · subst i; exact Finset.mem_insert_self r _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ir,by simpa [updatedMarks,eq] using hm⟩)
  exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)

private theorem certify {n d c : ℕ} {original a : ℕ → ℕ → Bool} {marks : ℕ → Bool}
    (history : Reduction n original c a marks)
    (identity : ∀ i<n, ∀ j<n, original i (d+j)=decide (i=j)) : Certified n d c original a marks := by
  induction history with
  | start =>
    refine ⟨by simp [used],fun _ _ _ _ hj => by omega,fun i hi j hj _ => identity i hi j hj,?_⟩
    intro i hi j hj
    unfold weighted
    classical
    trans ∑ k : Fin n, if k=(⟨i,hi⟩ : Fin n) then modTwo (original i j) else 0
    · apply Finset.sum_congr rfl
      intro k _
      rw [identity _ hi _ k.isLt]
      by_cases same : k.val=i
      · have eq : k=⟨i,hi⟩ := Fin.ext same
        subst k
        simp [modTwo]
      · have eq : k ≠ ⟨i,hi⟩ := fun h => same (congrArg Fin.val h)
        simp [modTwo,Ne.symm same,eq]
    · simp
  | @next c r a marks earlier pick ih =>
    have still {i : ℕ} (h : updatedMarks r marks i=false) : i ≠ r ∧ marks i=false := by
      by_cases eq : i=r
      · simp [updatedMarks,eq] at h
      · exact ⟨eq,by simpa [updatedMarks,eq] using h⟩
    refine ⟨(count_updated n r marks).trans (Nat.succ_le_succ ih.count),?_,?_,?_⟩
    · intro i hi unmarked j hj
      obtain ⟨different,untouched⟩ := still unmarked
      by_cases existsPivot : r<n
      · obtain ⟨oldMark,one⟩ := pick.usable existsPivot
        by_cases atCol : j=c
        · subst j
          cases bit : a i c <;> simp [updatedRows,existsPivot,different,bit,one]
        · have zeroi := ih.cleared i hi untouched j (by omega)
          have zeror := ih.cleared r existsPivot oldMark j (by omega)
          simp [updatedRows,existsPivot,zeroi,zeror]
      · have rEq : r=n := by have := pick.bound;omega
        by_cases atCol : j=c
        · subst j
          have notChosen : a i c=false := (pick.earlier i (rEq ▸ hi)).resolve_left (by simp [untouched])
          simp [updatedRows,existsPivot,notChosen]
        · simpa [updatedRows,existsPivot] using ih.cleared i hi untouched j (by omega)
    · intro i hi j hj unmarked
      obtain ⟨jne,old⟩ := still unmarked
      have current := ih.identity i hi j hj old
      by_cases existsPivot : r<n
      · have pivot := ih.identity r existsPivot j hj old
        simp only [decide_eq_false (Ne.symm jne)] at pivot
        simp [updatedRows,existsPivot,current,pivot]
      · simpa [updatedRows,existsPivot] using current
    · intro i hi j hj
      by_cases existsPivot : r<n
      · by_cases skip : i=r ∨ a i c=false
        · simpa [weighted,updatedRows,existsPivot,skip] using ih.value i hi j hj
        · calc
            weighted n d original (updatedRows n c r a) i j =
              weighted n d original a i j + weighted n d original a r j := by
                simp only [weighted,updatedRows,if_pos existsPivot,if_neg skip,modTwo_xor,add_mul,
                  Finset.sum_add_distrib]
            _ = _ := by simp [updatedRows,existsPivot,skip,modTwo_xor,ih.value i hi j hj,ih.value r existsPivot j hj]
      · simpa [weighted,updatedRows,existsPivot] using ih.value i hi j hj

/-- Applied to the exit state of elimination, an unmarked row contains
a nonzero F₂ dependency of the original parity vectors. Its i-th witness
bit equals one, and every integer column sum is even. -/
theorem kernel_in_memory (P : Program) (pc B t f d w n : ℕ) (m : Memory)
    (original : ℕ → ℕ → Bool) (entries : Fin n → Fin d → ℤ)
    (loc : Occurs P pc elimination) (safe : StoreBound B m) (cfg : SolverConfig m t f d 0 w n)
    (data : MatrixData m t f w n original (fun _ => false))
    (identity : ∀ i<n, ∀ j<n, original i (d+j)=decide (i=j))
    (parity : ∀ i : Fin n, ∀ j : Fin d, modTwo (original i.val j.val)=(entries i j : ZMod 2))
    (tl : 13 ≤ t) (fl : 13 ≤ f) (dim : d<n) (width : d+n ≤ w)
    (tc : t+w*n ≤ B) (fc : f+n ≤ B) (size : d ≤ B) (separate : t+w*n ≤ f ∨ f+n ≤ t) :
    ∃ (z : Memory) (i : Fin n) (J : Finset (Fin n)),
      BoundedPath P ⟨pc,m⟩ ⟨pc+33,z⟩ ((10+7*n+(10+6*w)*n)*d+1) B ∧
      SolverConfig z t f d d w n ∧ z (f+i.val)=0 ∧ (∀ j < i.val, z (f+j)=1) ∧ i∈J ∧
      (∀ k : Fin n, k∈J ↔ z (t+w*i.val+(d+k.val))=1) ∧
      (∀ j : Fin d, Even (∑ k ∈ J, entries k j)) ∧
      ∀ j, 13 ≤ j → (j<t ∨ t+w*n ≤ j) → (j<f ∨ f+n ≤ j) → z j=m j := by
  classical
  obtain ⟨z,a,marks,path,done,result,history,frame⟩ :=
    elimination_run P pc B t f d 0 w n m original original (fun _ => false) loc safe cfg data
      (.start) tl fl (Nat.zero_le _) (by omega) tc fc size separate
  have cert := certify history identity
  have remaining : ∃ i<n, marks i=false := by
    by_contra! bad
    have eq : used n marks=Finset.range n := by
      ext i
      simp only [used,Finset.mem_filter,Finset.mem_range,and_iff_left_iff_imp]
      intro hi; simpa using bad i hi
    have h := cert.count
    rw [eq,Finset.card_range] at h
    omega
  let i:=Nat.find remaining
  have hi : i<n := (Nat.find_spec remaining).1
  have blank : marks i=false := (Nat.find_spec remaining).2
  have previous (j : ℕ) (hj : j < i) : z (f+j)=1 := by
    have miss := Nat.find_min remaining hj
    rw [result.flags j (by omega)]
    cases v : marks j with
    | true => rfl
    | false => exact (miss ⟨by omega,v⟩).elim
  let idx : Fin n := ⟨i,hi⟩
  let J := Finset.univ.filter fun k : Fin n => a i (d+k.val)=true
  have mem (k : Fin n) : k∈J ↔ a i (d+k.val)=true := by simp [J]
  have bit (k : Fin n) := result.rows i hi (d+k.val) (by have := k.isLt;omega)
  refine ⟨z,idx,J,by simpa using path,done,by simpa [idx,blank,encodeBit] using result.flags i hi,previous,
    (mem idx).mpr (by simpa [idx] using cert.identity i hi i hi blank),?_,?_,frame⟩
  · intro k
    rw [mem,show t+w*idx.val+(d+k.val)=t+w*i+(d+k.val) by rfl,bit k]
    cases a i (d+k.val) <;> decide
  · intro j
    apply even_iff_two_dvd.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    rw [Int.cast_sum]
    have combination := cert.value i hi j.val j.isLt
    rw [cert.cleared i hi blank j.val j.isLt] at combination
    change _ = 0
    calc
      ∑ k ∈ J, (entries k j : ZMod 2) = weighted n d original a i j := by
        dsimp only [J,weighted]
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro k _
        rw [parity k j]
        cases a i (d+k.val) <;> simp [modTwo]
      _ = _ := combination

end AntStatements.Ch15.SEFParityRows
