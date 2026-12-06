/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.AKSMachine.CyclicPower

@[expose] public section

namespace AKS.IntProgram.Cyclic

private theorem separated_subintervals
    {a a' x x' b b' y y' : ℕ}
    (same : separate a x b y) (aLo : a ≤ a') (aHi : a'+x' ≤ a+x)
    (bLo : b ≤ b') (bHi : b'+y' ≤ b+y) : separate a' x' b' y' := by
  unfold separate
  rcases same with h|h <;> omega

theorem layout_from_banks {r : ℕ} (hr : 0 < r)
    {a b c t nBase w Lenv stop B : ℕ}
    (aPos : 259 ≤ a) (bPos : 259 ≤ b) (cPos : 259 ≤ c)
    (tPos : 259 ≤ t) (nPos : 259 ≤ nBase) (wPos : 1 ≤ w)
    (aTop : a+vectorCells r w ≤ Lenv) (bTop : b+vectorCells r w ≤ Lenv)
    (cTop : c+vectorCells r w ≤ Lenv) (tTop : t+2*w ≤ Lenv) (nTop : nBase+w ≤ Lenv)
    (atmp : separate a (vectorCells r w) t (2*w))
    (bt : separate b (vectorCells r w) t (2*w))
    (ct : separate c (vectorCells r w) t (2*w))
    (ac : separate a (vectorCells r w) c (vectorCells r w))
    (bc : separate b (vectorCells r w) c (vectorCells r w))
    (nc : separate nBase w c (vectorCells r w))
    (nt : separate nBase w t (2*w))
    (stopFits : 264+5*Lenv < stop) (room : 264+5*Lenv ≤ B) (dept : 2*r ≤ B) :
    CyclicMultiplyLayout r a b c t nBase w Lenv stop B hr := by
  refine ⟨?_,ac,bc,atmp,bt,ct,nc,nt,dept⟩
  intro i j
  let k := shift hr (i.val+j.val)
  let a' := coefficientAddress a w i
  let b' := coefficientAddress b w j
  let c' := coefficientAddress c w k
  have la : a ≤ a' := (coefficient_below a w i).1
  have ha : a'+2*w ≤ a+vectorCells r w := (coefficient_below a w i).2
  have lb : b ≤ b' := (coefficient_below b w j).1
  have hb : b'+2*w ≤ b+vectorCells r w := (coefficient_below b w j).2
  have lc : c ≤ c' := (coefficient_below c w k).1
  have hc : c'+2*w ≤ c+vectorCells r w := (coefficient_below c w k).2
  change CoefficientLayout a' b' c' t nBase w Lenv stop B
  have ant : separate a' w t (2*w) :=
    separated_subintervals atmp la (by omega) le_rfl le_rfl
  have bnt : separate b' (2*w) t (2*w) :=
    separated_subintervals bt lb hb le_rfl le_rfl
  have cnt : separate c' (2*w) t (2*w) :=
    separated_subintervals ct lc hc le_rfl le_rfl
  have ncs : separate nBase w c' w :=
    separated_subintervals nc le_rfl le_rfl lc (by omega)
  exact
    ⟨⟨⟨by omega,by omega,tPos,by omega,by omega,by omega,ant,bnt⟩,by omega,by omega,cnt⟩,
      ⟨by omega,by omega⟩,⟨nPos,by omega⟩,⟨tPos,by omega⟩,
      ⟨by omega,by omega,by omega,by rcases ncs with h|h <;> omega,
        by rcases cnt with h|h <;> omega⟩,nt,wPos,by omega,stopFits,room⟩

def accumulatorBase (work w : ℕ) : ℕ := work+2*w

def fixedBase (work r w : ℕ) : ℕ := accumulatorBase work w + vectorCells r w

def squareBase (work r w : ℕ) : ℕ := fixedBase work r w + vectorCells r w

theorem power_workspace {r nBase work w L Lenv stop B : ℕ} (hr : 0 < r)
    (nBasePos : 259 ≤ nBase) (archiveBefore : nBase+w ≤ work) (width : L ≤ w) (wPos : 1 ≤ w)
    (workspaceTop : squareBase work r w+vectorCells r w ≤ Lenv)
    (stopFits : 264+5*Lenv < stop) (room : 264+5*Lenv ≤ B) (degree : 2*r ≤ B) :
    PowerGeometry r (accumulatorBase work w) (fixedBase work r w) (squareBase work r w)
      work nBase w L Lenv stop B hr := by
  let a := accumulatorBase work w
  let b := fixedBase work r w
  let s := squareBase work r w
  let span := vectorCells r w
  have seqA : work+2*w=a := rfl
  have seqB : a+span=b := rfl
  have seqS : b+span=s := rfl
  have bound : s+span ≤ Lenv := workspaceTop
  have aRoom : a+span ≤ Lenv := by omega
  have bRoom : b+span ≤ Lenv := by omega
  have tRoom : work+2*w ≤ Lenv := by omega
  have workPos : 259 ≤ work := by omega
  have aPos : 259 ≤ a := by omega
  have bPos : 259 ≤ b := by omega
  have sPos : 259 ≤ s := by omega
  change PowerGeometry r a b s work nBase w L Lenv stop B hr
  refine ⟨?_,?_,Or.inl (by omega),by omega,by omega,by omega,by omega,by omega⟩
  · exact layout_from_banks hr aPos aPos sPos workPos nBasePos wPos aRoom aRoom bound
      tRoom (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl archiveBefore)
      stopFits room degree
  · exact layout_from_banks hr sPos bPos aPos workPos nBasePos wPos bound bRoom aRoom
      tRoom (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
      (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl archiveBefore)
      stopFits room degree

end AKS.IntProgram.Cyclic
