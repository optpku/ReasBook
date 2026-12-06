/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.FastFactor.TableQuotient
import Mathlib.Tactic

/-! One physical refinement of a residual from the selected table rows: compute
their addresses, subtract, extract a monic gcd, and divide the saved residual. -/
@[expose] public section
namespace ANTLocal.Ch20.FastFactor
open Polynomial ANTLocal.Computation.FieldRAM
open ANTLocal.Ch17.DenseBezout ANTLocal.Ch17.LongRemainder
open DistinctDegree FrobeniusTestMachine

def tableStepCode (e ret : ℕ) : Program := tablePointersCode ++ tableSelectorCode (e+12) ++
  tableQuotientCode ((e+12)+63) ret

theorem tableStepCode_length (e ret : ℕ) : (tableStepCode e ret).length=98 := rfl

attribute [local irreducible] run

/-- For degree `k`, compute its table indices on the RAM and remove precisely
the source DDF factor. All tables above the quotient scratch cell survive. -/
theorem table_step_run {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (P : Program) (x : Input F) (t e ret m k n A B U : ℕ) (f g : F[X]) (G H : ℕ → F[X])
    (hm : 0<m) (hk : 0<k) (covered : k≤(m-1)*m)
    (gm : g.Monic) (residual : g ∣ f) (sqfree : Squarefree g)
    (giants : ∀ j, 0<j → j<m → f ∣ G j-X^(Fintype.card F^(j*m)))
    (babies : ∀ i, i<m → f ∣ H i-X^(Fintype.card F^i))
    (widthDiff : width (G (giantIndex m k)-H (babyIndex m k)) ≤ n) (wg : width g ≤ n)
    (saved : 2*n+2≤U) (site : ∀ i < 98, P[e+i]?=(tableStepCode e ret)[i]?)
    (pc : (run P x t).pc=e) (live : (run P x t).status=.running)
    (degree : (run P x t).naturals 79=k) (block : (run P x t).naturals 78=m)
    (row : (run P x t).naturals 72=n) (giantPtr : (run P x t).naturals 68=A)
    (babyPtr : (run P x t).naturals 69=B) (backup : (run P x t).naturals 66=U)
    (scratch : (run P x t).naturals 67=U+n)
    (width0 : (run P x t).naturals 0=n) (width1 : (run P x t).naturals 1=width g)
    (giantCells : ∀ j, 0<j → j<m → ∀ l<n, (run P x t).fields (A+(j-1)*n+l)=(G j).coeff l)
    (babyCells : ∀ i, i<m → ∀ l<n, (run P x t).fields (B+i*n+l)=(H i).coeff l)
    (packed : ∀ l < width g, (run P x t).fields (n+l)=g.coeff l)
    (modulus : ∀ l < n, (run P x t).fields (U+l)=g.coeff l) :
    ∃ ticks, let s := run P x t
             let z := run P x (t+ticks)
             let h := gcd g (X^(Fintype.card F^k)-X)
             z.pc=ret ∧ z.status=.running ∧
             (∀ l < n, z.fields l=h.coeff l) ∧
             (∀ l < n-h.natDegree, z.fields (U+(h.natDegree+l))=(g /ₘ h).coeff l) ∧
             (∀ l < h.natDegree, z.fields (U+l)=0) ∧
             (∀ l, U+n < l → z.fields l=s.fields l) ∧
             z.fieldOps ≤ s.fieldOps+(2*n+4)*(2*n)+3*n+1+2*n*n ∧
             z.fieldSpace ≤ max (max (max s.fieldSpace
               (max (A+(giantIndex m k-1)*n+n) (B+babyIndex m k*n+n))) (2*n+2)) (U+n+1) ∧
             z.naturals 8=h.natDegree ∧ (∀ r, 55≤r → r≠71 → r≠73 → r≠74 → r≠75 →
               r≠76 → r≠77 → r≠80 → r≠81 → z.naturals r=s.naturals r) := by
  have lp : tablePointersCode.length=12 := rfl
  have lg := tableSelectorCode_length (e+12)
  have ptrSite i (hi : i<12) : P[e+i]?=tablePointersCode[i]? := by
    rw [site _ (by omega),tableStepCode,List.getElem?_append_left (by rw [List.length_append,lp,lg];omega),
      List.getElem?_append_left (by omega)]
  have selSite i (hi : i<63) : P[(e+12)+i]?=(tableSelectorCode (e+12))[i]? := by
    rw [Nat.add_assoc,site _ (by omega),tableStepCode,List.getElem?_append_left (by rw [List.length_append,lp,lg];omega),
      List.getElem?_append_right (by omega),lp,Nat.add_sub_cancel_left]
  have quoSite i (hi : i<23) : P[((e+12)+63)+i]?=(tableQuotientCode ((e+12)+63) ret)[i]? := by
    rw [show (e+12)+63+i=e+(75+i) by omega,site _ (by omega),tableStepCode,
      List.getElem?_append_right (by rw [List.length_append,lp,lg];omega),List.length_append,lp,lg,
      show 75+i-(12+63)=i by omega]
  let a := A+(giantIndex m k-1)*n
  let b := B+babyIndex m k*n
  let h := gcd g (X^(Fintype.card F^k)-X)
  obtain ⟨jp,jm,im,addr⟩ := sweep_indices hm hk covered
  obtain ⟨p0,l0,r71,r72,r73,r74,r75,fields,ops,space,regs⟩ :=
    table_pointers_run P x t e m k n A B ptrSite pc live degree block row giantPtr babyPtr
  have old (r : ℕ) (hr : r<71) : (run P x (t+12)).naturals r=(run P x t).naturals r :=
    regs r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨v,p1,l1,ww,hh,op1,sp1,ff,rr⟩ := table_selector_run P x (t+12) (e+12) n a b f g
    (G (giantIndex m k)) (H (babyIndex m k)) gm residual sqfree addr (giants _ jp jm) (babies _ im)
    widthDiff wg selSite p0 l0 r71 r72 r73 r74 r75 ((old 0 (by decide)).trans width0)
    ((old 1 (by decide)).trans width1)
    (fun j hj => (congrFun fields _).trans (giantCells _ jp jm j hj))
    (fun j hj => (congrFun fields _).trans (babyCells _ im j hj))
    (fun j hj => (congrFun fields _).trans (packed j hj))
  have w : g.natDegree < n := by simpa [width,gm.ne_zero,Nat.succ_le_iff] using wg
  have fit : g.degree < (n : ℕ) := by rw [degree_eq_natDegree gm.ne_zero];exact Nat.cast_lt.mpr w
  have div : h ∣ g := gcd_dvd_left _ _
  have hnz : h≠0 := fun eq => gm.ne_zero (zero_dvd_iff.mp (eq ▸ div))
  have hn : h.Monic := (normalize_eq_self_iff_monic hnz).mp (normalize_gcd _ _)
  have he : h.natDegree < n := (natDegree_le_of_dvd div gm.ne_zero).trans_lt w
  obtain ⟨ep,el,eo,es,ec,eq,ez,ef,degree8,qr⟩ := table_quotient_run P x (t+12+v) ((e+12)+63) ret n U g h
    hn div fit he (by omega) quoSite p1 l1 ww ((rr 72 (by decide) (by decide) (by decide) (by decide)).trans r72)
    ((rr 75 (by decide) (by decide) (by decide) (by decide)).trans r75)
    ((rr 66 (by decide) (by decide) (by decide) (by decide)).trans ((old 66 (by decide)).trans backup))
    ((rr 67 (by decide) (by decide) (by decide) (by decide)).trans ((old 67 (by decide)).trans scratch))
    (fun j hj => (ff _ (by omega)).trans ((congrFun fields _).trans (modulus j hj))) hh
  refine ⟨12+v+5+Quotient.quotientFuel h.natDegree n,?_⟩
  dsimp only
  rw [show t+(12+v+5+Quotient.quotientFuel h.natDegree n)=t+12+v+5+Quotient.quotientFuel h.natDegree n by omega]
  refine ⟨ep,el,ec,eq,ez,?_,?_,?_,degree8,?_⟩
  · intro j hj
    exact (ef j hj).trans ((ff j (by omega)).trans (congrFun fields j))
  · have bound := Nat.mul_le_mul (Nat.mul_le_mul_left 2 he.le) (Nat.sub_le n h.natDegree)
    omega
  · rw [space] at sp1
    exact es.trans (max_le_max_right _ sp1)
  · intro r high h71 h73 h74 h75 h76 h77 h80 h81
    exact (qr r (by omega)).trans ((rr r high h71 h76 h77).trans
      (regs r h71 h73 h74 h75 h80 h81))

end ANTLocal.Ch20.FastFactor
