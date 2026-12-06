/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.RandomBank
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Handoff
open ANTLocal.Computation EDFMachine ANTLocal.Ch19 Proposal Proposal.TrialAccounting
private theorem bind_on_support {A B : Type*} (p : PMF A) (f g : A → PMF B)
    (h : ∀ x∈p.support,f x=g x) : p.bind f=p.bind g := by
  ext y
  simp only [PMF.bind_apply]
  apply tsum_congr
  intro x
  by_cases hx : x∈p.support
  · rw [h x hx]
  · have zero : p x=0 := by simpa [PMF.mem_support_iff] using hx
    rw [zero,zero_mul,zero_mul]

theorem coupled_bind {A B C D : Type*} {R : A → B → Prop} {S : C → D → Prop}
    {p : PMF A} {q : PMF B} (init : Coupled R p q)
    (f : A → PMF C) (g : B → PMF D)
    (each : ∀ a∈p.support,∀ b∈q.support,R a b → Coupled S (f a) (g b)) :
    Coupled S (p.bind f) (q.bind g) := by
  classical
  obtain ⟨J,hl,hr,relation⟩:=init
  have linked (z : A×B) (hz : z∈J.support) : Coupled S (f z.1) (g z.2) := by
    apply each z.1 _ z.2 _ (relation z hz)
    · rw [←hl,PMF.support_map]; exact ⟨z,hz,rfl⟩
    · rw [←hr,PMF.support_map]; exact ⟨z,hz,rfl⟩
  let K (z : A×B) := if h : z∈J.support then Classical.choose (linked z h)
    else (f z.1).bind (fun c ↦ (g z.2).map (fun d ↦ (c,d)))
  have law (z) (hz : z∈J.support) : (K z).map Prod.fst=f z.1 ∧
      (K z).map Prod.snd=g z.2 ∧ ∀ w∈(K z).support,S w.1 w.2 := by
    simpa only [K,dif_pos hz] using Classical.choose_spec (linked z hz)
  refine ⟨J.bind K,?_,?_,?_⟩
  · rw [PMF.map_bind,←hl,PMF.bind_map]
    exact bind_on_support J _ _ (fun z hz ↦ (law z hz).1)
  · rw [PMF.map_bind,←hr,PMF.bind_map]
    exact bind_on_support J _ _ (fun z hz ↦ (law z hz).2.1)
  · intro w hw
    obtain ⟨z,hz,hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hw
    exact (law z hz).2.2 w hw

/-- Any finite phase with live proper prefixes simulates at exactly four
instructions per source step on the caller's actual random tape. -/
theorem bank_prefix {F : Type*} [Field F] [Fintype F] (body P : Program) {entry resume cap offset : ℕ}
    {kn : ℕ → ℕ} {kf : ℕ → F} (s t : State F × ℕ) (fuel : ℕ)
    (loc : Placed P entry (randomBank entry resume body))
    (enc : BankPair entry resume cap offset kn kf s t)
    (live : ∀ j<fuel,∀ z∈(continueCountedKernel body j s).support,z.1.status=.running)
    (safe : ∀ j≤fuel,∀ z∈(continueCountedKernel body j s).support,z.1.status≠.fault) :
    Coupled (BankPair entry resume cap offset kn kf)
      (continueCountedKernel body fuel s) (continueCountedKernel P (4*fuel) t) := by
  induction fuel with
  | zero => exact coupled_pure enc
  | succ n ih =>
    have prev := ih (fun j hj ↦ live j (by omega)) (fun j hj ↦ safe j (by omega))
    rw [Nat.mul_succ,continuation_succ_right,continuation_add]
    refine coupled_bind prev _ _ (fun a ha b _ eq ↦ ?_)
    apply random_bank_step body P loc eq (live n (by omega) a ha)
    intro z hz
    apply safe (n+1) le_rfl z
    rw [continuation_succ_right,PMF.support_bind]
    exact Set.mem_iUnion.2 ⟨a,Set.mem_iUnion.2 ⟨ha,hz⟩⟩

end ANTLocal.Ch20.Berlekamp.Handoff
