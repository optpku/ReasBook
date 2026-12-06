/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-! # Correctly indexed extended Euclidean trace.
q_i=r_(i-1)/r_i is one-based. Each recursive trace row is transformed from
coefficients of (b,a mod b) to coefficients of (a,b), so there is no shift between
zero-based quotient arrays and one-based coefficient recurrences. The final zero
row is retained, as in the source's EEA(a,b). -/

@[expose] public section

namespace ANTLocal.Euclid

structure Row where
  r : ℕ
  s : ℤ
  t : ℤ
  deriving DecidableEq, Repr

def trace (a b : ℕ) : List Row :=
  if hb : b = 0 then [⟨a, 1, 0⟩, ⟨0, 0, 1⟩]
  else ⟨a, 1, 0⟩ :: (trace b (a % b)).map
    (fun row ↦ ⟨row.r, row.t, row.s - (a / b : ℕ) * row.t⟩)
termination_by b
  decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero hb)

def divisions (a b : ℕ) : ℕ := (trace a b).length - 2

def row (a b i : ℕ) : Row := (trace a b).getD i ⟨0, 0, 0⟩

def r (a b i : ℕ) : ℕ := (row a b i).r
def s (a b i : ℕ) : ℤ := (row a b i).s
def t (a b i : ℕ) : ℤ := (row a b i).t

def q (a b i : ℕ) : ℕ := if i = 0 then 0 else r a b (i - 1) / r a b i

def result (a b : ℕ) : Row := row a b (divisions a b)

def triples (a b : ℕ) : List ℤ :=
  (trace a b).flatMap (fun row ↦ [(row.r : ℤ), row.s, row.t])

theorem trace_bezout (a b : ℕ) (hab : b ≤ a) (i : ℕ) (hi : i ≤ divisions a b + 1) :
    (a : ℤ) * s a b i + (b : ℤ) * t a b i = r a b i := by
      have hall : ∀ (B A : ℕ) (x : Row), x ∈ trace A B → (A : ℤ) * x.s + (B : ℤ) * x.t = x.r := by
        intro B
        induction B using Nat.strong_induction_on with
        | h B ih =>
          intro A x hx
          by_cases hB : B = 0
          · subst B
            rw [trace] at hx
            simp only [↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hx
            obtain rfl | rfl := hx <;> simp
          · rw [trace] at hx
            simp only [hB, ↓reduceDIte, List.mem_cons, List.mem_map] at hx
            rcases hx with rfl | ⟨y,hy,rfl⟩
            · simp
            · have hr := ih (A % B) (Nat.mod_lt _ (Nat.pos_of_ne_zero hB)) B y hy
              have hd : ((A % B : ℕ) : ℤ) + (B : ℤ) * (A / B : ℕ) = (A : ℤ) := by
                exact_mod_cast Nat.mod_add_div A B
              change (A : ℤ) * y.t + (B : ℤ) * (y.s - (A / B : ℕ) * y.t) = (y.r : ℤ)
              calc
                _ = (B : ℤ) * y.s + ((A : ℤ) - (B : ℤ) * (A / B : ℕ)) * y.t := by ring
                _ = _ := by rw [show ((A : ℤ) - (B : ℤ) * (A / B : ℕ)) = ((A % B : ℕ) : ℤ) by omega, hr]
      change (a : ℤ) * (row a b i).s + (b : ℤ) * (row a b i).t = (row a b i).r
      unfold row
      by_cases hin : i < (trace a b).length
      · rw [List.getD_eq_getElem _ _ hin]
        exact hall b a _ (List.getElem_mem hin)
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hin)]
        simp

theorem result_gcd (a b : ℕ) (hab : b ≤ a) :
    (result a b).r = Nat.gcd a b := by
      have hl : ∀ (B A : ℕ), 2 ≤ (trace A B).length := by
        intro B
        induction B using Nat.strong_induction_on with
        | h B ih =>
          intro A
          by_cases hB : B = 0
          · subst B
            rw [trace]
            simp
          · rw [trace]
            simp only [hB, ↓reduceDIte, List.length_cons, List.length_map]
            exact Nat.le_trans (ih (A % B) (Nat.mod_lt _ (Nat.pos_of_ne_zero hB)) B) (Nat.le_succ _)
      have hres : ∀ (B A : ℕ), (result A B).r = Nat.gcd A B := by
        intro B
        induction B using Nat.strong_induction_on with
        | h B ih =>
          intro A
          by_cases hB : B = 0
          · subst B
            unfold result row divisions
            rw [trace]
            simp
          · have hmod := Nat.mod_lt A (Nat.pos_of_ne_zero hB)
            let f : Row → Row := fun y => ⟨y.r,y.t,y.s - (A / B : ℕ)*y.t⟩
            have ht : trace A B = ⟨A,1,0⟩ :: (trace B (A % B)).map f := by
              rw [trace]
              simp only [hB,↓reduceDIte, f]
            have hdiv : divisions A B = divisions B (A % B) + 1 := by
              unfold divisions
              rw [ht,List.length_cons,List.length_map]
              have := hl (A % B) B
              omega
            change ((trace A B).getD (divisions A B) ⟨0,0,0⟩).r = _
            rw [ht, hdiv]
            change (((trace B (A % B)).map f).getD (divisions B (A % B)) ⟨0,0,0⟩).r = _
            rw [show (⟨0,0,0⟩ : Row) = f ⟨0,0,0⟩ by simp [f], List.getD_map]
            change (result B (A % B)).r = _
            rw [ih (A % B) hmod B, Nat.gcd_comm A B,
                Nat.gcd_rec B A, Nat.gcd_comm (A % B)]
      exact hres b a

end ANTLocal.Euclid

end
