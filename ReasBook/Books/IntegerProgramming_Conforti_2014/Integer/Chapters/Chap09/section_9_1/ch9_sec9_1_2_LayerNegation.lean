/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_LayerProduct

/-! Exact cost of the negative output branch. The simulated right stack
stays empty throughout negation, so each emit uses exactly five steps. -/
namespace FlatnessBits.LayerNegation
open Binary ProgramChain

private def loop (j : ℕ) (xs acc : Bits) : Config := ⟨j,xs,[],acc⟩

private theorem pair (q : Program) (j : ℕ) (hj : j = 0 ∨ j = 1)
    (b : Bool) (xs acc : Bits) :
    ∃ k a, (k = 0 ∨ k = 1) ∧
      Steps (chain WordMagnitude.code q) (encode (loop j (b::xs) acc))
        (encode (loop k xs (a::acc))) 6 ∧
      ∀ f y t, execute WordMagnitude.code (f+2) (loop j (b::xs) acc) = some (y,t) →
        ∃ u, execute WordMagnitude.code f (loop k xs (a::acc)) = some (y,u) := by
  have aux (i k : ℕ) (a : Bool) (p : Instr)
      (hp : WordMagnitude.code[j]? = some p)
      (ha : advance (loop j (b::xs) acc) p = some (loop i xs acc))
      (he : WordMagnitude.code[i]? = some (.emit a k)) :
      Steps (chain WordMagnitude.code q) (encode (loop j (b::xs) acc))
        (encode (loop k xs (a::acc))) 6 ∧
      ∀ f y t, execute WordMagnitude.code (f+2) (loop j (b::xs) acc) = some (y,t) →
        ∃ u, execute WordMagnitude.code f (loop k xs (a::acc)) = some (y,u) := by
    have ht : ticks (loop j (b::xs) acc) p = 1 := by
      rcases hj with rfl | rfl <;> cases hp <;> rfl
    constructor
    · have h := instruction q (s := loop j (b::xs) acc) hp ha
      rw [ht] at h
      exact join h (instruction q (s := loop i xs acc) (t := loop k xs (a::acc)) he rfl)
    · intro f y t h
      have he' : advance (loop i xs acc) (.emit a k) = some (loop k xs (a::acc)) := rfl
      simp only [execute,show (loop j (b::xs) acc).pc = j from rfl,hp,Option.bind_eq_bind,
        Option.bind_some,ha,show (loop i xs acc).pc = i from rfl,he,he'] at h
      rcases hrun : execute WordMagnitude.code f (loop k xs (a::acc)) with _|⟨z,u⟩
      · rw [hrun] at h; contradiction
      · rw [hrun] at h
        simp only [Option.bind_some,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
        exact ⟨u,by rw [h.1]⟩
  rcases hj with rfl | rfl <;> cases b
  · exact ⟨0,false,.inl rfl,aux 2 0 false (.pop false 5 2 3) rfl rfl rfl⟩
  · exact ⟨1,true,.inr rfl,aux 3 1 true (.pop false 5 2 3) rfl rfl rfl⟩
  · exact ⟨1,true,.inr rfl,aux 3 1 true (.pop false 5 3 4) rfl rfl rfl⟩
  · exact ⟨1,false,.inr rfl,aux 4 1 false (.pop false 5 3 4) rfl rfl rfl⟩

private theorem simulated (q : Program) (xs acc : Bits) (j t : ℕ) (hj : j = 0 ∨ j = 1)
    (y : Bits)
    (h : execute WordMagnitude.code (2 * xs.length + 2) (loop j xs acc) = some (y, t)) :
    Steps (chain WordMagnitude.code q) (encode (loop j xs acc))
      (state (base WordMagnitude.code.length) y []) (8*xs.length+2*acc.length+4) := by
  induction xs generalizing acc j t with
  | nil =>
    have hy : y = acc.reverse := by
      rcases hj with rfl | rfl <;>
        change some (acc.reverse,2) = some (y,t) at h <;> exact (Prod.mk.inj (Option.some.inj h)).1.symm
    subst y
    have hs : Steps (chain WordMagnitude.code q) (encode (loop j [] acc))
        (encode (loop 5 [] acc)) 1 := by
      rcases hj with rfl | rfl
      · exact instruction q (s := loop 0 [] acc) (t := loop 5 [] acc)
          (p := WordMagnitude.code) (i := .pop false 5 2 3) rfl rfl
      · exact instruction q (s := loop 1 [] acc) (t := loop 5 [] acc)
          (p := WordMagnitude.code) (i := .pop false 5 3 4) rfl rfl
    have hf := finish q (p := WordMagnitude.code) (j := 5) rfl [] [] acc
    rw [show 8*([ ] : Bits).length+2*acc.length+4 =
      1+(([] : Bits).length+2*([ ] : Bits).length+2*acc.length+3) by simp only [List.length_nil]; omega]
    exact join hs hf
  | cons b xs ih =>
    obtain ⟨k,a,hk,hstep,hn⟩ := pair q j hj b xs acc
    rw [List.length_cons,show 2*(xs.length+1)+2 = 2*xs.length+2+2 by omega] at h
    obtain ⟨u,hu⟩ := hn _ _ _ h
    rw [show 8*(b::xs).length+2*acc.length+4 =
      6+(8*xs.length+2*(a::acc).length+4) by simp only [List.length_cons];omega]
    exact join hstep (ih _ _ u hk hu)

theorem chain_exact {q : Program} {y : Bits} {f t : ℕ} {w : ℕ} {z : ℤ}
    (hq : run q (word w (-z)) f = some (y, t)) :
    run (chain WordMagnitude.code q) (word w z) (f+(8*w+4)+1) = some (y,t+(8*w+4)+1) := by
  have hn := WordMagnitude.neg_all w z
  rw [WordMagnitude.neg,word_length] at hn
  have hx := simulated q (word w z) [] 0 _ (.inl rfl) (word w (-z))
    (by rw [word_length]; exact hn)
  simp only [word_length,List.length_nil,mul_zero,Nat.add_zero] at hx
  have he : execute (chain WordMagnitude.code q) f (state (base WordMagnitude.code.length)
      (word w (-z)) []) = some (y,t) := by
    have r := (relocated (preamble WordMagnitude.code) q { left := word w (-z) } f).trans hq
    rw [show move (preamble WordMagnitude.code).length {left := word w (-z)} =
      state (base WordMagnitude.code.length) (word w (-z)) [] by simp [move,state,size]] at r
    exact r
  have hs : Steps (chain WordMagnitude.code q) {left := word w z}
      (encode (loop 0 (word w z) [])) 1 := step (i := .push true false (base 0)) rfl rfl stop
  exact hs (hx he)

def charge (w : ℕ) (z : ℤ) :=
  EmitNatural.cost w z.natAbs + (if z < 0 then 8*w+5 else 0) + (4*w+3)

theorem output (w : ℕ) (z : ℤ) (h : EncodingSize.integer z ≤ w) :
    run SignedOutput.code (word w z) (SignedOutput.fuel w) =
      some (integer z,charge w z) := by
  have hs := SignedOutput.sign (word w z)
  rw [decode_word _ _ h] at hs
  rw [EncodingSize.integer_eq] at h
  have ha := EmitNatural.execution w z.natAbs (by omega)
  rw [EmitNatural.emit,word_length] at ha
  by_cases hz : z < 0
  · rw [decide_eq_true hz] at hs
    rw [Int.natCast_natAbs,abs_of_neg hz] at ha
    have hn := chain_exact (z := z) ha
    have he := SignedOutput.branch EmitNatural.code SignedOutput.negative
      (word w z) (natural z.natAbs) true _ _ hs hn
    rw [word_length] at he
    rw [integer,decide_eq_true hz,charge,if_pos hz,show 8*w+5 = 8*w+4+1 by omega,
      ← Nat.add_assoc _ (8*w+4) 1]
    exact run_mono he (by
      unfold SignedOutput.fuel allowance WordMagnitude.negCost
      nlinarith)
  · rw [decide_eq_false hz] at hs
    rw [Int.natCast_natAbs,abs_of_nonneg (le_of_not_gt hz)] at ha
    have he := SignedOutput.branch EmitNatural.code SignedOutput.negative
      (word w z) (natural z.natAbs) false _ _ hs ha
    rw [word_length] at he
    rw [integer,decide_eq_false hz,charge,if_neg hz,Nat.add_zero]
    exact run_mono he (by unfold SignedOutput.fuel; omega)

theorem linear (w : ℕ) (z : ℤ) (h : EncodingSize.integer z ≤ w) :
    charge w z ≤ 19*w+9 := by
  rw [EncodingSize.integer_eq] at h
  unfold charge EmitNatural.cost
  split <;> omega

end FlatnessBits.LayerNegation
