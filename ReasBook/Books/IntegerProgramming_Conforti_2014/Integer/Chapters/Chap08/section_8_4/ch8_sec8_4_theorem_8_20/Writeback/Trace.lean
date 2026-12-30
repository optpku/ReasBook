/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap08.section_8_4.ch8_sec8_4_theorem_8_20.Writeback.Wire

namespace CuttingStockProblem.Cells820.Writeback
open FlatnessBits Dense
variable {m : ℕ} (p : CuttingStockProblem m) (q : Job p)

/-- finSumFinEquiv places the counts first. finProdFinEquiv places the
residual coordinates in row order, with the last index varying fastest. -/
lemma column_order (v : Fin (dim p q) → ℕ) :
    let x := v ∘ number p q
    List.ofFn v = List.ofFn (left p q x) ++ (tailRows p q (right p q x)).flatten := by
  dsimp only
  rw [List.ofFn_add,List.ofFn_mul]
  congr 1
  · unfold tailRows
    congr 1
    apply congrArg List.ofFn
    funext j
    apply congrArg List.ofFn
    funext i
    unfold right Function.comp
    congr 1
    apply Fin.ext
    simp [number,finProdFinEquiv,Nat.mul_comm,Nat.add_comm]

lemma body_eq (v : Fin (dim p q) → ℤ) (hv : ∀ i, 0 ≤ v i) :
    let x := fun i => (v (number p q i)).toNat
    vector v = body p q (left p q x) (right p q x) := by
  let u := fun i => (v i).toNat
  have he : List.ofFn v = (List.ofFn u).map (fun n : ℕ => (n : ℤ)) := by
    simp [u,List.map_ofFn,Function.comp_def,hv]
  unfold vector
  rw [he,List.flatMap_map,column_order p q u]
  rfl

variable {q} {B : ℕ} {t : p.Table} {k : ℕ} {e : Kernel}

/-- Recover the exact bit string emitted by the selected solver. The
canonical format and nonnegative coordinates follow from certification. -/
theorem call_reply (he : e.certified (dim p q))
    (h : call p q B e = some (some t,k)) :
    ∃ b z, ∃ (r : Rows p q B b z), t = recover p q b z r.1 ∧
      FlatnessBits.run e.code (payload p q B) (e.fuel (payload p q B).length) =
        some (false :: body p q b z,k) := by
  obtain ⟨s,hc,he,hf⟩ := he
  rcases hc (mat (number p q) (systemRows p q B)) (rhs (dim p q) (systemRows p q B)) with
    ⟨z,hz⟩|⟨_,hn⟩
  · obtain ⟨r,hk,_⟩ := Solver.measured hz
    have hv := read_solution p q B z.val z.property
    have hn := ((Dense.member (number p q) (systemRows p q B) z.val).mp z.property).1
    let x := fun i => (z.val (number p q i)).toNat
    let u := recover p q (left p q x) (right p q x) hv.1
    have ht : back p q B z.val = some u := by simp only [back,dif_pos hv,u,x]
    have hread : LegacyPolytope.readVector (dim p q) (vector z.val) = some (z.val,[]) :=
      by simpa using LegacyPolytope.readVector_vector z.val []
    simp [call,payload,he,hf,hk,parse,hread,ht] at h
    refine ⟨_,_,hv,h.1.symm,?_⟩
    unfold payload
    rw [he,hf,hk,body_eq p q z.val hn,h.2]
  · obtain ⟨_,hk,_⟩ := Solver.measured hn
    simp [call,payload,he,hf,hk,parse] at h

/-- End-to-end statement for the output phase of the existing solve.
Uses the last successful job's actual program, payload and reply. -/
theorem solve_wire (bank : Bank m) (ok : Certified bank) :
    ∃ t s, solve p bank = some (t,s) ∧
      ExactDemand p.demand (p.tableUsage t) ∧ (p.tableUsage t).IsOptimal p.demand ∧
      ∃ B q k out, q ∈ jobs p ∧
        call p q B (selectKernel p bank q) = some (some t,k) ∧
        FlatnessBits.run (selectKernel p bank q).code (payload p q B)
          ((selectKernel p bank q).fuel (payload p q B).length) = some (out,k) ∧
        (receive p q out).out = (writeTable p t).out ∧
        Fast820.unpack p (receive p q out).out = some t ∧
        (receive p q out).out.length ≤ Fast820.limit p 3 3 ∧
        (receive p q out).steps ≤ Fast820.limit p 39 3 := by
  obtain ⟨u,s,hs,_,hd,ho⟩ := solve_spec p bank ok
  obtain ⟨B,j,hj,k,hk⟩ := bisect_last p bank hs
  obtain ⟨b,z,r,rfl,hr⟩ := call_reply p (for_job p bank ok hj) hk
  refine ⟨_,_,hs,hd,ho,B,j,k,_,hj,hk,hr,?_,receive_spec p j b z r.1 ho (job_bound p hj)⟩
  exact (receive_exact p j b z r.1 ho).1.trans (writeTable_exact p _).1.symm

end CuttingStockProblem.Cells820.Writeback
