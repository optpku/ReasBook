/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_5.ch1_sec1_5_2_remark_1_13.Many.Probe

namespace ColumnProgram
variable {m n b w d : ℕ} {A : Tab m n}

lemma exchange_spec (j c : Fin n) (hs : Small A b) (hw : b ≤ w) :
    Runs A n (exchange A j c) ∧ (exchange A j c).cost ≤ C m n w := by
  unfold exchange
  split
  · exact ⟨idle ..,charge_le hs hw⟩
  next ne => exact ⟨single _ (o := .swap j c) ⟨j.isLt,c.isLt,ne⟩,
    one_le hs hw (o := .swap j c) (Nat.zero_le _)⟩

/-- A trial is made on a fresh copy. Charge both exchange and elimination
even if another column has already passed. -/
def search (h : m ≤ n) (A : Tab m n) (j : Fin n) : List (Fin n) → Fin n × Trace m n
  | [] => (j,stop A)
  | c::l =>
    let z := search h A j l
    if j ≤ c then
      let a := exchange A j c
      let p := eliminate h a.out j (min m j.val)
      (if succeeds j p.out then c else z.1,
       skip (skip (skip a p) (stop p.out)) z.2)
    else (z.1,skip (stop A) z.2)

def searchLimit (m n w b : ℕ) := n*(C m n w + probeLimit m n w b + C m n w)+C m n w

lemma search_spec (h : m ≤ n) (j : Fin n) (ht : Tri h A j.val) (hs : Small A b)
    (hw : mid m b ≤ w) (ha : (rat A).rank = m) :
    let z := search h A j (List.finRange n)
    j ≤ z.1 ∧ succeeds j (probe h A j z.1).out = true ∧ z.2.cost ≤ searchLimit m n w b := by
  let ok := fun c => j ≤ c ∧ succeeds j (probe h A j c).out = true
  let u := C m n w + probeLimit m n w b + C m n w
  have hb : b ≤ w := by unfold mid at hw; omega
  have aux (l : List (Fin n)) :
      ((∃ c ∈ l, ok c) → ok (search h A j l).1) ∧
      (search h A j l).2.cost ≤ l.length*u+C m n w := by
    induction l with
    | nil => exact ⟨by simp,by simpa [search] using charge_le hs hb⟩
    | cons c l ih =>
      have rest (e : ¬ok c) (g : ∃ v ∈ c::l, ok v) : ok (search h A j l).1 := by
        obtain ⟨v,hv,hv'⟩ := g
        exact ih.1 ⟨v,(List.mem_cons.mp hv).resolve_left (by rintro rfl; contradiction),hv'⟩
      rw [search,List.length_cons,Nat.succ_mul]
      split
      next jc =>
        have hp := probe_spec h j c jc ht hs hw
        have he := (exchange_spec j c hs hb).2
        have hz : (stop (probe h A j c).out).cost ≤ C m n w := charge_le hp.2.2.2.1 hw
        have ht := hp.2.2.2.2
        constructor
        · dsimp only
          split
          next e => exact fun _ => ⟨jc,e⟩
          next e => exact rest (fun h => e h.2)
        · dsimp only [skip]
          have := ih.2
          unfold probe at hz ht
          unfold u at *
          omega
      next jc =>
        have e : (stop A).cost ≤ C m n w := charge_le hs hb
        exact ⟨rest (fun h => jc h.1),by dsimp only [skip]; have := ih.2; unfold u at *; omega⟩
  obtain ⟨c,hc⟩ := candidate h j ht hs ha
  obtain ⟨h₁,h₂⟩ := aux (List.finRange n)
  have hc' := h₁ ⟨c,List.mem_finRange _,hc⟩
  rw [List.length_finRange] at h₂
  exact ⟨hc'.1,hc'.2,h₂⟩

def orient (A : Tab m n) (j : Fin n) :=
  if e : j.val < m then
    if A ⟨j.val,e⟩ j < 0 then one A (.neg j) else stop A
  else stop A

lemma orient_spec (h : m ≤ n) (j : Fin n) (ht : Tri h A j.val)
    (hz : ∀ i : Fin m, i.val < j.val → A i j = 0) (ok : succeeds j A = true)
    (hs : Small A b) (hw : b ≤ w) :
    let z := orient A j
    Runs A (j.val+1) z ∧ Tri h z.out (j.val+1) ∧ Small z.out b ∧ z.cost ≤ C m n w := by
  have tri : ∀ B : Tab m n, (∀ r c, c ≠ j → B r c = A r c) →
      (∀ r : Fin m, r.val < j.val → B r j = 0) →
      (∀ r : Fin m, r.val = j.val → 0 < B r j) → Tri h B (j.val+1) := by
    intro B keep zero pos r hr
    by_cases er : r.val = j.val
    · have e : r.castLE h = j := Fin.ext er
      rw [e]
      exact ⟨pos r er,fun _ _ _ => by omega⟩
    · have rl : r.val < j.val := by omega
      refine ⟨lt_of_lt_of_eq (ht r rl).1 (keep _ _ (Fin.ne_of_val_ne er)).symm,?_⟩
      intro c ec cl
      by_cases e : c = j
      · subst c; exact zero r rl
      · rw [keep _ _ e]
        exact (ht r rl).2 _ ec (by have := Fin.val_ne_of_ne e; omega)
  unfold orient
  split
  next e =>
    simp only [succeeds,dif_pos e,decide_eq_true_eq] at ok
    split
    next lt =>
      refine ⟨single A (o := .neg j) (Nat.lt_succ_self _),tri _ ?_ ?_ ?_,?_,
        one_le hs hw (o := .neg j) (Nat.zero_le _)⟩
      · intro r c g; simp [one_out,g]
      · intro r g; simp [one_out,hz r g]
      · intro r g
        have eq : r = ⟨j.val,e⟩ := Fin.ext g
        subst r; simp [one_out,lt]
      · intro i c; by_cases e : c = j <;> simp [one_out,e] <;> apply hs
    next ge =>
      refine ⟨idle ..,tri _ (fun _ _ _ => rfl) hz ?_,hs,charge_le hs hw⟩
      intro r g
      have eq : r = ⟨j.val,e⟩ := Fin.ext g
      subst r; change 0 < A _ _; omega
  next e => exact ⟨idle ..,tri _ (fun _ _ _ => rfl) hz (fun r g => by omega),hs,charge_le hs hw⟩

def room (m b : ℕ) := mid m b + m*(mid m b+2)
def roundLimit (m n w b : ℕ) := searchLimit m n w b +
  (C m n w + (probeLimit m n w b + (C m n w + (C m n w + m*((m+1)*C m n w)))))

def round (h : m ≤ n) (A : Tab m n) (j : Fin n) : Trace m n :=
  let z := search h A j (List.finRange n)
  let a := exchange A j z.1
  let p := eliminate h a.out j (min m j.val)
  let q := orient p.out j
  let u := clean h q.out (min m (j.val+1))
  let r := join a (join p (join q u))
  skip z.2 r

theorem round_spec (h : m ≤ n) (j : Fin n) (ht : Tri h A j.val)
    (hs : Small A b) (hw : room m b ≤ w) (ha : (rat A).rank = m) (ho : Origin j.val d A) :
    let z := round h A j
    Runs A n z ∧ Form h z.out (j.val+1) ∧ Origin (j.val+1) d z.out ∧
      Small z.out (room m b) ∧ z.cost ≤ roundLimit m n w b := by
  have hm : mid m b ≤ w := by unfold room at hw; omega
  have hb : b ≤ w := by unfold mid at hm; omega
  let z := search h A j (List.finRange n)
  let c := z.1
  let a := exchange A j c
  let p := probe h A j c
  let q := orient p.out j
  let u := clean h q.out (min m (j.val+1))
  obtain ⟨jc,ok,cs⟩ := search_spec h j ht hs hm ha
  obtain ⟨ra,ca⟩ := exchange_spec j c hs hb
  obtain ⟨rp,tp,zp,sp,cp⟩ := probe_spec h j c jc ht hs hm
  obtain ⟨rq,tq,sq,cq⟩ := orient_spec h j tp zp ok sp hm
  have hu : mid m b + min m (j.val+1)*(mid m b+2) ≤ room m b :=
    Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (min_le_left ..))
  obtain ⟨ru,tu,red,_,su,cu⟩ := clean_spec h _ (min_le_left ..) (min_le_right ..) tq sq (hu.trans hw)
  have rs : Runs a.out (j.val+1) (join p (join q u)) := rp.join (rq.join ru)
  have r := ra.join (rs.raise j.isLt)
  have o : Origin j.val d a.out := by
    unfold a; rw [exchange_eq]
    exact ho.swap j c le_rfl jc
  refine ⟨r.skip z.2,
    ⟨tu,fun i hi => red i (lt_min i.isLt hi)⟩,o.next (z := join p (join q u)) rs,su.mono hu,?_⟩
  exact Nat.add_le_add cs (Nat.add_le_add ca (Nat.add_le_add cp
    (Nat.add_le_add cq (cu.trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (min_le_left ..)))))))

end ColumnProgram
