/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch3.Theorem_3_7_3_SignedDrain
@[expose] public section
namespace Ch3.SignedArithmetic
open ANT.Ch4 ANTLocal.IntRAM ANT.Ch4.AdaptiveDivision ANT.Ch4.SignedTrace
open ANT.Ch4.TwoSquaresMachine.Assembly ANT.Ch4.TwoSquaresMachine.Timing
open ANT.Ch4.TwoSquaresMachine.Multiplication ANT.Ch4.InverseReadout ANT.Ch4.InverseMachine
open ANTLocal.RandomIntRAM (deterministicCode)

def drainEither := twoWay .eq (ind traceStart) (imm 1) (signedDrain false) (signedDrain true)

theorem drainEither_run (P : Program) (pc base prior width B : ℕ) (m : Memory)
    (rows tail : List ℤ) (negative : Bool) (loc : Occurs P pc drainEither)
    (large : 109 ≤ base) (buf : TraceBuffer m base prior rows)
    (layout : rows.flatMap serializeInteger=(if negative then 1 else 0)::(width:ℤ)::tail)
    (safe : BoundedMemory m B) (room : base+2+tail.length+1 ≤ B) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+drainEither.length,out⟩ (17+5*tail.length) B ∧
      outputMatches out rows := by
  let sign : ℤ := if negative then 1 else 0
  have cell := buf.data 0 (by rw [layout]; simp)
  have val : m base=sign := by simpa [layout,sign] using cell
  have rd : ANTLocal.IntRAM.read m (ind traceStart)=some sign := by
    simp [ind, ANTLocal.IntRAM.read,buf.start,val]
  rw [show 17+5*tail.length=(15+5*tail.length)+2 by omega]
  apply twoWay_run P pc B _ m .eq (ind traceStart) (imm 1) sign 1
    (signedDrain false) (signedDrain true) (fun m => outputMatches m rows) loc (fun _ => rfl) rd rfl safe
  · intro branch entry locA
    have neg : negative=false := by cases negative <;> simp_all [sign,comparison]
    subst negative
    exact signedDrain_run P entry base prior width B rows tail m false locA (by omega) buf layout safe room
  · intro branch entry locA
    have neg : negative=true := by cases negative <;> simp_all [sign,comparison]
    subst negative
    exact signedDrain_run P entry base prior width B rows tail m true locA (by omega) buf layout safe room

private theorem wordPreserved {before after : Memory} {a w : ℕ}
    (h : ∀ i<w, after (a+i)=before (a+i)) :
    wordValue after a w=wordValue before a w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [wordValue,wordValue,h w (by omega),ih (fun i hi => h i (by omega))]

private theorem appendBudget {base B : ℕ} {past : List ℤ} {z : ℤ}
    (h : base+((past++[z]).flatMap serializeInteger).length ≤ B) :
    base+(past.flatMap serializeInteger).length+(serializeInteger z).length ≤ B ∧ past.length+1 ≤ B := by
  have bound := traceRows_count_le_words (past++[z])
  simp only [List.length_append,List.length_cons,List.length_nil,zero_add] at bound
  constructor
  · simpa only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.length_append,Nat.add_assoc] using h
  · omega

private theorem oneSigned_checkpoint (P : Program) (pc source bank w x B base firstWidth : ℕ) (m : Memory)
    (past : List ℤ) (flip negative : Bool) (loc : Occurs P pc (signedAppendBlock source flip))
    (sLow : 64 ≤ source) (sHigh : source<106) (aLow : 109 ≤ bank) (above : 109 ≤ base)
    (capacity : x.size+2 ≤ w) (apart : bank+w ≤ base)
    (word : InverseWord m source bank w (x:ℤ))
    (width : m coeffWidth=(w:ℤ)) (sign : m coeffSign=(if negative then 1 else 0))
    (safe : BoundedMemory m B) (old : TraceBuffer m base firstWidth past)
    (available : base+((past++[signedValue flip negative x]).flatMap serializeInteger).length ≤ B) :
    let written := signedValue flip negative x
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+34,out⟩ (25+6*w+5*bitLength (x:ℤ)) B ∧
      TraceBuffer out base firstWidth (past++[written]) ∧
      SignedAppendFrame m out (base+(past.flatMap serializeInteger).length) (serializeInteger written).length := by
  let c := base+(past.flatMap serializeInteger).length
  obtain ⟨room,count⟩ := appendBudget available
  rw [signedSerialize_length] at room
  obtain ⟨out,ran,atCursor,atCount,data,frame⟩ := signedAppend_run P pc source bank w c past.length x B m
    flip negative loc sLow sHigh aLow capacity (by omega) old.cursor old.count word.addr width sign
    word.bits word.value_eq safe (by dsimp [c];omega) count
  exact ⟨out,ran,traceBuffer_append_signed old above _ atCount atCursor data frame,frame⟩


/-- Copy two signed words into the canonical two-integer output, preserving
the staged second operand through the first variable-width append. -/
def writePair (negQ negR : Bool) : Block :=
  seq (signedAppendBlock 83 negQ) (seq (signedAppendBlock 84 negR) drainEither)

theorem writePair_run (P : Program) (pc base prior qbank rbank w q r B : ℕ) (m : Memory)
    (negQ negR : Bool) (loc : Occurs P pc (writePair negQ negR))
    (buf : TraceBuffer m base prior []) (large : 109 ≤ base)
    (lq : 109 ≤ qbank) (lr : 109 ≤ rbank) (hq : qbank+w≤base) (hr : rbank+w≤base)
    (qfit : q.size+2≤w) (rfit : r.size+2≤w) (Q : InverseWord m 83 qbank w (q:ℤ))
    (R : InverseWord m 84 rbank w (r:ℤ)) (width : m coeffWidth=(w:ℤ))
    (sign : m coeffSign=0) (safe : BoundedMemory m B) (room : base+2*w+8≤B) :
    ∃ out, BoundedPath P ⟨pc,m⟩ ⟨pc+(writePair negQ negR).length,out⟩ (100+35*w) B ∧
      outputMatches out [signedValue negQ false q,signedValue negR false r] := by
  let v:=signedValue negQ false q
  let z:=signedValue negR false r
  have qw : bitLength (q:ℤ)≤w := by simp [bitLength];omega
  have rwid : bitLength (r:ℤ)≤w := by simp [bitLength];omega
  have lenq : (serializeInteger v).length=2+bitLength (q:ℤ) := signedSerialize_length ..
  have lenr : (serializeInteger z).length=2+bitLength (r:ℤ) := signedSerialize_length ..
  obtain ⟨one,rest⟩ := ANT.Ch4.ExtendedEuclid.occurs_seq (a:=signedAppendBlock 83 negQ) loc rfl
  obtain ⟨two,drain⟩ := ANT.Ch4.ExtendedEuclid.occurs_seq (a:=signedAppendBlock 84 negR) rest rfl
  have cap1 : base+(([v]:List ℤ).flatMap serializeInteger).length≤B := by
    simp [lenq];omega
  obtain ⟨u,first,bu,fr⟩ := oneSigned_checkpoint P pc 83 qbank w q B base prior m [] negQ false
    one (by decide) (by decide) lq large qfit hq Q width sign safe buf cap1
  have fr' : SignedAppendFrame m u base (serializeInteger v).length := by simpa [v] using fr
  have keep (i : ℕ) (hi:i<w) : u (rbank+i)=m (rbank+i) :=
    fr'.bank _ (by omega) (by omega)
  have Ru : InverseWord u 84 rbank w (r:ℤ) :=
    ⟨(fr'.control large _ (by decide) (by decide) (by decide) (by decide)).trans R.addr,
      fun i hi => by rw [keep i hi];exact R.bits i hi, (wordPreserved keep).trans R.value_eq⟩
  have cap2 : base+(([v,z]:List ℤ).flatMap serializeInteger).length≤B := by simp [lenq,lenr];omega
  obtain ⟨t,second,bt,_⟩ := oneSigned_checkpoint P (pc+34) 84 rbank w r B base prior u [v] negR false
    two (by decide) (by decide) lr large rfit hr Ru
    ((fr'.control large _ (by decide) (by decide) (by decide) (by decide)).trans width)
    ((fr'.control large _ (by decide) (by decide) (by decide) (by decide)).trans sign)
    first.output bu cap2
  let tail:=(binaryDigits q).map Int.ofNat ++ serializeInteger z
  have len : tail.length≤2*w+2 := by
    simp only [tail,List.length_append,List.length_map,lenr]
    rw [binaryDigits_width]
    change max 1 q.size + _ ≤ _
    omega
  have layout : ([v,z]:List ℤ).flatMap serializeInteger =
      (if (negQ && (q != 0)) then 1 else 0)::((binaryDigits q).length:ℤ)::tail := by
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rw [show serializeInteger v=_ from signedSerialize negQ false q]
    cases negQ <;> by_cases h:q=0 <;> simp [signedBit,tail,h]
  obtain ⟨out,last,data⟩ := drainEither_run P (pc+34+34) base prior _ B t [v,z] tail
    (negQ && (q != 0)) drain large bt layout second.output (by omega)
  refine ⟨out,?_,data⟩
  exact ((first.trans second).trans last).widen (by omega)
end Ch3.SignedArithmetic
end
