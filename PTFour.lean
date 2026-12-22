import PTFlood
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! Four-vertex paths use exactly four nested lists. No unbounded enumeration of words is part of the certificate. -/
open FG
section
variable {α : Type}
def extend (V : List α) (words : List (List α)) :=
  V.flatMap (fun a => words.map (fun p => a::p))
def four (V : List α) := extend V (extend V (extend V (extend V [[]])))

variable [DecidableEq α]
def simple (P : List α) :=
  (List.ofFn fun j : Fin P.length => decide (P.get j ∉ P.drop (j.val+1))).all id

theorem simple_spec (P : List α) : simple P = decide P.Nodup := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    unfold simple at *
    rw [List.ofFn_succ,List.all_cons]
    change (decide (a ∉ P) && simple P) = _
    rw [show simple P = _ from ih]
    simp

theorem quadChoice (V : List α) (T : Graph α) :
    ((four V).filter fun p => simple p && follows T p) = paths4 V T := by
  have h : four V = wordsOf V 4 := rfl
  rw [paths4,h]
  simp only [simple_spec]

def keepPath (P : List α) (W : List (List α)) :=
  if P.any (fun a => decide (a ∈ W.flatten)) then W else P::W

theorem pack_eq (z : List (List α)) : z.foldr keepPath [] = disjointScan z := by
  induction z with
  | nil => rfl
  | cons p z ih => rw [List.foldr_cons,disjointScan,ih]; rfl

theorem keep_sublist (z : List (List α)) : (z.foldr keepPath []).Sublist z := by
  induction z with
  | nil => exact .slnil
  | cons p z ih =>
    rw [List.foldr_cons,keepPath]
    split
    · exact .cons p ih
    · exact .cons₂ p ih
end
pt_derive extend
pt_derive four
pt_derive simple
pt_via FG.paths4 using quadChoice
pt_derive keepPath

theorem packCost (X : Scope) (A : X.dom → Type) (K : Kind X A) (c : Codec K)
    (d : ∀ i, DecidableEq (A i)) (z : ∀ i, List (List (A i))) (hz : Ok K.seq.seq z) :
    Ok K.seq.seq (fun i => @disjointScan (A i) (d i) (z i)) := by
  let f := fun i => @keepPath (A i) (d i)
  have hf : Ok (K.seq.arr (K.seq.seq.arr K.seq.seq)) f := by
    apply Ok.lam2
    intro Y g a ha s hs
    exact Rules.ConstrainedForest.PT.keepPath Y _ (K.pre g) (c.pre g) (fun i => d (g i)) a ha s hs
  have hs := Ok.rearrange (f:=f) c.seq hz @hf
    (fun i s => (@keep_sublist (A i) (d i) s).length_le)
    (fun i s _ h => (@keep_sublist (A i) (d i) s).subset h)
  exact hs.congr fun i => @pack_eq (A i) (d i) (z i)

abbrev Rules.ConstrainedForest.disjointScan := packCost
pt_derive FG.packing4
end ConstrainedForest.PT
