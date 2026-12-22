import PTVia
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
open BSet
variable (I : Instance)

theorem buildScan (C : Blocks (Fin I.n)) (xs : List (Fin I.m)) :
    xs.foldr (fun e r => r.join (I.left e) (I.right e)) C = I.build C xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons,ih,Instance.build]

theorem bestScan (F : I.Forest) (t : Nat → Option I.Forest) (k : Nat) :
    (List.range (k+1)).foldl (fun r j => I.better r (t j)) F = I.best F t k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ,List.foldl_append,ih,Instance.best]; rfl

theorem pruneScan (xs : List (Fin I.m)) (F : I.Edges) :
    xs.foldl (fun S e => if I.test (I.eraseEdge S e) then I.eraseEdge S e else S) F =
    I.prune xs F := by
  induction xs generalizing F with
  | nil => rfl
  | cons e xs ih => rw [List.foldl_cons,ih,Instance.prune]

theorem rewindScan (f : I.Need) (p : Proper f) (J : I.Edges) (qs : I.History) (X : I.Edges) :
    qs.foldr (I.undo f p J) X = I.rewind f p J qs X := by
  induction qs with
  | nil => rfl
  | cons q qs ih => rw [List.foldr_cons,ih,Instance.rewind]

theorem sweepScan (y : I.Point) (cut : I.PinCut) (A : I.Cut) (xs : List I.Vertex) (S : I.Cut) :
    xs.foldl (I.tightExtension y cut A) S = I.sweep y cut A xs S := by
  induction xs generalizing S with
  | nil => rfl
  | cons q xs ih => rw [List.foldl_cons,ih,Instance.sweep]

theorem shrinkScan (y : I.Point) (t : Rat) (cut : I.PinCut) (k : Nat) (U : I.Cut) :
    (List.replicate k true).foldl (fun a _ => (I.improve y t cut a).getD a) U =
    I.shrinkLoop y t cut k U := by
  induction k generalizing U with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.foldl_cons,ih,Instance.shrinkLoop]
    cases e : I.improve y t cut U with
    | some a => rfl
    | none =>
      change I.shrinkLoop y t cut k U = U
      rw [← ih U]
      clear ih
      induction k with
      | zero => rfl
      | succ j hj => rw [List.replicate_succ,List.foldl_cons,e]; exact hj

theorem pathsScan (M : I.Edges) (c : I.Point) (a : I.Vertex) (k : Nat) :
    (List.range k).foldl (fun t _ => tab fun b =>
        I.pick c (fun F => (I.components F).cell a b) (I.extensions M t b))
      (fun _ : I.Vertex => (nil : I.Edges)) = I.paths M c a k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ,List.foldl_append,ih,Instance.paths]; rfl

theorem pathsToScan (M : I.Edges) (c : I.Point) (a : I.Vertex) (xs : List I.Vertex) :
    xs.foldr (fun u z => cup (I.route M c a u) z) nil = I.pathsTo M c a xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.foldr_cons,ih,Instance.pathsTo]
end ConstrainedForest.PT
