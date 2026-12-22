import PTShopping
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! Prefix sums and the locations reached by a sequence of edge traversals. -/
section
variable {α β : Type}
def offsets (w : α → Rat) (t : Rat) (xs : List α) :=
  List.ofFn fun j : Fin xs.length => (t + rs (xs.take j.val) w,xs.get j)

theorem offsets_cons (w : α → Rat) (t : Rat) (a : α) (xs : List α) :
    offsets w t (a::xs) = (t,a)::offsets w (t+w a) xs := by
  unfold offsets
  rw [List.ofFn_succ]
  simp [rs_cons,Rat.add_assoc]

pt_derive offsets

theorem layAt (g : Rat → Leg α → List β) (t : Rat) (xs : List (Leg α)) :
    (offsets Leg.len t xs).flatMap (fun p => g p.1 p.2) = lay g t xs := by
  induction xs generalizing t with
  | nil => rfl
  | cons a xs ih => rw [offsets_cons,List.flatMap_cons,ih,lay]

theorem marksAt (t : Rat) (m : Law α) :
    (offsets Outcome.prob t m).map (fun p => p.1+p.2.prob) = Law.marks t m := by
  induction m generalizing t with
  | nil => rfl
  | cons a m ih => rw [offsets_cons,List.map_cons,ih,Law.marks]

theorem drawAt (z : α) (u t : Rat) (m : Law α) :
    ((offsets Outcome.prob t m).find? (fun p => decide (u < p.1+p.2.prob))).elim z
      (fun p => p.2.val) = Law.draw z u t m := by
  induction m generalizing t with
  | nil => rfl
  | cons a m ih =>
    rw [offsets_cons,List.find?_cons,Law.draw]
    by_cases h : u < t+a.prob <;> simp [h,ih]

def Form.scan (f : α → β → α) (a : α) (xs : List β) :=
  List.ofFn fun j : Fin xs.length => ((xs.take j.val).foldl f a,xs.get j)
theorem scan_cons (f : α → β → α) (a : α) (x : β) (xs : List β) :
    Form.scan f a (x::xs) = (a,x)::Form.scan f (f a x) xs := by
  unfold Form.scan
  rw [List.ofFn_succ]
  rfl
end

theorem markEdges (I : Instance) (K : I.Cut) (a : Off.Node I.n) (xs : List (Fin I.m)) :
    (Form.scan (I.stepTo K) a xs).flatMap (fun z =>
      I.singleLeg z.1 (I.stepTo K z.1 z.2) (I.paid K z.2)) = I.readMarks K a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => rw [scan_cons,List.flatMap_cons,ih,Instance.readMarks]

pt_via lay using layAt
pt_via Law.marks using marksAt
pt_via Law.draw using drawAt
pt_via Instance.readMarks using markEdges
end ConstrainedForest.PT
