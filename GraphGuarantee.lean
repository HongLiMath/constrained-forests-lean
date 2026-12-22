import ApproximationTheorem
/-!
# Theorem 1 in terms of walks on an undirected graph

This formulation accepts vertex and edge counts, two endpoint arrays, a
price array and a Boolean value oracle. No certificates accompany the
graph. Feasibility means that every connected component has requirement
zero. A selected edge lies on a cycle exactly when its endpoints remain
connected after deleting that edge. This test includes loops and parallel
edges. The final theorem chooses one forest for all tariffs.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace ConstrainedForest
open PT

namespace WalkModel
variable {n m : Nat} (left right : Fin m → Fin n) (F : Fin m → Bool)

/-- Reachability by a finite sequence of selected undirected edges. -/
inductive Reach (a : Fin n) : Fin n → Prop where
  | stay : Reach a a
  | forward (e : Fin m) : F e = true → Reach a (left e) → Reach a (right e)
  | backward (e : Fin m) : F e = true → Reach a (right e) → Reach a (left e)

noncomputable def component (a b : Fin n) : Bool := by
  classical
  exact decide (Reach left right F a b)

def covers (f : (Fin n → Bool) → Bool) :=
  ∀ a, f (component left right F a) = false

def forest :=
  ∀ e, F e = true →
    ¬ Reach left right (fun i => F i && !(i == e)) (left e) (right e)

def price (c : Fin m → Rat) :=
  ((List.finRange m).map (fun e => if F e then c e else 0)).sum

theorem member (a b : Fin n) :
    component left right F a b = true ↔ Reach left right F a b := by
  classical
  simp only [component,decide_eq_true_eq]

variable (I : Instance)

theorem reach_iff (G : I.Edges) (a b : I.Vertex) :
    I.Links G a b ↔ Reach I.left I.right G a b := by
  rw [I.links_iff]
  constructor
  · intro h
    have hs : I.misses G (component I.left I.right G a) := by
      intro e he
      apply Bool.eq_iff_iff.mpr
      rw [member,member]
      exact ⟨.forward e he,.backward e he⟩
    exact (member _ _ _ _ _).mp ((h _ hs).symm.trans ((member _ _ _ _ _).mpr .stay))
  · intro h S hs
    induction h with
    | stay => rfl
    | forward e he _ ih => exact ih.trans (hs e he)
    | backward e he _ ih => exact ih.trans (hs e he).symm

theorem covers_iff (G : I.Edges) :
    I.feasible G ↔ covers I.left I.right G I.f := by
  have hc : (I.components G).cell = component I.left I.right G := by
    funext a b
    apply Bool.eq_iff_iff.mpr
    rw [member]
    exact reach_iff I G a b
  rw [I.feasible_components,hc]
  rfl

theorem forest_iff (G : I.Edges) :
    I.acyclic G ↔ forest I.left I.right G := by
  constructor
  · intro h e he hr
    obtain ⟨S,hc,only⟩ := h e he
    apply hc
    apply (I.links_iff (I.eraseEdge G e) _ _).mp ((reach_iff I _ _ _).mpr hr) S
    intro i hi
    have hi' : G i=true ∧ i≠e := by simpa [Instance.eraseEdge] using hi
    exact Classical.byContradiction (fun hne => hi'.2 (only i hi'.1 hne))
  · intro h e he
    have hh : ¬ I.Links (I.eraseEdge G e) (I.left e) (I.right e) :=
      fun h' => h e he ((reach_iff I _ _ _).mp h')
    rw [I.links_iff] at hh
    obtain ⟨S,hs⟩ := Classical.not_forall.mp hh
    have hm : I.misses (I.eraseEdge G e) S :=
      Classical.byContradiction (fun hx => hs (fun h' => False.elim (hx h')))
    refine ⟨S,fun h' => hs (fun _ => h'),?_⟩
    intro i hi hcross
    apply Classical.byContradiction
    intro hne
    exact hcross (hm i (by simp [Instance.eraseEdge,hi,hne]))

end WalkModel

namespace PT
private theorem scan_result {d e : Nat} {x : Word} {b : Nat}
    {u v : Bill} {step next : Word → Bill} (hu : u.out=v.out)
    (hf : ∀ w, (step w).out=(next w).out) (j : Nat) :
    (Bill.scan d x b u step j).out = (Bill.scan e x b v next j).out := by
  induction j with
  | zero => simp only [Bill.scan,Bill.keep,Bill.make,hu]
  | succ j ih =>
    simp only [Bill.scan,Bill.plus,Bill.keep,Bill.make,ih,hf]

/-- The pricing of each instruction has no effect on the result,
including the choice of branches and the state of bounded loops. -/
theorem Program.same_output (p : Program) (d e : Nat) (ω : Oracle) (x : Word) :
    (p.run d ω x).out = (p.run e ω x).out := by
  induction p generalizing x with
  | input | lit => rfl
  | comp p q a b => simp only [run,Bill.plus,a,b]
  | left p a | right p a | unary _ p a | query p a =>
    simp only [run,Bill.map,Bill.make,a]
  | pair p q a b | binary _ p q a b =>
    simp only [run,Bill.join,Bill.make,a,b]
  | branch p q r a b c =>
    simp only [run,Bill.plus,a]
    split
    · exact b _
    · exact c _
  | tab p q a b =>
    simp only [run,Bill.bundle,Bill.make,a]
    apply congrArg pack
    apply List.ext_getElem
    · simp [a]
    intro i hi hj
    simp only [List.getElem_map,List.getElem_ofFn,Bill.row,Bill.plus,b]
  | loop p q r t a b c f =>
    simp only [run,Bill.repeatBounded,Bill.plus,a,b]
    exact scan_result (c x) f _
end PT

open WalkModel
variable {A : PT.Library.Algorithms}
    (correct : PT.Library.Correct A) (efficient : PT.Library.Efficient A)
    (bg : Near.BenczurGoemans) {π : Planar.Drawing}
    (arrange : Planar.Arrangement π) (glue : Planar.OneSum π)
    (kpr : Planar.KPR π) (color : Rect.Asinowski)
include correct efficient bg arrange glue kpr color

/-- The bound for every finite undirected graph with nonnegative rational
edge costs and any proper Boolean requirement oracle. Failure means that
some component of the input graph has nonzero requirement. The output on
success is a tag and the incidence vector of a single forest. -/
theorem graphGuarantee :
    ∃ p : Program, PolynomialTime p ∧
    ∀ (n m : Nat) (left right : Fin m → Fin n) (c : Fin m → Rat)
      (f : (Fin n → Bool) → Bool),
      (∀ e, 0 ≤ c e) → f (fun _ => true) = false →
      (∀ S, f (fun v => !(S v)) = f S) →
      (∀ S T, (∀ v, S v = true → T v = false) →
        f S = false → f T = false → f (fun v => S v || T v) = false) →
      let ω : Oracle := fun bits => f (fun v => bits[v.val]?.getD false)
      let x := Word.node (pack (List.replicate n .nil))
        (.node (endpointArray left) (.node (endpointArray right) (arr .frac (List.ofFn c))))
      (∀ d, (p.run d ω x).out = .node (.flag false) .nil ↔
        ¬ covers left right (fun _ => true) f) ∧
      (covers left right (fun _ => true) f →
        ∃ F : Fin m → Bool,
          (∀ d, (p.run d ω x).out = .node (.flag true) (arr .flag (List.ofFn F))) ∧
          covers left right F f ∧ forest left right F ∧
          ∀ G, covers left right G f →
            price F c ≤ (2-(1/2:Rat)^(10^39:Nat))*price G c) := by
  obtain ⟨_,_,p,hp⟩ := theorem1 correct efficient bg arrange glue kpr color
  obtain ⟨_,_,h⟩ := hp 0
  refine ⟨p,p.time,?_⟩
  intro n m left right c f hn hf hs hu
  let I : Instance := ⟨n,m,left,right,c,hn,f,hf,hs,hu⟩
  have eq : (∃ G, I.feasible G) ↔ covers left right (fun _ => true) f :=
    I.feasible_iff_full.trans (covers_iff I _)
  constructor
  · intro d
    rw [p.same_output d 0,← eq]
    exact (h I).2.1
  · intro hG
    obtain ⟨F,out,hc,ht,hw⟩ := (h I).2.2 (eq.mpr hG)
    refine ⟨F.edges,?_,(covers_iff I _).mp hc,(forest_iff I _).mp ht,?_⟩
    · intro d
      rw [p.same_output d 0]
      exact out
    · intro G hg
      exact hw G ((covers_iff I _).mpr hg)

#check @ConstrainedForest.graphGuarantee
#print axioms ConstrainedForest.graphGuarantee
end ConstrainedForest
