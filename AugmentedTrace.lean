import SourceCuts
/-! The augmented trace starts at zero and each parent contributes exactly its local cut. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t h

theorem aug_origin (hq : q ∈ H.ordList L a) :
    H.augTrace d M L a S q q.top=0 := by
  rw [augTrace,t.origin hq,t.record_origin h hq,Rat.add_zero]

theorem aug_step (hq : q ∈ H.ordList L a) (hr : r ∈ H.sourceBook L a)
    (ha : A ∈ r.kids) (hs : sub q.top A) :
    let X := H.splitLabel d M L a S q
    H.augTrace d M L a S q r.top =
      H.augTrace d M L a S q A + (H.sourceCut d M r X+H.regCharge d M L a X r) := by
  have he := split_inside (H:=H) (d:=d) (M:=M) (t.prepared.plan.legal hr).2.1 ha
    (fun _ hb hn => t.plain_off_path hq hr ha hs hb hn)
  dsimp only
  rw [augTrace,augTrace,plainTrace,plainTrace,he,t.record_increment h hq hr ha hs]
  exact (show ∀ x y z u v : Rat, x+y-z+(u+v)=x-z+u+(y+v) by intros;grind) _ _ _ _ _

theorem trace_le (A : I.Cut) (q : Branch I.n) :
    H.plainTrace d M L a S q A ≤ H.augTrace d M L a S q A :=
  (show ∀ a b : Rat, 0 ≤ b → a ≤ a+b by intros;grind) _ _
    (branch_nn A (t.prepared.table_nonnegative h _))

theorem aug_mono (hs : sub A B) :
    H.augTrace d M L a S q A ≤ H.augTrace d M L a S q B :=
  price_add (trace_mono h hs) (branch_mono hs (t.prepared.table_nonnegative h _))

theorem aug_nn (hq : q ∈ H.ordList L a) (hs : sub q.top A) :
    0 ≤ H.augTrace d M L a S q A :=
  Rat.le_trans (t.trace_nn h hq hs) (t.trace_le h A q)

theorem reg_le (hq : q ∈ H.ordList L a) (hs : sub q.top A) :
    H.recordedCut d M L a A (H.splitLabel d M L a S q) ≤ H.augTrace d M L a S q A :=
  (show ∀ a b : Rat, 0 ≤ a → b ≤ a+b by intros;grind) _ _ (t.trace_nn h hq hs)
#print axioms aug_step
#print axioms aug_origin

end Sampled
end ConstrainedForest.Instance.TrailSystem
