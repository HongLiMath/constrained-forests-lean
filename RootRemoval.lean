import VisiblePairs
/-! Deleting all visible edges leaves no required cut that keeps the two terminal witnesses together. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

open Trades

def remnant := Restore.remaining (H.sampleTree d M L a S)
  ((H.visible d M L a j S).map (repEdge M S))

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

open Sampled
variable {f r' : Branch I.n} {j' : Key I} {G : Graph I.Vertex}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.inkRows d M)) (hn : ConvexRecovery N)
include t h hi ht

omit h hi ht in
theorem visible_set (j : Nat) :
    Subfamily (H.ordList L a) (H.visible d M L a j S) :=
  ⟨t.visible_simple j,fun _ hq => (visible_iff.mp hq).1⟩

theorem remnant_demands (j : Nat) :
    ∃ x ∈ verts H.P, ∃ z ∈ verts H.P,
      ∀ X, Stable (H.remnant d M L a j S) X → X x=X z → H.need X=false := by
  obtain ⟨x,hx,z,hz,hv⟩ := t.root_witnesses h hi j
  refine ⟨x,hx,z,hz,?_⟩
  intro X hs he
  have hw : Stable [(x,z)] X := by
    intro e hm
    rw [List.mem_singleton.mp hm]
    exact he
  apply Exchange.simultaneous (D:=(H.visible d M L a j S).map (repEdge M S))
    t.tree H.need_local (stable_closed _) _ hw
  · intro i hi hn
    exact Classical.byContradiction fun hm => hn (hs _ (List.mem_filter.mpr ⟨hi,by simp [hm]⟩))
  rintro e hm
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
  refine ⟨H.splitLabel d M L a S q,t.tree.fundamental (t.rep_mem (visible_iff.mp hq).1),
    .inr ⟨x,hx,z,hz,straddles_eq.mp (hv q hq),fun _ hz => hz _ List.mem_cons_self,?_⟩⟩
  intro i hm _
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  refine ⟨H.splitLabel d M L a S r,t.tree.fundamental (t.rep_mem (visible_iff.mp hr).1),
    fun _ => ⟨?_,t.visible_mix h hi ht hq hr hx hz (hv _ hq) (hv _ hr)⟩⟩
  intro e he
  rw [List.mem_singleton.mp he]
  have hu : H.splitLabel d M L a S q x ≠ H.splitLabel d M L a S q z := straddles_eq.mp (hv _ hq)
  have hw : H.splitLabel d M L a S r x ≠ H.splitLabel d M L a S r z := straddles_eq.mp (hv _ hr)
  exact (show ∀ a b c d : Bool, a≠b → c≠d → (a != c)=(b != d) by decide) _ _ _ _ hu hw

omit h hi ht in
theorem remnant_inside (j : Nat) :
    Supported (verts H.P) (H.remnant d M L a j S) :=
  t.tree.support.mono (fun _ hi => (List.mem_filter.mp hi).1)

omit h hi ht in
theorem remnant_bill (hd : Nonneg H.P d) (hf : H.TrailBound d) (j : Nat) :
    rs (H.remnant d M L a j S) (H.roadFee d) ≤ H.escapeCost d M L a j S + H.treeExtra d L a S := by
  have hh := t.visible_set j
  have hs := Restore.delete_split (t.edge_simple hh) (t.tree_nn hd)
  have hv := rs_mono fun _ he => (t.face_on hh.incl he).2
  rw [t.face_sum hh.incl] at hv
  have hu := Rat.le_trans hs (t.tree_bound hf)
  rw [t.ticket_identity] at hu
  apply Rat.le_trans (rs_mono (fun _ _ => H.cheap_road _ _))
  exact (show ∀ x a b c d : Rat, x+a≤c+d → b≤a → x≤c-b+d by intros;grind) _ _ _ _ _ hu hv

end Sampled
end ConstrainedForest.Instance.TrailSystem
