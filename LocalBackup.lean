import PrivateSplits
/-! Agreement away from an ordinary edge only needs the backups internal to the block under consideration. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t h

open Prepared
variable {G : Graph I.Vertex}

omit t h in
theorem missed_at_iff :
    ¬H.WitnessAt d M L a S G q A ↔
      ∀ i ∈ G, A i.1=true → A i.2=true →
        H.splitLabel d M L a S q i.1=H.splitLabel d M L a S q i.2 := by
  simp [WitnessAt,straddles]

omit h in
theorem sharp_nonrep (hq : q ∈ H.ordList L a)
    (he : i ∈ H.sharpTree d M L a S) (hn : i ≠ repEdge M S q)
    (hm : i ∈ H.allBackups d M L a →
      H.splitLabel d M L a S q i.1=H.splitLabel d M L a S q i.2) :
    H.splitLabel d M L a S q i.1=H.splitLabel d M L a S q i.2 := by
  rcases List.mem_append.mp he with ht|ht
  · exact t.tip_stable hq (sub_refl _) _ ht
  obtain ⟨r,hr,ht⟩ := List.mem_flatMap.mp ht
  rcases List.mem_append.mp ht with hu|hu
  · unfold sharpLocal at hu
    split at hu
    next ha => exact (t.tree.fundamental (t.rep_mem hq)).others _ (frame_has (t.prepared.present hr ha) hu _ _) hn
    next ha => exact hm (List.mem_flatMap.mpr
      ⟨_,hidden_iff.mpr ⟨hr,Bool.eq_false_iff.mpr ha⟩,hu⟩)
  obtain ⟨B,hb,he⟩ := List.mem_flatMap.mp hu
  obtain ⟨hs,hl,_⟩ := t.prepared.history.member _ hr
  exact t.tip_stable hq (sub_trans (hl.below _ hb) hs) i he

theorem flat_inside (hq : q ∈ H.ordList L a)
    (hm : ¬H.WitnessAt d M L a S (H.allBackups d M L a) q D)
    (ha : IsBlock H.P L A) (hs : sub A D) (hn : ¬sub q.top A) :
    Constant (verts A) (H.splitLabel d M L a S q) := by
  have hl := t.sharp_joined h
  apply (hl.within ha).connected
  intro i hi
  obtain ⟨hx,hy⟩ := (hl.within ha).support _ hi
  have hu := mem_verts.mp hx
  have hv := mem_verts.mp hy
  apply t.sharp_nonrep hq (hl.under ha i hi)
  · intro he
    subst i
    exact hn (hl.block_owner ha (t.original_ord hq).1 (t.rep_owner hq) hu hv)
  exact fun he => missed_at_iff.mp hm _ he (hs _ hu) (hs _ hv)
#print axioms flat_inside

end Sampled
end ConstrainedForest.Instance.TrailSystem
