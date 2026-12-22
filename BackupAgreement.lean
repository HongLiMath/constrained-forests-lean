import SecondTree
/-! A split missed by the backups is unchanged on the restored tree, including all terminal labels. -/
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
include t

open Prepared
variable {G : Graph I.Vertex}

omit t in
theorem avoids_graph : G.all (fun e => !straddles X e)=true ↔ Stable G X := by
  simp [List.all_eq_true,Stable,straddles]

theorem sharp_bridge (hq : q ∈ H.ordList L a)
    (hm : Stable (H.allBackups d M L a) (H.splitLabel d M L a S q)) :
    FG.Bridge (H.sharpTree d M L a S) (repEdge M S q) (H.splitLabel d M L a S q) := by
  have he := t.tree.fundamental (t.rep_mem hq)
  refine ⟨t.sharp_mem hq,he.crosses,?_⟩
  intro i hi hn
  rcases List.mem_append.mp hi with ht|ht
  · exact t.tip_stable hq (sub_refl _) _ ht
  obtain ⟨r,hr,ht⟩ := List.mem_flatMap.mp ht
  rcases List.mem_append.mp ht with hu|hu
  · unfold sharpLocal at hu
    split at hu
    next ha => exact he.others _ (frame_has (t.prepared.present hr ha) hu _ _) hn
    next ha => exact hm i (List.mem_flatMap.mpr
      ⟨_,hidden_iff.mpr ⟨hr,Bool.eq_false_iff.mpr ha⟩,hu⟩)
  obtain ⟨B,hb,he⟩ := List.mem_flatMap.mp hu
  obtain ⟨hs,hl,_⟩ := t.prepared.history.member _ hr
  exact t.tip_stable hq (sub_trans (hl.below _ hb) hs) i he

include h
theorem sharp_agree (hq : q ∈ H.ordList L a)
    (hm : Stable (H.allBackups d M L a) (H.splitLabel d M L a S q)) (hx : H.P x=true) :
    H.splitLabel d M L a S q x=shore (verts H.P) (H.sharpTree d M L a S) (repEdge M S q) x := by
  have ht := t.second_tree h
  have hp := (t.sharp_bridge hq hm).agree (ht.fundamental (t.sharp_mem hq)) ht.connected
    (ht.support _ (t.sharp_mem hq)).1 (mem_verts.mpr hx)
  have he : H.splitLabel d M L a S q (repEdge M S q).1=true :=
    shore_first t.tree (t.rep_mem hq)
  rw [he,shore_first ht (t.sharp_mem hq)] at hp
  exact (show ∀ a b : Bool, (true ≠ a ↔ true ≠ b) → a=b by decide) _ _ hp

theorem sharp_flat (hq : q ∈ H.ordList L a)
    (hm : Stable (H.allBackups d M L a) (H.splitLabel d M L a S q))
    (ha : IsBlock H.P L A) (hn : ¬sub q.top A) : Constant (verts A) (H.splitLabel d M L a S q) := by
  have hl := t.sharp_joined h
  apply (t.sharp_bridge hq hm).constant_off (hl.under ha) (hl.within ha).connected
  intro he
  obtain ⟨hu,hv⟩ := (hl.within ha).support _ he
  exact hn (hl.block_owner ha (t.original_ord hq).1 (t.rep_owner hq) (mem_verts.mp hu) (mem_verts.mp hv))
#print axioms sharp_agree

end Sampled
end ConstrainedForest.Instance.TrailSystem
