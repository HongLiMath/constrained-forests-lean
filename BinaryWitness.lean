import RealPurchase
/-! The successful selected link witnesses a genuine crossing inside its clean parent. -/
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

variable {G : Graph I.Vertex} {label : List Bool} {k₀ : Nat}

theorem hit_witness (hq : q ∈ H.binaryHits d M L a S) :
    ∃ B, H.CleanWitness d M L a S (H.binaryGraph d M L a S) q B := by
  obtain ⟨_,o,ho,hm⟩ := hit_iff.mp hq
  obtain ⟨hv,e,he,ht⟩ := marked_iff.mp hm
  obtain ⟨hr,hc,hl,_⟩ := t.target_low h ho hv
  have hl' := t.ord_legal hr
  have hf := t.selected_local h ho he
  have ha : e.localAt o.parent=true := (List.mem_filter.mp hf).2
  have hb : e ∈ H.binaryLinks d M L a S := List.mem_flatMap.mpr ⟨o,ho,he⟩
  obtain ⟨_,_,hx,hy,_⟩ := end_info M hl' ha
  refine ⟨_,t.ord_block hr,hc,hl,graphEnd (ends M) e,List.mem_map.mpr ⟨_,hb,rfl⟩,hx,hy,?_⟩
  rw [link_test hl' ha,←t.target_cross h ho hv hf]
  exact ht

theorem hit_cross (hq : q ∈ H.binaryHits d M L a S) :
    ∃ i ∈ H.binaryGraph d M L a S, straddles (H.splitLabel d M L a S q) i=true := by
  obtain ⟨_,_,_,_,i,hi,_,_,he⟩ := t.hit_witness h hq
  exact ⟨i,hi,he⟩

include hi
theorem hit_classes (ht : I.Tested s.y (H.inkRows d M)) :
    AtMost (verts H.P) (H.sampleTree d M L a S) (H.binaryGraph d M L a S)
      ((H.binaryHits d M L a S).map (repEdge M S)) H.need 2 :=
  t.clean_classes h hi ht (fun _ hq => t.hit_witness h hq)

theorem binary_sale (ht : I.Tested s.y (H.inkRows d M)) (hd : Nonneg H.P d)
    (hf : H.TrailBound d) (hc : H.Compared d C F (H.binaryTrial d M L a S)) :
    rs (H.binaryHits d M L a S) Branch.p ≤
      6*(H.baseGap d L a S C F + rs (H.binaryLinks d M L a S) (Link.ticket H d)) := by
  have hs := t.save_color hd hf hc t.hits_sub (t.purchase_graph h)
    (fun _ he => t.hit_cross h he) (t.hit_classes h hi ht)
  rw [show (3:Rat)*(↑(2:Nat):Rat)=6 by decide +kernel] at hs
  exact Rat.le_trans hs (Rat.mul_le_mul_of_nonneg_left (price_add Rat.le_refl
    (t.purchase_price h hf)) (by decide +kernel))
#print axioms binary_sale

end Sampled
end ConstrainedForest.Instance.TrailSystem
