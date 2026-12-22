import DirectVector
/-! Any newly crossing link in a quiet block must be long and belong to the current source. -/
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
variable {w : Hop I.n} {y' x' z' : I.Vertex} {l' j' : Key I}
variable {E : Leg I.Vertex} {Z₀ : ConstrainedForest.Links I.n}

omit h in
theorem new_owner (hq : q ∈ H.ordList L a) (ho : o ∈ ascent (H.sourceBook L a) q)
    (hs : sub B o.parent.top) (ht : hitInside B (H.splitLabel d M L a S q) e.src e.dst=true)
    (hn : hitInside o.child (H.splitLabel d M L a S q) e.src e.dst≠true) :
    e.localAt o.parent=true ∧ e.across (H.splitLabel d M L a S q)=true := by
  obtain ⟨hv,ha,hc⟩ := ascent_iff.mp ho
  obtain ⟨hx,hy,he⟩ := hitInside_iff.mp ht
  have hp := hitInside_iff.mpr ⟨up_sub hs _ hx,up_sub hs _ hy,he⟩
  have hu := child_hit (t.joined.member _ hv).2.1 ha
    (fun _ hb hd => t.plain_off_path hq hv ha hc hb hd) e.src e.dst
  rw [hp,Bool.eq_false_iff.mpr hn,ind_false,ind_true,Rat.zero_add] at hu
  apply (Bool.and_eq_true _ _).mp
  exact (show ∀ b : Bool, (b≠false) → b=true by decide) _ fun h0 => by
    unfold Link.localAt Link.across at h0
    rw [h0,ind_false] at hu
    exact (by decide +kernel : (1:Rat)≠0) hu

theorem new_long (hf : H.TrailBound d) (hq : q ∈ H.ordList L a)
    (ho : o ∈ ascent (H.sourceBook L a) q)
    (hs : sub B o.parent.top) (hy : H.Quiet d (H.splitLabel d M L a S q) o.child B)
    (he : e ∈ H.inventory d M)
    (ht : hitInside B (H.splitLabel d M L a S q) e.src e.dst=true)
    (hn : hitInside o.child (H.splitLabel d M L a S q) e.src e.dst≠true) :
    (e.localAt o.parent && H.longTest d e && e.across (H.splitLabel d M L a S q))=true := by
  obtain ⟨hu,hv⟩ := t.new_owner hq ho hs ht hn
  simp only [hu,hv,Bool.true_and,Bool.and_true,longTest,decide_eq_true_iff]
  apply Rat.not_le.mp
  intro hm
  obtain ⟨hp,hl,_⟩ := t.joined.member _ (ascent_iff.mp ho).1
  have hh := from_inventory hf hp hl (e:=e) (List.mem_filter.mpr ⟨he,hu⟩)
  rw [hh.source,hh.target,hitInside_iff] at ht
  rw [hh.source,hh.target,ne_eq,hitInside_iff] at hn
  rw [Link.price,hh.source,hh.target] at hm
  exact ht.2.2 (quiet_pair h (sub_trans hs hp) hy (x:=(ends M).left e) (z:=(ends M).right e)
    ht.1 ht.2.1 (fun h' => hn ⟨h'.1,h'.2,ht.2.2⟩)
    (Rat.le_trans hh.price (Rat.le_trans (e.length_bound H d) hm)))

end Sampled
end ConstrainedForest.Instance.TrailSystem
