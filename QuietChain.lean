import QuietTrace
/-! A missed regional step with a small restricted load remains quiet along the entire original chain. -/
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

theorem quiet_chain (hf : H.TrailBound d) (hq : q ∈ H.ordList L a)
    (ho : o ∈ ascent (H.sourceBook L a) q) (hp : 0 < H.regionWeight d M L a j q S o)
    (hm : ¬H.WitnessAt d M L a S (H.localBuys d M L a S) q o.parent.top)
    (hd : loadOn (H.regionDirect d M true o.parent) (H.splitLabel d M L a S q) ≤ betaAt j)
    (hb : IsBlock H.P L B) (hs : sub o.child B) (hu : sub B o.parent.top) :
    H.Quiet d (H.splitLabel d M L a S q) o.child B := by
  obtain ⟨hg,_,ht⟩ := t.region_pos h ho hp
  induction hk : card B using Nat.strongRecOn generalizing B with
  | ind n ih =>
    by_cases hn : o.child=B
    · subst B;exact quiet_start
    obtain ⟨r,hr,rfl,A,ha,hA,hl⟩ := t.next_hidden hq ho hg hb hs hu hn
    have hr' := (hidden_iff.mp hr).1
    have hv := sub_trans ((t.prepared.history.member _ hr').2.1.below A ha) hu
    have hw := ih (card A) (hk ▸ hl) (B:=A) (.inr ⟨_,hr',ha⟩) hA hv rfl
    apply t.quiet_extend h hm hr hu ha _ hw
    refine mark_iff.mpr ⟨hq,sub_trans (ascent_iff.mp ho).2.2 hA,?_,local_silent hm hu⟩
    exact (show ∀ z x y b d : Rat, z ≤ x+y → x < b → y ≤ b → 0 < b →
      16384*b ≤ d → z ≤ d by intros;grind)
      _ _ _ _ _ (t.quiet_trace h hf hq ho hv hw) (le_lt (t.trace_le h _ _) ht) hd
      (beta_pos j) (target_tiny j)

theorem quiet_top (hf : H.TrailBound d) (hq : q ∈ H.ordList L a)
    (ho : o ∈ ascent (H.sourceBook L a) q) (hp : 0 < H.regionWeight d M L a j q S o)
    (hm : ¬H.WitnessAt d M L a S (H.localBuys d M L a S) q o.parent.top)
    (hd : loadOn (H.regionDirect d M true o.parent) (H.splitLabel d M L a S q) ≤ betaAt j) :
    H.Quiet d (H.splitLabel d M L a S q) o.child o.parent.top :=
  t.quiet_chain h hf hq ho hp hm hd (t.prior_block (ascent_iff.mp ho).1)
    (t.joined.step_sub (List.mem_filter.mp ho).1) (sub_refl _)
#print axioms quiet_top

end Sampled
end ConstrainedForest.Instance.TrailSystem
