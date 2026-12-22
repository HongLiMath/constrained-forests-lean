import ClientCharge
/-! Charge a family of blocks to any collection containing at least one supporting source per block. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

def parentPrice {n : Nat} (o : Rise n) := o.parent.p
def clientBit (r : Branch I.n) :=
  !H.spread d M L a j o && (decide (r=o.parent) || decide (r=H.lead d M L a j o))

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
include t h hi

variable {E : List (Rise I.n)}
omit h hi in
theorem cover_clients (hd : E.Nodup) (hp : ∀ o ∈ E, ∃ r ∈ R, o ∈ H.clients d M L a j S r) :
    rs E parentPrice ≤ rs R (fun r => rs (H.clients d M L a j S r) parentPrice) := by
  let p := fun o : Rise I.n => fun r : Branch I.n =>
    ind (H.clientBit d M L a j o r)*parentPrice o
  have hm : InSet (H.posts d M L a j S) E := by
    intro o ho
    obtain ⟨_,_,he⟩ := hp o ho
    exact (client_iff.mp he).1
  have hn (o : Rise I.n) (ho : o ∈ H.posts d M L a j S) (r : Branch I.n) :
      0 ≤ p o r := Rat.mul_nonneg (ind_nonneg _) (Rat.le_of_lt (t.ord_pos (post_ord ho)))
  have he : rs E parentPrice ≤ rs E (fun o => rs R (p o)) := by
    apply rs_mono
    intro o ho
    obtain ⟨r,hr,hv⟩ := hp _ ho
    have hx := rs_ge (f:=p o) (fun r _ => hn o (hm _ ho) r) hr
    have ht : H.clientBit d M L a j o r=true := (List.mem_filter.mp hv).2
    unfold p at hx
    rwa [ht,show ind true=1 by rfl,Rat.one_mul] at hx
  apply Rat.le_trans he
  apply Rat.le_trans (rs_included hd hm (f:=fun o => rs R (p o))
    (fun o ho => rs_nonneg fun r _ => hn _ ho r))
  rw [rs_swap]
  apply rs_mono
  intro r _
  rw [clients,rs_filter]
  exact Rat.le_refl

theorem regional_client (hj : j ∈ levels) (hr : r ∈ H.regionList L a) :
    (1-tauAt j)*rs (H.clients d M L a j S r) parentPrice ≤ 2*H.sourceJ d M L a r := by
  obtain ⟨hu,hs⟩ := proper_region.mp hr
  apply t.client_charge h hi hj r (t.prepared.source_price_nn hu)
  · exact fun _ ho => Rat.le_of_lt (t.ord_pos (post_ord (client_iff.mp ho).1))
  intro o ho e he hx
  rw [sourcePrice,hs,if_neg (by decide)]
  exact Rat.le_trans (t.crossing_floor (client_iff.mp ho).1 hu he hx) (e.ticket_ge H d)

end Sampled
end ConstrainedForest.Instance.TrailSystem
