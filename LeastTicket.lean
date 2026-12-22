import ExceptionParents
/-! Minimum crossing ticket, charged to the source's excess and the capacity lower bound. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

def leastTicket (r : Branch I.n) (U : I.Cut) :=
  (argmin (Link.ticket H d) ((H.localList d M r).filter (fun e => e.across U))).getD (.access M.root)
def tipLink (b : Bool) := H.leastTicket d M o.parent (H.tip d M L a j S o b)
def tipBuy := [H.tipLink d M L a j S o true,H.tipLink d M L a j S o false]
def exceptionBuys := (H.exceptionList d M L a j S).flatMap (H.tipBuy d M L a j S)
def exceptionGraph := (H.exceptionBuys d M L a j S).map (graphEnd (ends M))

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
include t h

omit t h in
theorem cheapest_spec (hp : 0 < H.sourceCut d M r U) :
    let e := H.leastTicket d M r U
    e ∈ H.localList d M r ∧ e.across U=true ∧
    ∀ l ∈ H.localList d M r, l.across U=true → e.ticket H d ≤ l.ticket H d := by
  obtain ⟨e,he,hx⟩ := exists_link hp
  obtain ⟨u,hu⟩ := argmin_exists (w:=Link.ticket H d)
    (xs:=(H.localList d M r).filter (fun i => i.across U)) ⟨e,List.mem_filter.mpr ⟨he,hx⟩⟩
  obtain ⟨hm,hc⟩ := argmin_spec hu
  simp only [leastTicket,hu,Option.getD_some]
  exact ⟨(List.mem_filter.mp hm).1,(List.mem_filter.mp hm).2,fun i hi hg =>
    hc i (List.mem_filter.mpr ⟨hi,hg⟩)⟩

theorem cheapest_bill (hr : r ∈ H.ordList L a) (hp : 0 < α) (he : α ≤ H.sourceCut d M r U) :
    α*((H.leastTicket d M r U).ticket H d-r.p) ≤ H.sourceJ d M L a r := by
  let e := H.leastTicket d M r U
  let w := H.sourcePrice d L a r
  obtain ⟨hv,_,hc⟩ := cheapest_spec (lt_le hp he)
  have hx (i) (hi : i ∈ H.localList d M r) : i.ticket H d=r.p+w i := by
    rw [t.prepared.ticket_split (ordinary_iff.mp hr).1 hi,sourceFace,if_pos (ordinary_iff.mp hr).2]
  have hn := t.prepared.source_price_nn (ordinary_iff.mp hr).1
  rw [hx e hv,show ∀ x y : Rat, x+y-x=y by intros;grind]
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right he (hn _ hv))
  rw [sourceCut_sum,←rs_mul]
  unfold sourceJ localSpend
  apply rs_mono
  intro i hi
  rw [Rat.mul_assoc]
  apply Rat.mul_le_mul_of_nonneg_left _ (h.placed.local_rate_nn h.ready r i hi)
  cases hh : i.across U with
  | false => rw [show ind false=0 by rfl,Rat.zero_mul];exact hn _ hi
  | true =>
    have hz := hc _ hi hh
    rw [hx e hv,hx _ hi] at hz
    rw [show ind true=1 by rfl,Rat.one_mul]
    exact (show ∀ a b c : Rat, c+a ≤ c+b → a ≤ b by intros;grind) _ _ _ hz

end Sampled
end ConstrainedForest.Instance.TrailSystem
