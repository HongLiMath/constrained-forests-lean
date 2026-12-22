import BuyHit
/-! Each child pays at most one ordinary price times the probability cap, plus its scaled share of the premium. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

def childBudget := if sourceFlag L a q.top then buyCap*q.p+buyScale*H.sourceJ d M L a q else 0

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t h

omit h in
theorem ord_pos (hq : q ∈ H.ordList L a) : 0 < q.p :=
  (t.prepared.history.member _ (t.prepared.active (ordinary_iff.mp hq).1
    (ordinary_iff.mp hq).2).1).2.2.pos

theorem buy_ticket (ho : o ∈ rises (H.sourceBook L a)) :
    (H.buyLaw d M L a S o).mean (fun l => rs l (Link.ticket H d)) ≤
      H.childBudget d M L a o.parent := by
  have hr := (rises_iff.mp ho).1
  unfold buyLaw childBudget
  cases hb : sourceFlag L a o.parent.top with
  | false => simp [Rat.le_refl]
  | true =>
    simp only [↓reduceIte]
    have hg := t.prepared
    have hq : o.parent ∈ H.ordList L a := ordinary_iff.mpr ⟨hr,hb⟩
    have hp := PrefixLaw.price (p:=H.aimBit d M L a S o) (V:=H.targets d M L a S o)
      (h.buy_rates o.parent) buy_cap_pos (Rat.le_of_lt (t.ord_pos hq))
      (hg.source_price_nn hr)
    have he : rs (H.localList d M o.parent)
        (fun e => H.buyRate e*H.sourcePrice d L a o.parent e)=buyScale*H.sourceJ d M L a o.parent := by
      rw [sourceJ,localSpend,←rs_smul]
      exact rs_congr fun _ _ => Rat.mul_assoc _ _ _
    rw [he] at hp
    refine Rat.le_trans ?_ hp
    apply (PrefixLaw.valid (h.buy_rates _) buy_cap_pos buy_cap_lt).mono
    intro i hi'
    apply rs_mono
    intro e he'
    have hm : e ∈ H.localList d M o.parent := by
      rcases PrefixLaw.support (h.buy_rates _) buy_cap_pos ⟨i,hi',rfl⟩ with hem|⟨f,hf,hem⟩
      · rw [hem] at he'
        contradiction
      rw [hem,List.mem_singleton] at he'
      exact he'.symm ▸ hf
    rw [hg.ticket_split hr hm,sourceFace,if_pos hb]
    exact Rat.le_refl

end Sampled
end ConstrainedForest.Instance.TrailSystem
