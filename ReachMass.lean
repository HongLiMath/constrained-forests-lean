import SiblingCut
/-! Exact formulas for the capacity entering a particular child from outside its merger. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {m : Branch I.n → Law (Draw I)} {G : FG.Graph I.Cut}
    {b : Law (List (Link I))} {xs es : List (Link I)} {x : Draw I}
    {p w z : Rat} {D : Branch I.n → Book I.n}

theorem bar_spend (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (B : I.Cut) :
    H.spend d M (fun e => ind (e.across B)) = H.bar d M B := by
  rw [← H.market_cut,← H.spend_eval]
  rfl

theorem reach_identity (hl : q.Legal) (ha : A ∈ q.kids) :
    2*H.reachMass d M q A+H.bar d M (unite (without q.kids A)) =
      H.bar d M q.top+H.bar d M A := by
  rw [←bar_spend,←bar_spend,←bar_spend,reachMass,spend,spend,spend,spend,
    ←rs_smul,←rs_add,←rs_add]
  apply rs_congr
  intro e _
  have he := congrArg (e.rate H * ·) (sibling_identity hl ha e)
  simp only [Rat.mul_add] at he
  rw [←Rat.mul_assoc _ 2,Rat.mul_comm _ 2,Rat.mul_assoc] at he
  exact he

theorem reach_debit (hl : q.Legal) (ha : A ∈ q.kids) :
    H.localSpend d M q (fun e => ind (e.across A))+H.reachMass d M q A =
      H.bar d M A := by
  rw [←bar_spend,reachMass,spend,spend,localSpend,localList,rs_filter,←rs_add]
  apply rs_congr
  intro e _
  have he := congrArg (e.rate H * ·) (crossing_identity hl ha e)
  dsimp only at he
  rw [Rat.mul_add,←Rat.mul_assoc,Rat.mul_comm (e.rate H),Rat.mul_assoc] at he
  exact he

theorem Placed.reach_bound (h : H.Placed d y) (hm : H.Ready M)
    (hl : q.Legal) (hp : sub q.top H.P) (ha : A ∈ q.kids) :
    2*H.reachMass d M q A+2 ≤ H.bar d M q.top+H.bar d M A := by
  rw [←reach_identity hl ha]
  apply price_add Rat.le_refl
  obtain ⟨B,hb,hn⟩ := hl.other hl.many ha
  obtain ⟨x,hx⟩ := hl.live _ hb
  exact h.bar_lower hm (unite_sub fun _ he =>
    sub_trans (hl.below _ (mem_without.mp he).1) hp)
    ⟨x,sub_unite (mem_without.mpr ⟨hb,hn⟩) x hx⟩
end ConstrainedForest.Instance.TrailSystem
