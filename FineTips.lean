import FourLimit
/-! Original trail lengths and the distance tests at their oriented terminals. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Kruskal BSet Planar Strata FG Off Paint
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {M : Engine I}
    {L : Book I.n} {a : I.Cut → Bool} {r : Branch I.n} {k j : Key I} {b c : Bool}
    {p : Trail I} {q : Tile I} {i : LineSeg I} {v w : Pin I} {s : I.Site} {y : I.Point}
    {x z u f : I.Vertex} {A B X U V : I.Cut} {D D' : Gates I} {τ t θ : Rat} {l : Nat}

open FourWay
variable {C : Pin I → Types} {γ : Rat} {E : Lines I} {δ : Bool} {Z : Fin 2 → I.Cut}

namespace Placed
variable (h : H.Placed d y)
include h
omit h in
theorem candidate_length (hc : H.candidate d p=true) (he : (Link.path p).price H d=r.p) :
    H.pathCost p ≤ highEnd r := by
  obtain ⟨hp,hb⟩ := of_decide_eq_true hc
  rw [Link.path_price] at he
  have hu := (H.rounded_bound d hp).1
  rw [he] at hu
  exact (show ∀ a p r g : Rat, 0<g → a-p≤g*p → p≤r → a≤(1+g)*r by
    intro a p r g hg ha hr
    have := Rat.mul_le_mul_of_nonneg_left hr (Rat.le_of_lt hg)
    grind) _ _ _ _ gamma_pos hb hu

theorem far_terminal (hp : p ∈ H.G) (hk : k ∈ H.groups d) (hg : H.green d k p=true)
    (hv : label (I:=I) p=some j) (he : (Link.path p).price H d=r.p) (b : Bool) :
    H.sideDist d k b (.site (anchor j (!(H.flipKey d k b j))))≤highEnd r := by
  obtain ⟨ha,_,hwalk⟩ := h.arrow_ends hk hp hg hv b
  have hh := hwalk.loss (H.sideDist d k b)
  have hf : 0≤rs (H.arrows d k b p) (arcLoss (H.sideDist d k b)) :=
    rs_nonneg fun i hi => h.loss_nn hk (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨p,hp,hi⟩))
  rw [hh,h.side_zero ha,arrows,if_pos hg,h.orient_length hp] at hf
  exact Rat.le_trans ((show ∀ a b : Rat, 0≤a-b+0 → b≤a by intros;grind) _ _ hf)
    (candidate_length (own_iff.mp (green_iff.mp hg).2.1).1 he)

theorem read_left (m : H.HasPorts D)
    (hk : k ∈ H.groups d) (hr : 0<r.p) (hx : H.fineSide d k b x=true)
    (ha : D.left c x=true) : (H.readings d r D k b (.site x)).left c=true := by
  apply decide_eq_true
  change depth (D.left c) (d x)-H.sideDist d k b (.site x)≤_
  have hu := depth_le (d x) ha
  rw [h.terminal_metric.diag _ ((m.left c).2 _ ha)] at hu
  rw [h.side_zero hx]
  exact (show ∀ x y : Rat, x≤0 → 0<y → x-0≤y by intros;grind)
    _ _ hu (m.sweep_spec h hk hr b).1

theorem read_right (m : H.HasPorts D)
    (hk : k ∈ H.groups d) (hr : 0<r.p) (hx : H.sideDist d k b (.site x)≤highEnd r)
    (ha : D.right c x=true) : (H.readings d r D k b (.site x)).right c=true := by
  apply decide_eq_true
  change depth (D.right c) (d x)+H.sideDist d k b (.site x)-highEnd r≤_
  have hu := depth_le (d x) ha
  rw [h.terminal_metric.diag _ ((m.right c).2 _ ha)] at hu
  exact (show ∀ x y a b : Rat, x≤0 → 0<y → a≤b → x+a-b≤y by intros;grind)
    _ _ _ _ hu (m.sweep_spec h hk hr b).1 hx
end Placed
end ConstrainedForest.Instance.TrailSystem
