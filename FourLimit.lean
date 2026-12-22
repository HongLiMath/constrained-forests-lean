import ReachLevels
/-! If all types reach a physical pin, an endpoint of its physical link is a cheap four-way center. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Kruskal BSet Planar Strata FG Off Paint
variable {I : Instance} {H : I.TrailSystem} {d : Table I.n} {M : Engine I}
    {L : Book I.n} {a : I.Cut → Bool} {r : Branch I.n} {k j : Key I} {b c : Bool}
    {p : Trail I} {q : Tile I} {i : LineSeg I} {v w : Pin I} {s : I.Site} {y : I.Point}
    {x z u f : I.Vertex} {A B X U V : I.Cut} {D D' : Gates I} {τ t θ : Rat} {l : Nat}

open FourWay
variable {C : Pin I → Types} {γ : Rat} {E : Lines I} {δ : Bool} {Z : Fin 2 → I.Cut}

theorem room_four (hr : 0<r.p) : 2*highEnd r+4*slackSize r≤r.p+rent r := by
  have hh := Rat.mul_le_mul_of_nonneg_right gamma_small (Rat.le_of_lt hr)
  rw [Rat.one_mul] at hh
  have he := fraction_scale 1 1000 (by decide +kernel) r.p
  rw [Rat.one_mul] at he
  exact (show ∀ p g a c : Rat, 0<p → 11000*g*p≤p → 1000*a=p → 1000*c=1005*p →
    2*((1+g)*p)+4*a≤p+c by intros;grind) _ _ _ _ hr hh he
      (fraction_scale 1005 1000 (by decide +kernel) r.p)

namespace HasPorts
variable (m : H.HasPorts D)
include m
theorem too_many (hp : H.PhysicalPin d v) (hr : 0<r.p)
    (ha : ∀ b, depth (D.left b) (v.dist d)-θ ≤ slackSize r)
    (hb : ∀ b, depth (D.right b) (v.dist d)+θ-highEnd r ≤ slackSize r) :
    ∃ g, g ∈ H.forks d r D := by
  obtain ⟨a,ha',h1,_⟩ := nearest (m.left false).1 (v.dist d)
  obtain ⟨b,hb',h2,_⟩ := nearest (m.left true).1 (v.dist d)
  obtain ⟨c,hc',h3,_⟩ := nearest (m.right false).1 (v.dist d)
  obtain ⟨e,he',h4,_⟩ := nearest (m.right true).1 (v.dist d)
  obtain ⟨x,hx,hc⟩ := hp a b c e ((m.left _).2 _ ha') ((m.left _).2 _ hb')
    ((m.right _).2 _ hc') ((m.right _).2 _ he')
  refine ⟨⟨x,a,b,c,e⟩,Sampled.fork_mem.mpr ⟨hx,ha',hb',hc',he',Rat.le_trans hc ?_⟩⟩
  rw [←h1,←h2,←h3,←h4]
  exact Rat.le_trans ((show ∀ a b c d t s z : Rat, a-t≤s → b-t≤s → c+t-z≤s → d+t-z≤s →
    a+b+c+d≤2*z+4*s by intros;grind) _ _ _ _ _ _ _ (ha false) (ha true) (hb false) (hb true))
    (room_four hr)

theorem limited (h : H.Placed d y) (hk : k ∈ H.groups d) (hr : 0<r.p)
    (hn : ∀ g, g ∈ H.forks d r D → False) (b : Bool) (hp : H.PhysicalPin d v) :
    (H.readings d r D k b v).limited := by
  intro ha hb
  have he := Rat.le_of_lt (m.sweep_spec h hk hr b).2.1
  apply (show (∃ g, g ∈ H.forks d r D) → False from fun ⟨g,hg⟩ => hn g hg)
  apply m.too_many (θ:=H.sideDist d k b v) hp hr
  · intro c
    cases c
    · exact Rat.le_trans (of_decide_eq_true ha.1) he
    exact Rat.le_trans (of_decide_eq_true ha.2) he
  intro c
  cases c
  · exact Rat.le_trans (of_decide_eq_true hb.1) he
  exact Rat.le_trans (of_decide_eq_true hb.2) he
end HasPorts
end ConstrainedForest.Instance.TrailSystem
