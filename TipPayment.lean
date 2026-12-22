import LeastTicket
/-! Two minimum-price purchases per exceptional block. The excess bill is shared by at most two children. -/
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

open Sampled
variable {f r' : Branch I.n} {j' : Key I} {G : Graph I.Vertex}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.inkRows d M)) (hn : ConvexRecovery N)
include t h hi

theorem tip_link (ho : o ∈ H.posts d M L a j S) (b : Bool) :
    H.tipLink d M L a j S o b ∈ H.localList d M o.parent ∧
      (H.tipLink d M L a j S o b).across (H.tip d M L a j S o b)=true := by
  have he := cheapest_spec (lt_le (eta_pos j) (t.tip_port h hi ho b))
  exact ⟨he.1,he.2.1⟩

theorem tip_cost (ho : o ∈ H.posts d M L a j S) :
    etaAt j*(rs (H.tipBuy d M L a j S o) (Link.ticket H d)-2*parentPrice o) ≤
      2*H.sourceJ d M L a o.parent := by
  rw [tipBuy,rs_cons,rs_cons,rs_nil,Rat.add_zero]
  exact (show ∀ a x y p z : Rat, a*(x-p) ≤ z → a*(y-p) ≤ z →
    a*(x+y-2*p) ≤ 2*z by intros;grind) _ _ _ _ _
    (t.cheapest_bill h (post_ord ho) (eta_pos j) (t.tip_port h hi ho true))
    (t.cheapest_bill h (post_ord ho) (eta_pos j) (t.tip_port h hi ho false))

omit t h hi in
theorem order_j (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (L : Book I.n)
    (a : I.Cut → Bool) : rs (H.ordList L a) (H.sourceJ d M L a)=H.Jordinary d M L a := by
  rw [ordList,rs_filter,Jordinary]
  apply rs_congr
  intro r _
  cases sourceFlag L a r.top <;> simp

omit hi in
theorem child_excess {E : List (Rise I.n)} (hd : E.Nodup)
    (ho : ∀ o ∈ E, o.parent ∈ H.ordList L a ∧ o.child ∈ o.parent.kids) :
    rs E (fun o => H.sourceJ d M L a o.parent) ≤ 2*H.Jex d M := by
  have he := t.pay_children hd (fun _ hr => hr) ho
    (f:=H.sourceJ d M L a) (fun _ hr => t.prepared.region_j_nn h (ordinary_iff.mp hr).1)
  rw [order_j] at he
  exact Rat.le_trans he (Rat.mul_le_mul_of_nonneg_left (t.prepared.sourceJ_ordinary h)
    (by decide +kernel))

theorem tip_excess (j : Nat) :
    etaAt j*(rs (H.exceptionBuys d M L a j S) (Link.ticket H d) -
      2*rs (H.exceptionList d M L a j S) parentPrice) ≤ 4*H.Jex d M := by
  have he := rs_mono (xs:=H.exceptionList d M L a j S)
    fun _ ho => t.tip_cost h hi (List.mem_filter.mp ho).1
  rw [rs_smul,rs_sub,rs_smul,rs_smul] at he
  rw [exceptionBuys,rs_flat]
  have hh := t.child_excess h (t.exceptional_simple j) (fun _ ho =>
    ⟨post_ord (List.mem_filter.mp ho).1,post_kid (List.mem_filter.mp ho).1⟩)
  exact (show ∀ x y z : Rat, x ≤ 2*y → y ≤ 2*z → x ≤ 4*z by intros;grind) _ _ _ he hh

end Sampled
end ConstrainedForest.Instance.TrailSystem
