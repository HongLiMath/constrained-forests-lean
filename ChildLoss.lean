import Noncheap
/-! Degree loss is precisely exterior capacity plus twice the
noncheap capacity, summed over the children of a merger. -/
set_option autoImplicit false
namespace ConstrainedForest
open Off Strata Kruskal
theorem rs_restrict {α : Type} {xs : List α} {f : α → Rat} (p : α → Bool)
    (h : Nonnegative xs f) : rs (xs.filter p) f ≤ rs xs f := by
  rw [rs_filter]
  apply rs_mono
  intro i hi
  cases he : p i with
  | false => rw [ind_false,Rat.zero_mul]; exact h _ hi
  | true => rw [ind_true,Rat.one_mul]; exact Rat.le_refl

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (q : Branch I.n) (A : I.Cut)
def Link.across (e : Link I) := up A e.src != up A e.dst
def cheapDegree := rs (H.cheapLocal d M q) (fun e => e.rate H * ind (e.across A))
def childLoss := Strata.degree (H.market d M) A - H.cheapDegree d M q A
def bigLoss := rs (H.book d) (fun r => H.majorPrice d r * rs r.kids (H.childLoss d M r))
theorem price_split :
    rs (H.cheapLocal d M q) (Link.rate H) + H.dearMass d M q =
      Strata.load (H.market d M) q := by
  rw [← local_load,cheapLocal,dearMass,localSpend,rs_filter,← rs_add]
  apply rs_congr
  intro e _
  cases H.cheap d q e <;> simp

variable {q} {e : Link I}
theorem local_incidence (hl : q.Legal) (he : e.localAt q = true) :
    rs q.kids (fun A => ind (e.across A)) = 2 := by
  have hb := (Bool.and_eq_true _ _ |>.mp he).1
  obtain ⟨hx,hy⟩ := (Bool.and_eq_true _ _).mp hb
  unfold Link.localAt at he
  simp only [Link.across,hl.cut,he,hx,hy]
  simp

theorem cheap_sum (hl : q.Legal) :
    rs q.kids (H.cheapDegree d M q) = 2*rs (H.cheapLocal d M q) (Link.rate H) := by
  unfold cheapDegree
  rw [rs_swap q.kids (H.cheapLocal d M q) (fun A e => e.rate H * ind (e.across A)),← rs_smul]
  apply rs_congr
  intro e he
  rw [rs_smul,local_incidence hl (List.mem_filter.mp (List.mem_filter.mp he).1).2,Rat.mul_comm]

theorem kids_loss (hl : q.Legal) :
    rs q.kids (H.childLoss d M q) = Strata.degree (H.market d M) q.top + 2*H.dearMass d M q := by
  have he := load_eq (H.market d M) hl
  unfold income Strata.excess at he
  rw [rs_sub,rs_const,Branch.k] at he
  unfold childLoss
  rw [rs_sub,H.cheap_sum d M hl]
  exact (show ∀ k a b c r t : Rat, 2*a=2*(k-1)+(b-k*2-(c-2)) → r+t=a →
      b-2*r=c+2*t by intros; grind) _ _ _ _ _ _ he (H.price_split d M q)

variable {H d M} {y : I.Point}
namespace Placed
variable (h : H.Placed d y) (hm : H.Ready M)
include h hm
theorem cheap_nn (q : Branch I.n) : Nonnegative (H.cheapLocal d M q) (Link.rate H) :=
  fun i hi => h.local_rate_nn hm q i (List.mem_filter.mp hi).1

theorem loss_positive (q : Branch I.n) (A : I.Cut) : 0 ≤ H.childLoss d M q A := by
  let f := fun e : Link I => e.rate H * ind (e.across A)
  have hn : Nonnegative (H.inventory d M) f :=
    fun _ he => Rat.mul_nonneg (rate_nn h hm he) (ind_nonneg _)
  have ht := rs_restrict (fun e => e.localAt q) hn
  have hu : Nonnegative (H.localList d M q) f := fun _ hi => hn _ (List.mem_filter.mp hi).1
  have he := Rat.le_trans (rs_restrict (H.cheap d q) hu) ht
  rw [childLoss,Strata.degree,← H.spend_eval]
  exact (show ∀ a b : Rat, b ≤ a → 0 ≤ a-b by intros; grind) _ _ he
end Placed
end Instance.TrailSystem
end ConstrainedForest
