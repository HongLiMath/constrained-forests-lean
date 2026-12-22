import FinalBook
/-! Each child position of a nonparticipant can fund only one exceptional top. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

def slotPrice (v : Branch I.n) (A : I.Cut) (r : Branch I.n) :=
  if !a v.top && decide (r.top=A) then v.p else 0
def parentCredit := rs L fun v => rs v.kids fun A => slotPrice a v A q

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

theorem slotPrice_nn (hc : H.Coarse d L) (hv : v ∈ L) (a : I.Cut → Bool) (q : Branch I.n)
    (A : I.Cut) : 0 ≤ slotPrice a v A q := by
  rw [slotPrice]
  split
  · exact Rat.le_of_lt (hc.member _ hv).2.2.pos
  · exact Rat.le_refl

theorem parentCredit_nn (hc : H.Coarse d L) (a : I.Cut → Bool) (q : Branch I.n) :
    0 ≤ parentCredit L a q :=
  rs_nonneg fun _ hv => rs_nonneg fun _ _ => slotPrice_nn hc hv a q _

theorem parentCredit_ge (hc : H.Coarse d L) (hq : q ∈ L) (hv : v ∈ L)
    (ha : a v.top=false) (he : q.top ∈ v.kids) : q.p ≤ parentCredit L a q := by
  apply Rat.le_trans (hc.price_below hq hv ((hc.member _ hv).2.1.below _ he))
  apply Rat.le_trans _ (rs_ge (f:=fun u => rs u.kids (fun A => slotPrice a u A q))
    (fun _ hu => rs_nonneg fun _ _ => slotPrice_nn hc hu a q _) hv)
  have hh := rs_ge (f:=fun A => slotPrice a v A q) (fun _ _ => slotPrice_nn hc hv a q _) he
  simpa [slotPrice,ha] using hh

theorem child_credit (hc : H.Coarse d L) (hv : v ∈ L) (a : I.Cut → Bool) (A : I.Cut) :
    rs L (slotPrice a v A) ≤ if a v.top then 0 else v.p := by
  by_cases hx : ∃ q ∈ L, q.top=A
  · obtain ⟨q,hq,rfl⟩ := hx
    rw [rs_single hc.unique hq]
    · cases he : a v.top <;> simp [slotPrice,he,Rat.le_refl]
    · intro r hr hn
      have hh : r.top ≠ q.top := fun he => hn (hc.top_inj hq hr he)
      simp [slotPrice,hh]
  · have he : ∀ q ∈ L, slotPrice a v A q=0 :=
      fun q hq => by simp [slotPrice,show q.top ≠ A from fun ht => hx ⟨q,hq,ht⟩]
    rw [rs_eq_zero he]
    split
    · exact Rat.le_refl
    · exact Rat.le_of_lt (hc.member _ hv).2.2.pos

theorem parentCredit_sum (hc : H.Coarse d L) (a : I.Cut → Bool) :
    rs L (parentCredit L a) ≤ waitingSum L a := by
  unfold parentCredit
  rw [rs_swap L L (fun q v => rs v.kids (fun A => slotPrice a v A q))]
  apply rs_mono
  intro v hv
  rw [rs_swap L v.kids (fun q A => slotPrice a v A q)]
  apply Rat.le_trans (rs_mono (g:=fun _ => if a v.top then 0 else v.p)
    (fun A _ => child_credit hc hv a A))
  rw [rs_const,waiting]
  split
  · rw [Rat.mul_zero];exact Rat.le_refl
  · exact Rat.le_refl
end ConstrainedForest.Instance.TrailSystem
