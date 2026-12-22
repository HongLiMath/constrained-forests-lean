import TreeDirection
/-! Deleting a degree-two to degree-two edge and inserting a chord
at a different degree-two vertex creates at least one new leaf, net.
The second endpoint of the chord may be an endpoint of the deleted edge. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
variable {α : Type} [DecidableEq α] {V : List α} {T : Graph α}
    {e f : Edge α} {v u x : α}
theorem point_sum (hd : V.Nodup) (hx : x ∈ V) :
    rs V (fun i => ind (decide (i=x))) = 1 := by
  rw [rs_single hd hx (fun i _ hi => by simp [hi])]
  simp

theorem count_hit (hd : V.Nodup) (he : e.1 ∈ V ∧ e.2 ∈ V) (hne : e.1 ≠ e.2) :
    rs V (fun i => ind (hit i e)) = 2 := by
  have hh : ∀ i ∈ V, ind (hit i e) =
      ind (decide (i=e.1)) + ind (decide (i=e.2)) := by
    intro i _
    by_cases h1 : i=e.1
    · simp [hit,h1,hne]
    · simp [hit,h1]
  rw [rs_congr hh,rs_add,point_sum hd he.1,point_sum hd he.2]
  decide +kernel

def exchange (T : Graph α) (e f : Edge α) := f::T.erase e
theorem exchange_degree (he : e ∈ T) (f : Edge α) (x : α) :
    (degree (exchange T e f) x:Rat) + ind (hit x e) =
      (degree T x:Rat) + ind (hit x f) := by
  rw [← degree_sum,← degree_sum,exchange,rs_cons,Off.perm_rs (List.perm_cons_erase he),rs_cons]
  grind

theorem exchange_leaf (he : e ∈ T)
    (hv : degree T f.1 = 2) (hn : hit f.1 e = false)
    (hd : ∀ x, hit x e = true → degree T x = 2) (x : α) :
    ind (leaf T x) + ind (hit x e) ≤
      ind (leaf (exchange T e f) x) + ind (decide (x=f.2)) := by
  have ht := exchange_degree he f x
  cases hx : hit x e with
  | true =>
    have hw := hd x hx
    have hh : x ≠ f.1 := by intro he'; rw [he'] at hx; exact Bool.noConfusion (hn.symm.trans hx)
    by_cases hu : x=f.2
    · rw [show leaf T x = false by simp [leaf,hw],ind_false,Rat.zero_add,ind_true,
        decide_eq_true hu,ind_true]
      exact (show ∀ a : Rat, 0 ≤ a → 1 ≤ a+1 by intros; grind) _ (ind_nonneg _)
    · have hu' : degree (exchange T e f) x = 1 := by
        rw [hw,hx,show hit x f = false by simp [hit,hh,hu],ind_true,ind_false] at ht
        exact rat_card_eq (m:=1) (by simp only [Rat.natCast_ofNat] at ht ⊢; grind)
      simp [leaf,hw,hu',hu,Rat.le_refl]
  | false =>
    by_cases hu : x=f.2
    · rw [hu,decide_eq_true rfl,ind_true,ind_false,Rat.add_zero]
      exact Rat.le_trans (ind_le _) ((show ∀ a : Rat, 0 ≤ a → 1 ≤ a+1 by intros; grind)
        _ (ind_nonneg _))
    by_cases hh : x=f.1
    · rw [ind_false,Rat.add_zero,decide_eq_false hu,ind_false,Rat.add_zero,hh]
      rw [show leaf T f.1 = false by simp [leaf,hv]]
      exact ind_nonneg _
    rw [hx,show hit x f = false by simp [hit,hu,hh],ind_false,Rat.add_zero,Rat.add_zero] at ht
    simp [leaf,rat_card_eq ht,hu,Rat.le_refl]

theorem Tree.gain (t : Tree V T) (he : e ∈ T) (hu : f.2 ∈ V)
    (hv : degree T f.1 = 2) (hn : hit f.1 e = false)
    (hd : ∀ x, hit x e = true → degree T x = 2) :
    leaves V T < leaves V (exchange T e f) := by
  have ht := rs_mono (xs:=V) (fun i _ => exchange_leaf he hv hn hd i)
  rw [rs_add,rs_add,count_hit t.unique (t.support _ he) (t.nonloop he),
    point_sum t.unique hu,rs_ind,rs_ind] at ht
  apply Nat.lt_of_not_ge
  intro hh
  have he := Rat.natCast_le_natCast.mpr hh
  unfold leaves at he
  grind
end ConstrainedForest.FG
