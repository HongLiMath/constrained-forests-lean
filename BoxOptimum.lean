import PivotPrice
/-! The tabulated optimum beats any comparison list after at most as many rounds as points. -/
set_option autoImplicit false
namespace ConstrainedForest.Rect
variable {α : Type} (P : List α) (x y : α → Nat) (c w : α → Rat)

variable {P x y c w} {a p : α} {S T : List α} {k n i j : Nat}

variable {R : List Box} {W : Window} {B : Box} {F : Table α}

theorem optimal [DecidableEq α] (hc : ∀ p ∈ P, 0 ≤ c p) (hw : W ∈ windows P x n)
    (hs : Feasible P x y R W S) (hk : (P.filter (live x W)).length ≤ k) :
    Feasible P x y R W (pull (table P x y c R n k) W) ∧
    rs (pull (table P x y c R n k) W) c ≤ rs S c := by
  induction k generalizing W S with
  | zero =>
    have he : S=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro p hp
      have ht := List.length_pos_of_mem (List.mem_filter.mpr (hs.1 _ hp))
      omega
    subst S
    exact ⟨hs,Rat.le_refl⟩
  | succ k ih =>
    rw [cell hw]
    by_cases hem : S=[]
    · subst S; exact win List.mem_cons_self hs c
    obtain ⟨p,hp⟩ := argmin_exists (w:=fun a => (y a:Rat)) (List.exists_mem_of_ne_nil S hem)
    obtain ⟨hm,hy⟩ := argmin_spec hp
    obtain ⟨ha,hv⟩ := hs.1 _ hm
    obtain ⟨hl,hr,h1,h2⟩ := children hw ha hv
    have hg := of_decide_eq_true hv
    obtain ⟨hL,hcL⟩ := ih hl (hs.trim (Nat.le_refl _) (Nat.le_of_lt hg.2)) (by omega)
    obtain ⟨hR,hcR⟩ := ih hr (hs.trim (by exact Nat.le_trans hg.1 (Nat.le_succ _)) (Nat.le_refl _))
      (by omega)
    have ht := hs.pivot hm (fun _ hu => Rat.natCast_le_natCast.mp (hy _ hu)) hL hR
    refine upper (List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨p,List.mem_filter.mpr ⟨ha,hv⟩,rfl⟩)) ht ?_
    rw [joinAt,rs_cons,rs_append]
    have he : ∀ l r a b t : Rat, l ≤ a → r ≤ b → t+(l+r) ≤ t+(a+b) := by intros;grind
    exact Rat.le_trans (he _ _ _ _ _ hcL hcR)
      (split_charge (fun u hu => hc u (hs.1 u hu).1) hm x W)

#print axioms optimal
end ConstrainedForest.Rect
