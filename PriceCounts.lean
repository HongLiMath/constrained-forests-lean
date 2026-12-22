import Census
/-! Distribution of positive node prices, with multiplicity k-1.
This includes discontinuous tests such as charging just the buffers. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open Planar BSet Kruskal
variable {n : Nat} {P : Mask n} {d : Table n} {L : Book n}
    {g : Rat → Rat} {F : Rat → Bool} {t : Rat}

theorem Upper.lift (h : Upper F) (hm : MonoOn g) (hz : g 0 = 0) :
    MonoOn (fun p => ind (F (g p))) := by
  intro x y hx hy
  exact ind_mono (h.2 _ _ (by have := hm _ _ Rat.le_refl hx; rw [hz] at this; exact this) (hm _ _ hx hy))

theorem upper_ge (ht : 0 < t) : Upper (fun p => decide (t ≤ p)) :=
  ⟨by simp [Rat.not_le.mpr ht],fun _ _ _ h e => decide_eq_true (Rat.le_trans (of_decide_eq_true e) h)⟩
theorem upper_gt (ht : 0 < t) : Upper (fun p => decide (t < p)) :=
  ⟨by simp [Rat.not_lt.mpr (Rat.le_of_lt ht)],
    fun _ _ _ h e => decide_eq_true (lt_le (of_decide_eq_true e) h)⟩

variable (hd : Nonneg P d) (hm : MonoOn g) (hz : g 0 = 0)
    (h : History (changeTable g (bott P d)) P L)
include hd hm hz h

theorem upper_census (hf : Upper F) :
    rs L (fun q => (q.k-1)*ind (F q.p)) =
    rs (run P d) (fun q => ind (F (g q.p))) := by
  have h0 : (fun p => ind (F (g p))) 0 = 0 := by simp [hz,hf.1]
  obtain ⟨D,he,hr⟩ := repriced_rank h.live hd (hf.lift hm hz) h0 (by decide : (0:Rat)<1)
  have hu := (ultrametric hd).map hm hz
  have hc := history_rank h hf (D:=D) hu.nn (by
    intro x y hx hy
    rw [he x y hx hy,changeTable]
    cases F (g (bott P d x y)) <;> decide)
  have h1 : ∀ b : Bool, ind (decide (1 ≤ ind b)) = ind b := by
    intro b; cases b <;> decide
  simp only [h1] at hr
  exact (show ∀ a b c : Rat, a=1+b → a=1+c → b=c by intros; grind) _ _ _ hc hr

omit hd hm hz h in
theorem at_price (p t : Rat) :
    ind (decide (p = t)) = ind (decide (t ≤ p)) - ind (decide (t < p)) := by
  by_cases he : p = t
  · subst p; simp [Rat.le_refl,Rat.not_lt.mpr (Rat.le_refl (a:=t))]; grind
  by_cases hl : t ≤ p
  · have ht := Rat.not_le.mp (fun hp => he (Rat.le_antisymm hp hl))
    simp [he,hl,ht]; grind
  · simp [he,hl,show ¬t < p from fun h => hl (Rat.le_of_lt h)]; grind

theorem price_count (ht : 0 < t) :
    rs L (fun q => (q.k-1)*ind (decide (q.p = t))) =
    rs (run P d) (fun q => ind (decide (g q.p = t))) := by
  have hw : ∀ a b c : Rat, a*(b-c)=a*b-a*c := by intros; grind
  simp only [at_price,hw,rs_sub]
  rw [upper_census hd hm hz h (upper_ge ht),upper_census hd hm hz h (upper_gt ht)]

omit hd hm hz h in
theorem lookup_price {xs : List Rat} {x : Rat} (hx : x ∈ xs) (f : Rat → Rat) :
    rs (reps Eq xs) (fun p => ind (decide (x = p))*f p) = f x := by
  obtain ⟨p,hp,rfl⟩ := reps_cover Eq xs hx rfl
  rw [rs_single (reps_nodup Eq xs (fun _ _ => rfl)) hp]
  · simp
  · intro y _ hy; simp [Ne.symm hy]

theorem reprice_sum (f : Rat → Rat) (hf : f 0 = 0) :
    rs L (fun q => q.tax f) = rs (run P d) (fun q => f (g q.p)) := by
  let xs := L.map Branch.p ++ (run P d).map (fun q => g q.p)
  let ys := reps Eq xs
  have hl : rs L (fun q => q.tax f) = rs L (fun q => rs ys
      (fun p => (q.k-1)*ind (decide (q.p = p))*f p)) := by
    apply rs_congr
    intro q hq
    simp only [Rat.mul_assoc,rs_smul]
    exact congrArg ((q.k-1)*·) (lookup_price (xs:=xs)
      (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨q,hq,rfl⟩))) f).symm
  have hr : rs (run P d) (fun q => f (g q.p)) = rs (run P d) (fun q =>
      rs ys (fun p => ind (decide (g q.p = p))*f p)) :=
    rs_congr fun q hq => (lookup_price (xs:=xs)
      (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨q,hq,rfl⟩))) f).symm
  rw [hl,hr,rs_swap L ys (fun q p => (q.k-1)*ind (decide (q.p = p))*f p),
    rs_swap (run P d) ys (fun q p => ind (decide (g q.p = p))*f p)]
  apply rs_congr
  intro p hp
  rw [rs_mul,rs_mul]
  by_cases ht : 0 < p
  · rw [price_count hd hm hz h ht]
  · have hn : 0 ≤ p := by
      rcases List.mem_append.mp (reps_sub Eq _ p hp) with hq | hq
      · obtain ⟨q,hq',rfl⟩ := List.mem_map.mp hq
        exact Rat.le_of_lt (h.member q hq').2.2.pos
      · obtain ⟨q,hq',rfl⟩ := List.mem_map.mp hq
        have he := hm 0 _ Rat.le_refl (fee_nonneg hd q hq')
        rw [hz] at he; exact he
    rw [Rat.le_antisymm (Rat.not_lt.mp ht) hn,hf,Rat.mul_zero,Rat.mul_zero]
end ConstrainedForest.Strata
