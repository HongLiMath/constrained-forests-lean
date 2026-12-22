import TrailCuts
/-! From unit copies in a covering LP to fractional capacities. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet Planar Kruskal
section Rates
variable {n : Nat} {P Q : Mask n} {z t : Links n} {k : Rat}
abbrev linkCost (d : Table n) (z : Links n) := bill d z
abbrev loadOn (z : Links n) (X : Mask n) := boundary z X

theorem legal.scale (h : legal P z) (hk : 0 ≤ k) : legal P (inflate k z) := by
  intro a ha
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hx,hy,hz⟩ := h _ he
  exact ⟨hx,hy,Rat.mul_nonneg hk hz⟩
theorem legal.add (h : legal P z) (ht : legal P t) : legal P (z ++ t) :=
  fun _ he => (List.mem_append.mp he).elim (h _) (ht _)
theorem legal.widen (h : legal P z) (hs : sub P Q) : legal Q z := by
  intro e he
  obtain ⟨hx,hy,hz⟩ := h e he
  exact ⟨hs _ hx,hs _ hy,hz⟩
theorem legal.load (h : legal P z) (X : Mask n) : 0 ≤ loadOn z X :=
  rs_nonneg (fun _ he => Rat.mul_nonneg (ind_nonneg _) (h _ he).2.2)
theorem legal.cost (h : legal P z) {d : Table n}
    (hd : ∀ a b, P a = true → P b = true → 0 ≤ d a b) : 0 ≤ bill d z :=
  rs_nonneg (fun _ he => Rat.mul_nonneg (h _ he).2.2 (hd _ _ (h _ he).1 (h _ he).2.1))
theorem legal.agree (h : legal P z) {X Y : Mask n}
    (hx : ∀ i, P i = true → X i = Y i) : loadOn z X = loadOn z Y := by
  apply rs_congr
  intro e he
  rw [hx _ (h _ he).1,hx _ (h _ he).2.1]
theorem load_add (z t : Links n) (X : Mask n) :
    loadOn (z ++ t) X = loadOn z X + loadOn t X := rs_append _ _ _
theorem bill_add (z t : Links n) (d : Table n) :
    bill d (z ++ t) = bill d z + bill d t := rs_append _ _ _
theorem load_scale (k : Rat) (z : Links n) (X : Mask n) :
    loadOn (inflate k z) X = k*loadOn z X := by
  rw [loadOn,loadOn,boundary,boundary,inflate,rs_map,← rs_smul]
  apply rs_congr
  intro e _
  simp only [Leg.scaled,← Rat.mul_assoc,Rat.mul_comm k (ind _)]
theorem bill_scale (k : Rat) (z : Links n) (d : Table n) :
    bill d (inflate k z) = k*bill d z := by
  rw [bill,bill,inflate,rs_map,← rs_smul]
  apply rs_congr
  intro e _
  exact Rat.mul_assoc _ _ _

end Rates
namespace Instance.TrailSystem
variable {I : Instance} (M : Engine I) (P : I.Cut) (G : Lines I)
    (d : Table I.n) (xs : List I.Cut)
def Engine.buy := inflate I.copySize (M.solve.table P d Pin.site G xs)
def Engine.need (X : I.Cut) := I.copySize * Trace.value P Pin.site G M.solve.cut X
structure Engine.Paid (G' : Lines I) : Prop where
  valid : legal P (M.buy P G d xs)
  cover : ∀ X ∈ xs, M.need P G X ≤ loadOn (M.buy P G d xs) X
  cost : linkCost d (M.buy P G d xs) ≤ 1000000*networkCost I G'
variable {M P G d xs} {G' : Lines I}
theorem Engine.pay (ht : M.solve.Certificate P d Pin.site G xs G') :
    M.Paid P G d xs G' := by
  have hk := Rat.le_of_lt I.copy_pos
  refine ⟨ht.supported.scale hk,?_,?_⟩
  · intro X hx
    rw [buy,load_scale]
    exact Rat.mul_le_mul_of_nonneg_left (ht.cover X hx) hk
  · rw [buy,linkCost,bill_scale,networkCost,← Rat.mul_assoc,Rat.mul_comm 1000000,Rat.mul_assoc]
    exact Rat.mul_le_mul_of_nonneg_left ht.cost hk
theorem site_inj (a b : I.Vertex) (he : Pin.site (I:=I) a = Pin.site b) : a=b := Pin.site.inj he
end Instance.TrailSystem
end ConstrainedForest
