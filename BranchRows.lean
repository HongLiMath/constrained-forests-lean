import BadEdges
/-! Local tests are generated lists of globally valid rows. Both
estimates apply also to legal tied refinements of the initial book. -/
set_option autoImplicit false
namespace ConstrainedForest
open Strata BSet Kruskal

theorem Strata.base_bounds {n : Nat} {P : Planar.Mask n} {u : Table n} {L : Book n}
    (hc : History u P L) :
    rs L Branch.p ≤ base L ∧ rs L Branch.weight ≤ 2*base L := by
  unfold base
  rw [← rs_smul]
  constructor
  · exact rs_mono (fun _ hq => ((hc.member _ hq).2.1.weight_bound
      (Rat.le_of_lt (hc.member _ hq).2.2.pos)).1)
  · exact rs_mono (fun _ hq => ((hc.member _ hq).2.1.weight_bound
      (Rat.le_of_lt (hc.member _ hq).2.2.pos)).2)

theorem branch_charge {p b v s c a : Rat} (hp : 0 < p) (hh : p ≤ b)
    (_hs : 0 ≤ p*s) (hc : p*s ≤ c) (ha : 0 ≤ a)
    (he : v ≤ 63*s + 5*a) : p*v ≤ 63*c + 5*a*b := by
  have := Rat.mul_le_mul_of_nonneg_left he (Rat.le_of_lt hp)
  have := Rat.mul_le_mul_of_nonneg_left hh ha
  grind

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (q : Branch I.n) (L : Book I.n)
def conflictPass := L.flatMap (H.kidRows d M)
def pairPass := q.kids.flatMap fun A => q.kids.flatMap fun C => H.pairCheck d M (duo A C)
def badCharge (q : Branch I.n) := if H.bufferAt d q.p then 0 else q.p * H.trouble d M q
def badTotal := rs L (H.badCharge d M)
variable {H d M q L} {s : I.Site} {A C : I.Cut}

namespace Arena
variable (h : H.Arena d M s) (hc : H.Coarse d L)
include h hc
theorem bad_sum (ht : I.Tested s.y (H.conflictPass d M L)) :
    H.badTotal d M L ≤ 63*rs L (Strata.cost (H.market d M)) + 5*H.overhead s*base L := by
  rw [base,← rs_smul,← rs_smul,← rs_add]
  apply rs_mono
  intro q hq
  obtain ⟨_,hl,hr⟩ := hc.member _ hq
  obtain ⟨hs,_,hk,_⟩ := excess_component hc (h.placed.market_ok h.ready) hq
  have hw := (hl.weight_bound (Rat.le_of_lt hr.pos)).1
  rw [badCharge]
  split
  · exact Rat.add_nonneg (Rat.mul_nonneg (by decide +kernel) (Rat.le_trans hs hk))
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide +kernel) h.overhead_nn)
        (Rat.le_trans (Rat.le_of_lt hr.pos) hw))
  next hb =>
    have hh : I.Tested s.y (H.kidRows d M q) :=
      ht.sub fun _ he => List.mem_flatMap.mpr ⟨q,hq,he⟩
    exact branch_charge hr.pos hw hs hk h.overhead_nn
      (h.bad_links hc hq (Bool.eq_false_iff.mpr hb) hh)

theorem pair_forced (hq : q ∈ L) (hf : H.bufferAt d q.p = false)
    (ht : I.Tested s.y (H.pairPass d M q)) (ha : A ∈ q.kids) (hb : C ∈ q.kids)
    (hn : A ≠ C) (h0 : I.f A = true) (h1 : I.f C = true)
    {z : Rat} (hz : z ≤ 1/5) (hl : H.bar d M A ≤ 2+z) (hr : H.bar d M C ≤ 2+z)
    (he : 22*z+H.overhead s < H.shared d M A C) : I.f (cup A C) = false := by
  obtain ⟨hs,hq',_⟩ := hc.member _ hq
  have small : ∀ a b : Rat, b ≤ 1/5 → a ≤ 2+b → a ≤ 11/5 := by intros; grind
  have hm := h.placed.whole_colors (X:=duo A C) hc hq hf (by
    intro i; unfold duo; split <;> assumption)
  exact h.pair_zero (hq'.disjoint ha hb hn)
    (h.small_bar (sub_trans (hq'.below _ ha) hs) (hq'.live _ ha) (small _ _ hz hl))
    (h.small_bar (sub_trans (hq'.below _ hb) hs) (hq'.live _ hb) (small _ _ hz hr)) hm
    (ht.sub fun _ hk => List.mem_flatMap.mpr ⟨_,ha,List.mem_flatMap.mpr ⟨_,hb,hk⟩⟩)
    h0 h1 hl hr he
end Arena
end Instance.TrailSystem
end ConstrainedForest
