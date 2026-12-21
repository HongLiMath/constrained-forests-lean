import Interface
/-! The two ordered transitions of a green trail are an entrance
in its first half and an exit in its second half. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal
theorem directions (s x y : Rat) :
    ind (!decide (s < x) && decide (s < y)) + ind (decide (s < x) && !decide (s < y)) =
      ind (over x y s) ∧
    ind (!decide (s < x) && decide (s < y)) - ind (decide (s < x) && !decide (s < y)) =
      below y s - below x s := by
  unfold over below
  cases decide (s < x) <;> cases decide (s < y) <;> decide +kernel

theorem filtered_one {α : Type} {xs : List α} {f : α → Bool}
    (h : rs xs (fun x => ind (f x)) = 1) : ∃ x, xs.filter f = [x] := by
  rw [rs_ind] at h
  have hh : (xs.filter f).length = 1 := by
    have le : (xs.filter f).length ≤ 1 := Rat.natCast_le_natCast.mp
      (by rw [h,Rat.natCast_ofNat]; exact Rat.le_refl)
    have ge : 1 ≤ (xs.filter f).length := Rat.natCast_le_natCast.mp
      (by rw [h,Rat.natCast_ofNat]; exact Rat.le_refl)
    omega
  cases he : xs.filter f with
  | nil => rw [he] at hh; contradiction
  | cons a as =>
    rw [he,List.length_cons] at hh
    have ha : as = [] := List.length_eq_zero_iff.mp (by omega)
    subst as; exact ⟨a,rfl⟩

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)

def entrance (j : Key I) (q : Tile I) :=
  !decide (H.cutoff d j < q.h₁ H.P d) && decide (H.cutoff d j < q.h₂ H.P d)
def leaving (j : Key I) (q : Tile I) :=
  decide (H.cutoff d j < q.h₁ H.P d) && !decide (H.cutoff d j < q.h₂ H.P d)
def ins (j : Key I) (p : Trail I) := (H.tiles d p).filter (H.entrance d j)
def outs (j : Key I) (p : Trail I) := (H.tiles d p).filter (H.leaving d j)

variable {H d} {p : Trail I} {q : Tile I} {j : Key I} {y : I.Point}

namespace Placed
variable (h : H.Placed d y)
include h
theorem green_flow (hp : p ∈ H.G) (hj : j ∈ H.groups d) (hg : H.green d j p = true) :
    (∃ q, H.ins d j p = [q]) ∧ (∃ q, H.outs d j p = [q]) := by
  obtain ⟨_,ho,hn⟩ := green_iff.mp hg
  have hc := (own_iff.mp ho).1
  have ht := lt_lt (h.cutoff_regular hj).hi (band_range (h.sigma_pos hj)).2
  let A := fun q => ind (H.entrance d j q)
  let B := fun q => ind (H.leaving d j q)
  have h1 : rs (H.tiles d p) A + rs (H.tiles d p) B = 2 := by
    rw [← rs_add,← hn]
    apply rs_congr
    intro q _
    rw [own_cross ho ht]
    exact (directions _ _ _).1
  have h2 : rs (H.tiles d p) A - rs (H.tiles d p) B = 0 := by
    have he : rs (H.tiles d p) (fun q => A q - B q) =
        rs (H.tiles d p) (fun q => q.jump H.P d (fun _ z => below z (H.cutoff d j))) :=
      rs_congr (fun _ _ => (directions _ _ _).2)
    rw [rs_sub,h.jump_terminal hp hc] at he
    exact he.trans ((show ∀ z : Rat, z-z=0 by intros; grind) _)
  have hs : ∀ a b : Rat, a+b=2 → a-b=0 → a=1 ∧ b=1 := by intros; grind
  obtain ⟨ha,hb⟩ := hs _ _ h1 h2
  exact ⟨filtered_one ha,filtered_one hb⟩

theorem no_back (hp : p ∈ H.G) (hj : j ∈ H.groups d) (hg : H.green d j p = true)
    (hq : q ∈ H.tiles d p) : H.backwards d p (H.cutoff d j) q = false := by
  obtain ⟨_,ho,hn⟩ := green_iff.mp hg
  have hz := h.cutoff_regular hj
  have he := h.own_parity hp hj ho (Rat.le_of_lt hz.lo) hz.hi
  change H.countAt d j p = _ at he
  rw [hn,backCount,← rs_ind] at he
  have hh := rs_ge (xs:=H.tiles d p) (f:=fun r => ind (H.backwards d p (H.cutoff d j) r))
    (fun _ _ => ind_nonneg _) hq
  cases ht : H.backwards d p (H.cutoff d j) q with
  | false => rfl
  | true =>
    dsimp only at hh
    rw [ht,ind_true] at hh
    exact False.elim ((show ∀ z : Rat, 2=2+2*z → 1 ≤ z → False by intros; grind) _ he hh)

theorem entrance_side (hp : p ∈ H.G) (hj : j ∈ H.groups d) (hg : H.green d j p = true)
    (hq : q ∈ H.ins d j p) :
    H.breaksTile d j p q = true ∧ q.last ≤ H.pathCost p/2 := by
  obtain ⟨hm,he⟩ := List.mem_filter.mp hq
  have hh := h.no_back hp hj hg hm
  have ht := lt_lt (h.cutoff_regular hj).hi (band_range (h.sigma_pos hj)).2
  rw [breaksTile,own_cross (green_iff.mp hg).2.1 ht]
  unfold entrance at he
  unfold backwards wrong at hh
  unfold over
  cases h1 : decide (H.cutoff d j < q.h₁ H.P d) <;>
    cases h2 : decide (H.cutoff d j < q.h₂ H.P d) <;> simp [h1,h2] at he hh ⊢
  exact hh

theorem leaving_side (hp : p ∈ H.G) (hj : j ∈ H.groups d) (hg : H.green d j p = true)
    (hq : q ∈ H.outs d j p) :
    H.breaksTile d j p q = true ∧ H.pathCost p/2 ≤ q.first := by
  obtain ⟨hm,he⟩ := List.mem_filter.mp hq
  have hh := h.no_back hp hj hg hm
  have ht := lt_lt (h.cutoff_regular hj).hi (band_range (h.sigma_pos hj)).2
  rw [breaksTile,own_cross (green_iff.mp hg).2.1 ht]
  refine ⟨?_,(h.positioned hp hm).side.resolve_left ?_⟩
  · unfold leaving at he
    unfold over
    cases h1 : decide (H.cutoff d j < q.h₁ H.P d) <;>
      cases h2 : decide (H.cutoff d j < q.h₂ H.P d) <;> simp [h1,h2] at he ⊢
  · intro hl
    rw [backwards,wrong,if_pos hl] at hh
    exact Bool.noConfusion (he.symm.trans hh)
end Placed
end Instance.TrailSystem
end ConstrainedForest
