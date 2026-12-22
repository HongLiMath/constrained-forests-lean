import AnchorBound
/-! Disjoint leaf sides can consume the exterior capacity of a child only once. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

namespace Arena
variable (h : H.Arena d M s)
include h

variable {δ : Type} {xs : List δ} {f : δ → I.Cut}

theorem disjoint_total (hd : xs.Nodup)
    (he : ∀ i ∈ xs, ∀ j ∈ xs, i≠j → disj (f i) (f j)) :
    rs xs (fun i => H.arrival d M A (f i)) ≤ H.arrival d M A (unite (xs.map f)) := by
  induction xs with
  | nil => exact h.arrival_nn _ _
  | cons i xs ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
    have hs : disj (f i) (unite (xs.map f)) := by
      intro x hx
      apply Bool.eq_false_iff.mpr
      intro hv
      obtain ⟨B,hb,hg⟩ := in_unite.mp hv
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
      exact Bool.noConfusion ((he _ List.mem_cons_self _ (List.mem_cons_of_mem _ hj)
        (fun h => hn (h.symm ▸ hj)) x hx).symm.trans hg)
    have hc : unite ((i::xs).map f)=cup (f i) (unite (xs.map f)) := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp [cup]
    rw [hc,arrival_cup hs,rs_cons]
    exact price_add Rat.le_refl (ih hd fun _ ha _ hb =>
      he _ (List.mem_cons_of_mem _ ha) _ (List.mem_cons_of_mem _ hb))

theorem disjoint_bound (hd : xs.Nodup) (hs : ∀ i ∈ xs, sub (f i) A)
    (he : ∀ i ∈ xs, ∀ j ∈ xs, i≠j → disj (f i) (f j)) :
    rs xs (fun i => H.arrival d M A (f i)) ≤ H.bar d M A := by
  rw [←arrives_all]
  apply Rat.le_trans (h.disjoint_total hd he)
  apply h.arrival_mono
  apply unite_sub
  intro B hb
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb
  exact hs i hi

theorem leaf_sides (hd : xs.Nodup) (hs : ∀ i ∈ xs, sub (f i) A)
    (he : ∀ i ∈ xs, ∀ j ∈ xs, i≠j → disj (f i) (f j))
    (hu : ∀ i ∈ xs, 1 ≤ 2*H.arrival d M A (f i)) :
    (xs.length:Rat) ≤ 2*H.bar d M A := by
  have ht := rs_mono (f:=fun _ => 1) (g:=fun i => 2*H.arrival d M A (f i)) hu
  rw [rs_const,Rat.mul_one,rs_smul] at ht
  exact Rat.le_trans ht (Rat.mul_le_mul_of_nonneg_left (h.disjoint_bound hd hs he)
    (by decide +kernel))

end Arena
end ConstrainedForest.Instance.TrailSystem
