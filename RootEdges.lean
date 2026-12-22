import FixedTree
/-! Root edges with two nonzero sides, and the complementary price. All remaining root edges are deletable. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

variable {m m' : BlendLaw I} {S' : Choice I}

def rootFlag (q : Branch I.n) := H.atRoot d M L a j q S && H.twin d M L a S H.P q
def visible := (H.ordList L a).filter (H.rootFlag d M L a j S)
def topPrice := rs (H.visible d M L a j S) Branch.p
def escapeCost := H.Wzero L a-H.topPrice d M L a j S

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
include t

omit t in
theorem visible_iff : q ∈ H.visible d M L a j S ↔ q ∈ H.ordList L a ∧
    H.augTrace d M L a S q H.P < betaAt j ∧ H.twin d M L a S H.P q=true := by
  simp [visible,rootFlag,atRoot]

theorem visible_bright (j : Nat) :
    H.Bright d M L a j S H.P (H.visible d M L a j S) := by
  refine ⟨.inl rfl,?_⟩
  intro q hq
  obtain ⟨hr,hs,ht⟩ := visible_iff.mp hq
  exact ⟨hr,(t.joined.member _ (ordinary_iff.mp hr).1).1,hs,ht⟩

theorem visible_simple (j : Nat) : (H.visible d M L a j S).Nodup := t.ord_distinct.filter _

theorem escape_nn (j : Nat) : 0 ≤ H.escapeCost d M L a j S := by
  have hx := rs_included (t.visible_simple j) (fun _ hq => (visible_iff.mp hq).1)
    (f:=Branch.p) (fun _ hq => Rat.le_of_lt (t.ord_pos hq))
  rw [ordinary_sum] at hx
  exact (show ∀ x y : Rat, x≤y → 0≤y-x by intros;grind) _ _ hx

theorem root_flag (hq : q ∈ H.ordList L a) (j : Nat) :
    ind (H.atRoot d M L a j q S) ≤ ind (H.rootFlag d M L a j S q) +
      H.freeFlag d M L a q S := by
  cases ht : H.twin d M L a S H.P q with
  | true =>
    simp only [rootFlag,ht,Bool.and_true]
    exact (show ∀ x y : Rat, 0≤y → x≤x+y by intros;grind) _ _ (ind_nonneg _)
  | false =>
    have he : ∃ b, I.f (wing H.P (H.splitLabel d M L a S q) b)=false := by
      apply Classical.byContradiction
      intro hn
      have hw : H.twin d M L a S H.P q=true := twin_iff.mpr fun b =>
        by cases hh : I.f (wing H.P (H.splitLabel d M L a S q) b) with
           | false => exact False.elim (hn ⟨b,hh⟩)
           | true => rfl
      exact Bool.noConfusion (ht.symm.trans hw)
    obtain ⟨b,hb⟩ := he
    have hf := (free_iff.mp (t.free_side hq (t.joined.member _ (ordinary_iff.mp hq).1).1
      (sub_refl _) hb (emptyPort_root t.tree.support _))).2
    simp only [rootFlag,ht,freeFlag,hf,Bool.and_false,Bool.not_false,ind_false,ind_true,Rat.zero_add]
    exact ind_le _

include h in
theorem stop_hidden (ho : o ∈ H.posts d M L a j S) (hq : q ∈ H.stops d M L a j S o) :
    q ∉ H.visible d M L a j S := by
  intro hv
  have hr := (post_iff.mp ho).1
  have hs := stop_rise hr hq
  have ha := (stops_iff.mp hq).1
  have hh := t.large_end h ha hs (t.redirect_large h ha hs (stops_iff.mp hq).2.2.1)
  exact Rat.not_lt.mpr (Rat.le_trans hh (t.aug_mono h (t.joined.member _
    (rises_iff.mp hr).1).1)) (visible_iff.mp hv).2.1

end Sampled
end ConstrainedForest.Instance.TrailSystem
