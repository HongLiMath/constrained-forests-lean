import FreeCuts
/-! When all other sources miss a zero block, its parent representative has a zero fundamental cut. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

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
theorem diffuse_ok : o ∈ H.diffuseOK d M L a j S ↔ o ∈ H.diffuseList d M L a j ∧
    ∀ r ∈ H.sourceBook L a, r≠o.parent → ∀ e ∈ S r, e.across o.child=false := by
  rw [diffuseOK,List.mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro hh r hr hn e he
    apply Bool.eq_false_iff.mpr
    intro hx
    have hv : (H.sourceBook L a).any (fun r => interferes o r (S r))=true := by
      apply List.any_eq_true.mpr
      refine ⟨r,hr,?_⟩
      rw [interferes,if_neg hn,hasEntry]
      exact List.any_eq_true.mpr ⟨_,he,hx⟩
    rw [hv] at hh
    contradiction
  intro hh
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro hx
  obtain ⟨r,hr,he⟩ := List.any_eq_true.mp hx
  unfold interferes at he
  split at he
  · contradiction
  next hn =>
    obtain ⟨e,hm,hx⟩ := List.any_eq_true.mp he
    exact Bool.noConfusion ((hh _ hr hn _ hm).symm.trans hx)

theorem diffuse_free (ho : o ∈ H.diffuseOK d M L a j S) : o.parent ∈ H.freeList d M L a S := by
  obtain ⟨hm,hx⟩ := diffuse_ok.mp ho
  have hp := diffuse_parent hm
  have hu := diffuse_iff.mp hm
  have ha : IsBlock H.P (H.sourceBook L a) o.child := Layout.child_block hu.1
  refine free_iff.mpr ⟨hp,?_⟩
  apply Eq.trans _ (need_off (t.joined.subset_block ha) hu.2.2.1)
  apply H.need_local.agree
  apply t.tree.connected.agree
  intro i hi
  apply Bool.eq_iff_iff.mpr
  rw [splitLabel,t.tree.shore_cross (t.rep_mem hp) hi]
  constructor
  · rintro rfl
    exact t.parent_cross hp (rises_iff.mp hu.1).2
  intro he
  obtain ⟨r,hr,e,hv,hc,rfl⟩ := t.cross_origin ha hi he
  by_cases hn : r=o.parent
  · subst r;exact t.sampled_rep hp hv
  exact False.elim (Bool.noConfusion ((hx _ hr hn _ hv).symm.trans hc))

theorem diffuse_saved (hd : Nonneg H.P d) (hf : H.TrailBound d)
    (hc : H.Compared d C F (H.twinZeros d M L a S)) (j : Nat) :
    rs (H.diffuseOK d M L a j S) parentPrice ≤ 2*H.baseGap d L a S C F := by
  apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_left (t.free_total hd hf hc) (by decide +kernel))
  exact t.pay_children ((t.diffuse_simple j).filter _) t.free_subset.incl
    (fun _ ho => ⟨t.diffuse_free ho,(rises_iff.mp (diffuse_iff.mp (diffuse_ok.mp ho).1).1).2⟩)
    (fun _ hq => Rat.le_of_lt (t.ord_pos (free_iff.mp hq).1))

end Sampled
end ConstrainedForest.Instance.TrailSystem
