import RecordedCut
/-! Only sources on the chain of the representative can contribute a nonzero tracking term. -/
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

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t

theorem away_constant (hq : q ∈ H.ordList L a) (ha : IsBlock H.P (H.sourceBook L a) A)
    (hne : ¬sub q.top A) : Constant (verts A) (H.splitLabel d M L a S q) :=
  t.joined.constant ha (t.rep_mem hq) (mt (t.ord_in hq ha).mpr hne)

theorem plain_off_path (hq : q ∈ H.ordList L a) (hr : r ∈ H.sourceBook L a)
    (ha : A ∈ r.kids) (hs : sub q.top A) (hb : B ∈ r.kids) (hd : B≠A) :
    Constant (verts B) (H.splitLabel d M L a S q) := by
  apply t.away_constant hq (.inr ⟨r,hr,hb⟩)
  intro he
  obtain ⟨x,hx⟩ := (t.ord_legal hq).nonempty
  exact hd ((t.prepared.plan.legal hr).2.1.separate _ hb _ ha x (he _ hx) (hs _ hx))

include h
theorem table_flat (hc : Constant (verts A) X) (hs : sub r.top A) :
    H.regCharge d M L a X r=0 := by
  unfold regCharge
  split
  · rfl
  apply rs_eq_zero
  intro j hj
  have hv := (t.prepared.table_legal h hj).widen hs
  unfold loadOn ConstrainedForest.boundary
  apply rs_eq_zero
  intro e he
  have hm := hv e he
  rw [hc e.x (mem_verts.mpr hm.1) e.y (mem_verts.mpr hm.2.1)]
  simp [Rat.zero_mul]

theorem record_origin (hq : q ∈ H.ordList L a) :
    H.recordedCut d M L a q.top (H.splitLabel d M L a S q)=0 := by
  unfold recordedCut branchSum
  apply rs_eq_zero
  intro r hr
  split
  · rename_i hs
    by_cases he : r=q
    · subst r;simp only [regCharge,(ordinary_iff.mp hq).2,if_true]
    obtain ⟨A,ha,hs⟩ := t.joined.descendant hr (ordinary_iff.mp hq).1 he (covered_iff.mp hs)
    exact t.table_flat h (t.rep_constant hq ha) hs
  · rfl

theorem record_increment (hq : q ∈ H.ordList L a) (hr : r ∈ H.sourceBook L a)
    (ha : A ∈ r.kids) (hs : sub q.top A) :
    let X := H.splitLabel d M L a S q
    H.recordedCut d M L a r.top X =
      H.recordedCut d M L a A X + H.regCharge d M L a X r :=
  t.joined.branch_step hr ha (fun _ hb hd _ _ hsub =>
    t.table_flat h (t.plain_off_path hq hr ha hs hb hd) hsub)

end Sampled
end ConstrainedForest.Instance.TrailSystem
