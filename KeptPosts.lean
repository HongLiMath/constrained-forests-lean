import LeadMiss
/-! A retained block has two required ordinary sources and no attachment in the center. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

variable {m m' : BlendLaw I} {S' : Choice I}

def attachedOK := hasEntry (S (H.lead d M L a j o)) o.child &&
  !contact S (H.competitors d M L a j o) o.child &&
  emptyPort (H.sampleTree d M L a S) o.child (H.center d M L a j S o)
def keepPost := !H.exceptionAt d M L a j o && H.attachedOK d M L a j S o
def keptPosts := (H.posts d M L a j S).filter (H.keepPost d M L a j S)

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
theorem kept_iff : o ∈ H.keptPosts d M L a j S ↔ o ∈ H.posts d M L a j S ∧
    H.exceptionAt d M L a j o=false ∧ H.attachedOK d M L a j S o=true := by
  simp [keptPosts,keepPost]

omit t in
theorem attached_iff : H.attachedOK d M L a j S o=true ↔
    hasEntry (S (H.lead d M L a j o)) o.child=true ∧
    contact S (H.competitors d M L a j o) o.child=false ∧
    emptyPort (H.sampleTree d M L a S) o.child (H.center d M L a j S o)=true := by
  simp [attachedOK,and_assoc]

omit t in
theorem retained_post (ho : o ∈ H.keptPosts d M L a j S) : o ∈ H.posts d M L a j S :=
  (kept_iff.mp ho).1

omit t in
theorem retained_main (ho : o ∈ H.keptPosts d M L a j S) :
    H.Partners d M L a j o o.parent (H.lead d M L a j o) :=
  ⟨(regular_iff.mp (kept_iff.mp ho).2.1).1,.inl ⟨rfl,rfl⟩⟩

omit t in
theorem serving_ord (ho : o ∈ H.keptPosts d M L a j S) (hp : H.Partners d M L a j o r v) :
    r ∈ H.ordList L a ∧ H.lossMark d M L a r=false := by
  obtain ⟨ha,hb,_⟩ := kept_iff.mp ho
  obtain ⟨_,_,hl,hr⟩ := regular_iff.mp hb
  rcases hp.2 with ⟨rfl,_⟩|⟨_,rfl⟩
  · exact ⟨post_ord ha,hl⟩
  · exact ⟨regular_lead hb,hr⟩

theorem serving_cross (ho : o ∈ H.keptPosts d M L a j S) (hp : H.Partners d M L a j o r v) :
    straddles o.child (repEdge M S r)=true := by
  obtain ⟨ha,hb,hc⟩ := kept_iff.mp ho
  rcases hp.2 with ⟨rfl,_⟩|⟨_,rfl⟩
  · exact t.parent_cross (post_ord ha) (post_kid ha)
  rw [←t.single_entry (regular_lead hb)]
  exact (attached_iff.mp hc).1

theorem serving_only (ho : o ∈ H.keptPosts d M L a j S)
    (hi : i ∈ H.sampleTree d M L a S) (hc : straddles o.child i=true) :
    ∃ r v, H.Partners d M L a j o r v ∧ i=repEdge M S r := by
  obtain ⟨ha,hb,ht⟩ := kept_iff.mp ho
  have hp := retained_main ho
  have hd := (post_bright ha).block
  obtain ⟨r,hr,e,he,hu,rfl⟩ := t.cross_origin hd hi hc
  by_cases hx : r=o.parent
  · subst r
    exact ⟨_,_,hp,t.sampled_rep (post_ord ha) he⟩
  by_cases hy : r=H.lead d M L a j o
  · subst r
    exact ⟨_,_,partner_swap hp,t.sampled_rep (regular_lead hb) he⟩
  have hs := senior_iff.mpr ⟨hr,t.superior_cross hd hr he hu⟩
  have hf : contact S (H.competitors d M L a j o) o.child=true :=
    List.any_eq_true.mpr ⟨_,competitor_iff.mpr ⟨hs,hx,hy⟩,List.any_eq_true.mpr ⟨_,he,hu⟩⟩
  exact Bool.noConfusion ((attached_iff.mp ht).2.1.symm.trans hf)

theorem retained_simple (j : Nat) : (H.keptPosts d M L a j S).Nodup := (t.posts_simple j).filter _

end Sampled
end ConstrainedForest.Instance.TrailSystem
