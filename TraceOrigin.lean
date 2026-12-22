import IncomingMass
/-! The binary representative separates its two children, independently of its endpoints. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)

def splitLabel (q : Branch I.n) := shore (verts H.P) (H.sampleTree d M L a S) (repEdge M S q)
def nodeMass := Strata.load (H.market d M) q
def plainTrace (q : Branch I.n) (A : I.Cut) := H.internalCut d M A (H.splitLabel d M L a S q)-H.nodeMass d M q

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t

theorem ord_legal (hq : q ∈ H.ordList L a) : q.Legal :=
  (t.prepared.plan.legal (ordinary_iff.mp hq).1).2.1
theorem ord_len (hq : q ∈ H.ordList L a) : q.kids.length=2 := by
  obtain ⟨hm,ha⟩ := ordinary_iff.mp hq
  obtain ⟨hs,hv⟩ := t.prepared.active hm ha
  exact t.prepared.binary q hs hv
theorem ord_block (hq : q ∈ H.ordList L a) : IsBlock H.P (H.sourceBook L a) q.top :=
  t.joined.is_block (ordinary_iff.mp hq).1

theorem rep_nodes (hq : q ∈ H.ordList L a) :
    q.top (repEdge M S q).1=true ∧ q.top (repEdge M S q).2=true :=
  (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (t.rep_owner hq)).1

theorem rep_constant (hq : q ∈ H.ordList L a) (ha : A ∈ q.kids) :
    Constant (verts A) (H.splitLabel d M L a S q) := by
  apply t.joined.constant (.inr ⟨q,(ordinary_iff.mp hq).1,ha⟩) (t.rep_mem hq)
  intro he
  have hf := ((Bool.and_eq_true _ _).mp (t.rep_owner hq)).2
  have hv : q.kids.any (fun B => Strata.both B (some (repEdge M S q).1)
      (some (repEdge M S q).2))=true :=
    List.any_eq_true.mpr ⟨A,ha,(Bool.and_eq_true _ _).mpr he⟩
  rw [hv] at hf
  contradiction

theorem child_colors (hq : q ∈ H.ordList L a) :
    ∃ U ∈ q.kids, ∃ V ∈ q.kids, U ≠ V ∧
      (∀ x, U x=true → H.splitLabel d M L a S q x=true) ∧
      (∀ x, V x=true → H.splitLabel d M L a S q x=false) := by
  obtain ⟨hx,hy⟩ := t.rep_nodes hq
  obtain ⟨U,hu,h1⟩ := (t.ord_legal hq).covers _ hx
  obtain ⟨V,hv,h2⟩ := (t.ord_legal hq).covers _ hy
  have he := shore_first t.tree (t.rep_mem hq)
  have hf := shore_last t.tree (t.rep_mem hq)
  have hg := t.rep_constant hq hu
  refine ⟨U,hu,V,hv,?_,fun x h' => (hg x (mem_verts.mpr h') _ (mem_verts.mpr h1)).trans he,
    fun x h' => (t.rep_constant hq hv x (mem_verts.mpr h') _ (mem_verts.mpr h2)).trans hf⟩
  rintro rfl
  exact (t.tree.fundamental (t.rep_mem hq)).crosses
    (hg _ (mem_verts.mpr h1) _ (mem_verts.mpr h2))

end Sampled
end ConstrainedForest.Instance.TrailSystem
