import TradeLedger
/-! A single arbitrary link owned by a binary merger connects its two children. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open BSet Planar Strata Kruskal Off FG Law
variable {I : Instance} {α : Type}

namespace Trades
variable {H : I.TrailSystem} {d : Table I.n} {M : Engine I} {L : Book I.n} {a : I.Cut → Bool}
    {j : Nat} {q r v w : Branch I.n} {S : Choice I} {s : I.Site} {W C F T : Rat}
    {A : Trades I α} {i k l : α} {m : Move I} {g : α → Option (Move I)}
    {e f : Edge I.Vertex} {X U V Y Z : I.Cut} {ρ : Rat}

theorem single_connector (hl : q.Legal) (hk : q.kids.length=2)
    (ho : q.owns (some e.1) (some e.2)=true) : Connector q [e] := by
  have hh : q.top e.1=true ∧ q.top e.2=true :=
    (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ho).1
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    rw [List.mem_singleton.mp hi]
    exact ⟨mem_verts.mpr hh.1,mem_verts.mpr hh.2⟩
  · intro i hi
    rw [List.mem_singleton.mp hi];exact ho
  · rw [Branch.k,hk,List.length_singleton]
    decide +kernel
  intro X hx hc
  obtain ⟨U,hu,h1⟩ := hl.covers _ hh.1
  obtain ⟨V,hv,h2⟩ := hl.covers _ hh.2
  have hn : U ≠ V := by
    rintro rfl
    exact Branch.separated ho hu h1 h2
  have hs : ∀ x ∈ verts q.top, X x=X e.2 := by
    intro x hx'
    obtain ⟨B,hb,hB⟩ := hl.covers _ (mem_verts.mp hx')
    rcases two_exhaust (Nat.le_of_eq hk) hu hv hn hb with rfl|rfl
    · exact (hc B hb _ (mem_verts.mpr hB) _ (mem_verts.mpr h1)).trans (hx _ List.mem_cons_self)
    · exact hc B hb _ (mem_verts.mpr hB) _ (mem_verts.mpr h2)
  exact fun x hx' y hy => (hs x hx').trans (hs y hy).symm

variable (M : Engine I) (S : Choice I)
def repair (Q : Book I.n) (z : Branch I.n → Edge I.Vertex) (q : Branch I.n) :=
  if q ∈ Q then [z q] else localEdges M S q

variable {M S} {Q : Book I.n} {z : Branch I.n → Edge I.Vertex}
    (t : H.Sampled d M L a W S)
include t
theorem new_tree (hs : Subfamily (H.ordList L a) Q)
    (hz : ∀ r ∈ Q, r.owns (some (z r).1) (some (z r).2)=true) :
    FG.Tree (verts H.P) (frame (H.coarseBott d) H.P (H.sourceBook L a) (repair M S Q z)) := by
  apply t.prepared.plan.regional_layout.frame_tree (fun _ hq =>
    t.prepared.plan.pass.after.survivor (t.prepared.plan.regional_layout.member _ hq).2.2)
  intro r hr
  rw [repair]
  split
  next he => exact single_connector (t.ord_legal (hs.incl _ he)) (t.ord_len (hs.incl _ he)) (hz r he)
  exact t.connector hr

end Trades
end ConstrainedForest.Instance.TrailSystem
