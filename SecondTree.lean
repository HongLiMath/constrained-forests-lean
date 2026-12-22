import OwnerOrFlat
/-! A simultaneous backup tree restores the internal structure of every suppressed merger. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

def sharpLocal (r : Branch I.n) := if a r.top then localEdges M S r else H.backupEdges d M r
def sharpTree := frame (H.coarseBott d) H.P L (H.sharpLocal d M a S)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t

open Prepared
variable {G : Graph I.Vertex}

theorem original_ord (hq : q ∈ H.ordList L a) : q ∈ L ∧ a q.top=true :=
  t.prepared.active (ordinary_iff.mp hq).1 (ordinary_iff.mp hq).2

theorem ord_of_active (hq : q ∈ L) (ha : a q.top=true) : q ∈ H.ordList L a :=
  ordinary_iff.mpr ⟨t.prepared.present hq ha,(t.prepared.flag hq).trans ha⟩

theorem zero_same (hq : q ∈ H.ordList L a) (hx : H.P x=true) (hy : H.P z=true)
    (he : H.coarseBott d x z=0) :
    H.splitLabel d M L a S q x=H.splitLabel d M L a S q z := by
  rcases t.joined.owner_or_flat hx hy with ⟨v,hv,ho⟩|⟨A,ha,hz,hx',hy'⟩
  · have hp : 0 < H.coarseBott d x z :=
      (t.prepared.plan.regional_fee hv (e:=Link.reserve x z) ho).1
    rw [he] at hp
    exact False.elim (Rat.lt_irrefl hp)
  have hn : ¬sub q.top A := fun hs =>
    (t.joined.member _ (ordinary_iff.mp hq).1).2.2.1 fun _ _ hu hw =>
      hz _ _ (hs _ hu) (hs _ hw)
  exact t.away_constant hq ha hn _ (mem_verts.mpr hx') _ (mem_verts.mpr hy')

theorem tip_stable (hq : q ∈ H.ordList L a) (hs : sub A H.P) :
    Stable (atTip (H.coarseBott d) A) (H.splitLabel d M L a S q) := by
  intro i hi
  obtain ⟨hx,hy,hz⟩ := on_tip hi
  exact t.zero_same hq (hs _ hx) (hs _ hy) hz

theorem sharp_mem (hq : q ∈ H.ordList L a) : repEdge M S q ∈ H.sharpTree d M L a S := by
  obtain ⟨hr,ha⟩ := t.original_ord hq
  apply frame_has hr
  rw [sharpLocal,if_pos ha,t.sole hq]
  exact List.mem_cons_self

include h
theorem sharp_joined : Joined (H.coarseBott d) H.P L (H.sharpLocal d M a S) := by
  apply t.prepared.history.change
  intro r hr _
  refine ⟨t.prepared.history.no_flat hr,?_⟩
  rw [sharpLocal]
  split
  next ha => exact t.connector (t.prepared.present hr ha)
  exact t.prepared.backup_connector h hr

theorem second_tree : Tree (verts H.P) (H.sharpTree d M L a S) :=
  (t.sharp_joined h).global

end Sampled
end ConstrainedForest.Instance.TrailSystem
