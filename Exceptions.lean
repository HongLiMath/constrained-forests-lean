import DiffuseEstimate
/-! Split off the blocks that are diffuse, region-dominated, or supported by a marked ordinary group. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

def exceptionAt := H.spread d M L a j o || !sourceFlag L a (H.lead d M L a j o).top ||
  H.lossMark d M L a o.parent || H.lossMark d M L a (H.lead d M L a j o)
def exceptionList := (H.posts d M L a j S).filter (H.exceptionAt d M L a j)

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
include t h hi

omit t h hi in
theorem regular_iff : H.exceptionAt d M L a j o=false ↔
    H.spread d M L a j o=false ∧ sourceFlag L a (H.lead d M L a j o).top=true ∧
    H.lossMark d M L a o.parent=false ∧ H.lossMark d M L a (H.lead d M L a j o)=false := by
  simp [exceptionAt,and_assoc]

omit t h hi in
theorem linked_clients (ho : o ∈ H.posts d M L a j S) (hd : H.spread d M L a j o=false) :
    o ∈ H.clients d M L a j S o.parent ∧ o ∈ H.clients d M L a j S (H.lead d M L a j o) :=
  ⟨client_iff.mpr ⟨ho,_,hd,.inl ⟨rfl,rfl⟩⟩,client_iff.mpr ⟨ho,_,hd,.inr ⟨rfl,rfl⟩⟩⟩

omit t h hi in
theorem marked_support (ho : o ∈ H.exceptionList d M L a j S)
    (hd : H.spread d M L a j o=false) (hl : sourceFlag L a (H.lead d M L a j o).top=true) :
    ∃ r ∈ H.lossMarkList d M L a, o ∈ H.clients d M L a j S r := by
  obtain ⟨hv,he⟩ := List.mem_filter.mp ho
  have hh := linked_clients hv hd
  have hu := post_ord hv
  have hw := ordinary_iff.mpr ⟨(heavy_iff.mp (main_source hd)).1,hl⟩
  cases hm : H.lossMark d M L a o.parent with
  | true => exact ⟨_,List.mem_filter.mpr ⟨hu,hm⟩,hh.1⟩
  | false =>
    have hg : H.lossMark d M L a (H.lead d M L a j o)=true := by
      simpa [exceptionAt,hd,hl,hm] using he
    exact ⟨_,List.mem_filter.mpr ⟨hw,hg⟩,hh.2⟩

omit h hi in
theorem exceptional_simple (j : Nat) : (H.exceptionList d M L a j S).Nodup :=
  (t.posts_simple j).filter _

theorem concentrated_cost (hj : j ∈ levels) (hw : H.massCost=W)
    (hb : H.Dstar d ≤ gammaCF^90*H.massCost) :
    rs ((H.exceptionList d M L a j S).filter fun w => !H.spread d M L a j w) parentPrice ≤
      2*(uPower 60*W)+200*μ*W := by
  rw [rs_parts _ (fun w => sourceFlag L a (H.lead d M L a j w).top)]
  apply price_add
  · apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_left (t.prepared.marked_total h hi hw hb)
      (by decide +kernel))
    apply t.ordinary_clients h hi hj (((t.exceptional_simple j).filter _).filter _)
      (fun _ hr => (List.mem_filter.mp hr).1)
    intro o ho
    obtain ⟨hm,hl⟩ := List.mem_filter.mp ho
    obtain ⟨he,hd⟩ := List.mem_filter.mp hm
    exact marked_support he (by simpa using hd) hl
  · apply t.region_dominance h hi hj (((t.exceptional_simple j).filter _).filter _)
    intro o ho
    obtain ⟨hm,hl⟩ := List.mem_filter.mp ho
    obtain ⟨he,hd⟩ := List.mem_filter.mp hm
    have hn : H.spread d M L a j o=false := by simpa using hd
    exact ⟨_,proper_region.mpr ⟨(heavy_iff.mp (main_source hn)).1,by simpa using hl⟩,
      (linked_clients (List.mem_filter.mp he).1 hn).2⟩

end Sampled
end ConstrainedForest.Instance.TrailSystem
