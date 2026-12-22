import QuietChain
/-! No tracking unit contributes to the cut of a quiet region. -/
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

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
include t h

open Prepared
variable {G : Graph I.Vertex}
variable {w : Hop I.n} {y' x' z' : I.Vertex} {l' j' : Key I}
variable {E : Leg I.Vertex} {Z₀ : ConstrainedForest.Links I.n}

theorem quiet_tracker (ho : o ∈ ascent (H.sourceBook L a) q)
    (hy : H.Quiet d X o.child o.parent.top) (hj : j' ∈ H.atSource d L a o.parent) :
    loadOn (H.tracker d M j') X = loadOn (H.regionTable d M true j') X := by
  have he : loadOn (H.units d j') X=0 := by
    unfold loadOn ConstrainedForest.boundary units
    rw [rs_map]
    apply rs_eq_zero
    intro i hi
    change ind (X i.1 != X i.2)*1=0
    simp [t.quiet_unit h ho hy hj hi]
  rw [tracker,load_add,he,Rat.add_zero]
  rfl

theorem quiet_tally (hf : H.TrailBound d) (hq : q ∈ H.ordList L a)
    (ho : o ∈ ascent (H.sourceBook L a) q) (hg : sourceFlag L a o.parent.top=false)
    (hy : H.Quiet d (H.splitLabel d M L a S q) o.child o.parent.top) :
    H.augTrace d M L a S q o.parent.top - H.augTrace d M L a S q o.child ≤
      loadOn (H.regionVector d M L a true o.parent) (H.splitLabel d M L a S q) := by
  obtain ⟨hv,ha,hs⟩ := ascent_iff.mp ho
  have he := t.record_increment h hq hv ha hs
  dsimp only at he
  rw [regCharge,if_neg (by simp [hg])] at he
  rw [augTrace,augTrace,he,rs_congr (fun _ hj => t.quiet_tracker h ho hy hj),vector_load]
  exact (show ∀ x y z a b : Rat, x ≤ y+z → x+(a+b)-(y+a) ≤ z+b by intros;grind)
    _ _ _ _ _ (t.quiet_trace h hf hq ho (sub_refl _) hy)

theorem unpaid_rise (hf : H.TrailBound d) (hq : q ∈ H.ordList L a)
    (ho : o ∈ ascent (H.sourceBook L a) q) (hp : 0 < H.regionWeight d M L a j q S o)
    (hm : ¬H.WitnessAt d M L a S (H.localBuys d M L a S) q o.parent.top) :
    betaAt j * H.regionWeight d M L a j q S o ≤
      loadOn (H.regionVector d M L a true o.parent) (H.splitLabel d M L a S q) := by
  have hl := Rat.mul_le_mul_of_nonneg_left (t.region_le h j ho) (Rat.le_of_lt (beta_pos j))
  apply Rat.le_trans hl
  by_cases he : loadOn (H.regionDirect d M true o.parent) (H.splitLabel d M L a S q) ≤ betaAt j
  · apply Rat.le_trans _ (t.quiet_tally h hf hq ho (t.region_pos h ho hp).1
      (t.quiet_top h hf hq ho hp hm he))
    exact meter_increment j (t.aug_mono h (t.joined.step_sub (List.mem_filter.mp ho).1))
  have hu := Rat.mul_le_mul_of_nonneg_left (t.progress_one h hq j ho) (Rat.le_of_lt (beta_pos j))
  rw [Rat.mul_one] at hu
  exact Rat.le_trans hu (Rat.le_trans (Rat.le_of_lt (Rat.not_le.mp he))
    (t.direct_le_vector h _ _ _))
#print axioms unpaid_rise

end Sampled
end ConstrainedForest.Instance.TrailSystem
