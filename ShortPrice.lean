import ShortCount
/-! All selected segments are local, and their total list cost fits the short-link budget. -/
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

omit t h in
theorem short_info (hi : i ∈ H.atHidden d M L a S r) :
    r.top i.1=true ∧ r.top i.2=true ∧ actualFee d i ≤ 10*r.p := by
  obtain ⟨A,_,hi⟩ := List.mem_flatMap.mp hi
  obtain ⟨w,hw,hi⟩ := List.mem_flatMap.mp hi
  have ho : w ∈ options d r A := ShortCover.chosen.incl _ hw
  obtain ⟨hx,hy,hz,_,hf,hg⟩ := options_iff.mp ho
  simp only [Hop.path,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl
  · exact ⟨hx,hy,hf⟩
  exact ⟨hy,hz,hg⟩

omit h in
theorem short_support : Supported (verts H.P) (H.shortGraph d M L a S) := by
  intro i hi
  obtain ⟨r,hr,hi⟩ := List.mem_flatMap.mp hi
  obtain ⟨hx,hy,_⟩ := short_info hi
  have hs := (t.prepared.history.member _ (hidden_iff.mp hr).1).1
  exact ⟨mem_verts.mpr (hs _ hx),mem_verts.mpr (hs _ hy)⟩

theorem short_price (hr : r ∈ hiddenBook L a) :
    rs (H.atHidden d M L a S r) (actualFee d) ≤ 300*r.weight+300*H.kidExcess d M r := by
  have hp := Rat.le_of_lt (t.prepared.history.member _ (hidden_iff.mp hr).1).2.2.pos
  have he := rs_mono (fun i hi => (short_info (i:=i)
    (show i ∈ H.atHidden d M L a S r from hi)).2.2)
  rw [rs_const] at he
  have hf := Rat.mul_le_mul_of_nonneg_right (t.segment_bound h hr)
    (Rat.mul_nonneg (show (0:Rat) ≤ 10 by decide +kernel) hp)
  apply Rat.le_trans (Rat.le_trans he hf)
  rw [Branch.weight,kidExcess]
  exact (show ∀ k s p : Rat, 30*(k+s)*(10*p) ≤ 300*(k*p)+300*(p*s) by intros;grind) _ _ _

include hi
theorem short_total :
    rs (H.shortGraph d M L a S) (actualFee d) ≤ 19000*μ*W := by
  have hw := Rat.le_of_lt hi.positive
  have hx := Rat.mul_le_mul_of_nonneg_right xi_mu hw
  rw [shortGraph,rs_flat,Rat.mul_assoc]
  have he := rs_mono (fun _ hr => t.short_price h hr)
  rw [rs_add,rs_smul,rs_smul] at he
  exact (show ∀ b w c u v : Rat, 0 ≤ u → b ≤ 300*w+300*c → w ≤ 61*u → c ≤ 7*v →
    100*v ≤ u → b ≤ 19000*u by intros;grind)
    _ _ _ _ (ξ*W) (Rat.mul_nonneg (Rat.le_of_lt mu_spec.1) hw) he
    (by rw [←Rat.mul_assoc];exact t.prepared.hidden_weight)
    (by rw [←Rat.mul_assoc];exact t.prepared.hidden_error h)
    (by rw [←Rat.mul_assoc];exact hx)
#print axioms short_total

end Sampled
end ConstrainedForest.Instance.TrailSystem
