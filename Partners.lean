import Supporter
/-! The parent and its partner leave only a small residual capacity for every third source. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

def Partners (r v : Branch I.n) : Prop :=
  H.spread d M L a j o=false ∧ (r=o.parent ∧ v=H.lead d M L a j o ∨
    v=o.parent ∧ r=H.lead d M L a j o)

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
theorem lead_apart (hd : H.spread d M L a j o=false) : H.lead d M L a j o ≠ o.parent :=
  (heavy_iff.mp (main_source hd)).2.1

omit t h hi in
theorem partner_swap (hp : H.Partners d M L a j o r v) :
    H.Partners d M L a j o v r := ⟨hp.1,hp.2.symm⟩

omit t h hi in
theorem partner_apart (hp : H.Partners d M L a j o r v) : r≠v := by
  rcases hp with ⟨hd,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact Ne.symm (lead_apart hd)
  · exact lead_apart hd

theorem pair_support (hj : j ∈ levels) (ho : o ∈ H.posts d M L a j S)
    (hp : H.Partners d M L a j o r v) : H.Supporter d M L a j S o r := by
  rcases hp with ⟨hd,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact t.parent_supply h hj ho
  · exact t.lead_supply h hi hj ho hd

theorem third_capacity (ho : o ∈ H.posts d M L a j S)
    (hr : r ∈ H.strongSources d M L a j o) (hv : v ∈ H.sourceBook L a)
    (hn : v≠o.parent) (he : v≠r) :
    H.sourceCut d M v o.child ≤ tauAt j+2*uPower 90 := by
  obtain ⟨hm,hnr,hc⟩ := heavy_iff.mp hr
  have hp := post_ord ho
  have ha := (ordinary_iff.mp hp).1
  have hl := rs_included (xs:=[v,r,o.parent]) (ys:=H.sourceBook L a)
    (by simp [hn,he,hnr]) (by simp [InSet,hv,hm,ha])
    (f:=fun q => H.sourceCut d M q o.child) (fun _ _ => h.source_nonneg _ _)
  rw [rs_cons,rs_cons,rs_cons,rs_nil,Rat.add_zero] at hl
  have hh := Rat.le_trans hl (Rat.le_trans (t.total_sources h o.child) (t.post_bar h hi ho))
  rw [port_all (t.ord_legal hp) (t.ord_len hp) (post_kid ho)] at hh
  exact (show ∀ v r p b u : Rat, v+(r+p) ≤ 2+u → 1-b ≤ r → 1-u ≤ p → v ≤ b+2*u by
    intros;grind) _ _ _ _ _ hh hc (t.rep_mass h hp).1

theorem unique_strong (ho : o ∈ H.posts d M L a j S)
    (hr : r ∈ H.strongSources d M L a j o) (hv : v ∈ H.strongSources d M L a j o) : r=v := by
  obtain ⟨hm,hn,hg⟩ := heavy_iff.mp hv
  apply Classical.byContradiction
  intro he
  exact (show ∀ x b u : Rat, 1-b ≤ x → x ≤ b+2*u → 10000*b ≤ 1 → 1000000000*u ≤ 1 →
    False by intros;grind) _ _ _ hg (t.third_capacity h hi ho hr hm hn (Ne.symm he))
    (tau_tiny j) (up_tiny (by decide))
#print axioms unique_strong

end Sampled
end ConstrainedForest.Instance.TrailSystem
