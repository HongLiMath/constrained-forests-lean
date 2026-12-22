import HiddenClimb
/-! Quietness is inductive on the original hierarchy, including ancestors tied at one price. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

def Quiet (X A B : I.Cut) :=
  ∀ x y z, B x=true → B y=true → B z=true → ¬(A x=true ∧ A y=true ∧ A z=true) →
    d x y ≤ 10*H.coarseBott d y z → d y z ≤ 10*H.coarseBott d y z → X x=X y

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

omit t h in
theorem quiet_start : H.Quiet d X A A := by
  intro x y z hx hy hz hn
  exact False.elim (hn ⟨hx,hy,hz⟩)

theorem quiet_extend (hm : ¬H.WitnessAt d M L a S (H.localBuys d M L a S) q D)
    (hr : r ∈ hiddenBook L a) (hs : sub r.top D) (hb : B ∈ r.kids)
    (hq : q ∈ H.shortMarks d M L a S r.top B)
    (hy : H.Quiet d (H.splitLabel d M L a S q) A B) :
    H.Quiet d (H.splitLabel d M L a S q) A r.top := by
  intro x y z hx hy' hz hn hp hu
  by_cases hc : B x=true ∧ B y=true ∧ B z=true
  · exact hy _ _ _ hc.1 hc.2.1 hc.2.2 hn hp hu
  have he := Rat.mul_le_mul_of_nonneg_left
    ((t.prepared.history.member _ (hidden_iff.mp hr).1).2.2.close _ _ hy' hz)
    (show (0:Rat) ≤ 10 by decide +kernel)
  exact t.triple_silent h hm hr hs hb hq hx hy' hz hc (Rat.le_trans hp he) (Rat.le_trans hu he)

omit t in
theorem quiet_pair (hs : sub B H.P) (hy : H.Quiet d X A B)
    (hx : B x=true) (hz : B z=true) (hn : ¬(A x=true ∧ A z=true))
    (hp : d x z ≤ 10*H.coarseBott d x z) : X x=X z := by
  have hu := hs _ hx
  have hv := hs _ hz
  rw [(H.coarse_ultra d h.placed.nonneg).symm hu hv] at hp
  exact hy x z x hx hz hx (fun ht => hn ⟨ht.1,ht.2.1⟩) hp
    (by rw [h.placed.terminal_metric.symm hv hu];exact hp)

theorem quiet_unit (ho : o ∈ ascent (H.sourceBook L a) q)
    (hy : H.Quiet d X o.child o.parent.top) (hj : j' ∈ H.atSource d L a o.parent)
    (hp : i ∈ H.quickPairs d j') : X i.1=X i.2 := by
  obtain ⟨hx,hy',hd⟩ := quick_iff.mp hp
  obtain ⟨z,he,hu,hv⟩ := t.short_exit h hj hy'
  have hh := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp he).1
  rw [←hu] at hd hv
  exact hy _ _ _ (t.prepared.table_sites h hj _ hx) hh.1 hh.2
    (fun hn => Branch.separated he (ascent_iff.mp ho).2.1 hn.2.1 hn.2.2) hd hv
#print axioms quiet_unit

end Sampled
end ConstrainedForest.Instance.TrailSystem
