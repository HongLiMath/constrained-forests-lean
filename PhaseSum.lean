import FreshLaws
/-! A source registers the sum of the charges of all ascents passing through it. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

variable {m m' : BlendLaw I} {S' : Choice I}

def tabulate (r : Branch I.n) (P : Nat → Branch I.n → Rise I.n → Rat) :=
  rs levels fun j => rs (H.ordList L a) fun q =>
    (rs r.kids fun A => if coveredBy q.top A then P j q ⟨r,A⟩ else 0)*q.p
def billing (after : Bool) (r : Branch I.n) (S : Choice I) (m : BlendLaw I) :=
  H.tabulate L a r fun j q o => H.phaseFee d M L a j q S o after m

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

open Sampled
variable {f r' : Branch I.n} {j' : Key I} {G : Graph I.Vertex}

variable {P P' : Nat → Branch I.n → Rise I.n → Rat}
    {G₀ : Nat → Branch I.n → Rise I.n → BlendLaw I → Rat}

theorem tabulate_eq (hr : r ∈ H.sourceBook L a)
    (he : ∀ j ∈ levels, ∀ q ∈ H.ordList L a, ∀ o ∈ ascent (H.sourceBook L a) q,
      o.parent=r → P j q o=P' j q o) :
    H.tabulate L a r P=H.tabulate L a r P' := by
  apply rs_congr
  intro j hj
  apply rs_congr
  intro q hq
  apply congrArg (fun z => z*q.p)
  apply rs_congr
  intro A ha
  split
  next hc => exact he j hj q hq _ (ascent_iff.mpr ⟨hr,ha,covered_iff.mp hc⟩) rfl
  rfl

theorem tabulate_affine (H : I.TrailSystem) (L : Book I.n) (a : I.Cut → Bool)
    (r : Branch I.n) (hh : ∀ j q o, AffineOn (H.sourceBook L a) (G₀ j q o)) :
    AffineOn (H.sourceBook L a) (fun m => H.tabulate L a r (fun j q o => G₀ j q o m)) := by
  intro m hv i hi
  unfold tabulate
  rw [mean_sum]
  apply rs_congr
  intro j _
  rw [mean_sum]
  apply rs_congr
  intro q _
  rw [mean_mul,mean_sum]
  congr 1
  apply rs_congr
  intro A _
  by_cases hc : coveredBy q.top A=true
  · simp only [hc,if_true,hh j q ⟨r,A⟩ m hv i hi]
  simp only [hc,Bool.false_eq_true,if_false,(hv i hi).constant]

theorem tabulate_sum (H : I.TrailSystem) (L : Book I.n) (a : I.Cut → Bool)
    (P : Nat → Branch I.n → Rise I.n → Rat) :
    rs (H.sourceBook L a) (fun r => H.tabulate L a r P) =
    rs levels (fun j => rs (H.ordList L a) (fun q =>
      rs (ascent (H.sourceBook L a) q) (P j q)*q.p)) := by
  unfold tabulate
  rw [rs_swap]
  apply rs_congr
  intro j _
  rw [rs_swap]
  apply rs_congr
  intro q _
  rw [rs_mul,ascent_sum]

theorem billing_eq (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (L : Book I.n)
    (a : I.Cut → Bool) (S : Choice I) (m : BlendLaw I) :
    rs (H.sourceBook L a) (fun r => H.billing d M L a false r S m) +
      rs (H.sourceBook L a) (fun r => H.billing d M L a true r S m) = H.fees d M L a S m := by
  unfold billing fees levelBill pathBill bothFees
  rw [tabulate_sum,tabulate_sum]
  simp only [rs_add,Rat.add_mul]
end ConstrainedForest.Instance.TrailSystem
