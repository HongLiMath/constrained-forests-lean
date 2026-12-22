import FewArrivals
/-! A promised shape for an unoccupied pair gives the required success probability. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (q : Branch I.n)

def Promised (m : Branch I.n → Law (Draw I)) (p : Rat) (G : FG.Graph I.Cut) :=
  ∀ A B, Adj G A B → ∀ xs, attached xs q A = false → attached xs q B = false →
    p ≤ chance q m xs

def Escapes (G : FG.Graph I.Cut) (k : Nat) :=
  ∀ U, Subfamily q.kids U → U.length ≤ k →
    ∃ A ∈ q.kids, ∃ B ∈ q.kids, Adj G A B ∧ A ∉ U ∧ B ∉ U

variable {H d M L q} {r : Branch I.n} {A B : I.Cut} {e : Link I}
    {x : Draw I} {xs es : List (Link I)} {P : Position I} {v : Assignment I}
    {m : Branch I.n → Law (Draw I)} {y : I.Point}
variable {w z W C F : Rat} {a : I.Cut → Bool} {D : Branch I.n → Book I.n}
    {b : Law (Draw I)} {s : I.Site} {N : Decomposer (Link I)}

variable {p : Rat} {G : FG.Graph I.Cut} {k : Nat}
theorem Promised.few (hp : Promised q m p G) (hl : q.Legal) (hg : Escapes q G k)
    {xs : List (Link I)} (hn : (occupiedKids q xs).length ≤ k) : p ≤ chance q m xs := by
  obtain ⟨A,ha,B,hb,hx,hy,hz⟩ := hg _ (Subfamily.filtered hl.unique _) hn
  exact hp A B hx xs
    (Bool.eq_false_iff.mpr fun he => hy (List.mem_filter.mpr ⟨ha,he⟩))
    (Bool.eq_false_iff.mpr fun he => hz (List.mem_filter.mpr ⟨hb,he⟩))

theorem arrival_constant {r t : Rat} (hw : 0 ≤ w) (he : 100*w ≤ 1)
    (ht : 100*(t-2) ≤ 1) (hr : r ≤ (1+w)*t) : 4*r ≤ 9 := by
  have hg : 100*t ≤ 201 := by grind
  have := Rat.mul_le_mul_of_nonneg_left hg hw
  grind

theorem TrialPlan.avoid_two (t : H.TrialPlan d M L a z D) (h : H.Placed d y)
    (hm : H.Ready M) (hr : H.Rates d M (H.trialBook L a D) (later L a D) z w m)
    (hq : q ∈ H.trialBook L a D) (hw : 2*z ≤ w) (hw' : 0 ≤ w) (he : 100*w ≤ 1)
    (ht : 100*Strata.excess (H.market d M) q.top ≤ 1)
    (hp : 0 ≤ p) (hs : Promised q m p G) (hg : Escapes q G 2) :
    p/4 ≤ earnedProb (H.trialBook L a D) q m := by
  have hl := (t.legal hq).2.1
  apply two_probability hr.offers.valid hl hq hp (fun _ hn => hs.few hl hg hn)
  rw [H.market_excess] at ht
  exact arrival_constant hw' he ht (t.outside_arrivals h hm hw hw' hr q q.top)
end ConstrainedForest.Instance.TrailSystem
