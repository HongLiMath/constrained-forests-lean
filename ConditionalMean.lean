import MeanLines
/-! Conditional success estimates with either a binary or a nonbinary participating parent. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {m : Branch I.n → Law (Draw I)} {G : FG.Graph I.Cut}
    {b : Law (List (Link I))} {xs es : List (Link I)} {x : Draw I}
    {p w z : Rat} {D : Branch I.n → Book I.n}

variable {l : Law (Draw I)} {Z : I.Cut} {t : Rat}

theorem avoid_binary (hl : q.Legal) (hk : 3 ≤ q.kids.length)
    (hq : (m q).Valid) (hv : (m v).Valid) (hb : b.Valid)
    (hp : 0 ≤ p) (ht : 0 ≤ t) (ht' : 2*t ≤ 1)
    (hs : Promised q m p (safeEdges q.kids G)) (hg : Intact q.kids G)
    (hu : ∀ x, (m v).Occurs x → x.full.length ≤ 1)
    (h1 : ∀ A ∈ q.kids, hitProb q (m v) A ≤ 1-100*t)
    (h2 : b.mean (fun xs => arrivals xs q.top) ≤ 1+6*t)
    (h3 : ∀ A ∈ q.kids, b.event (fun xs => attached xs q A) ≤ 1-100*t) :
    p*t*t ≤ b.mean (withParent q m v) := by
  obtain ⟨Z,hZ,hg'⟩ := hg.cheap_pair hk ht (hit_nn hv) (hit_total hv hl hu) h1
  apply linear_binary hb (fun xs => arrivals xs q.top) (fun xs => ind (attached xs q Z))
    (withParent q m v) hp ht h2 (h3 Z hZ)
  intro xs
  exact binary_line hp ht ht' (parent_nn hq hv xs) (arrival_cases xs q.top)
    (binary_zero hl hv hu hs (hg.evades_one hk))
    (binary_one hl hq hv hp hs hg' hZ)

theorem avoid_leaf (hl : q.Legal) (hk : 3 ≤ q.kids.length)
    (hq : (m q).Valid) (hv : (m v).Valid) (hb : b.Valid)
    (hp : 0 ≤ p) (ht : 0 ≤ t)
    (hs : Promised q m p (safeEdges q.kids G)) (hg : Intact q.kids G)
    (hh : p ≤ (m v).event (fun x => decide (arrivals x.full q.top=1)))
    (hu : b.mean (fun xs => arrivals xs q.top) ≤ 1-100*t) :
    p*p*t ≤ b.mean (withParent q m v) := by
  apply linear_leaf hb (fun xs => arrivals xs q.top) (withParent q m v) hp ht hu
  intro xs
  exact leaf_line (parent_nn hq hv xs) hp (arrival_cases xs q.top)
    (leaf_zero hl hq hv hp hs (hg.evades_one hk) hh)

#print axioms avoid_binary
#print axioms avoid_leaf
end ConstrainedForest.Instance.TrailSystem
