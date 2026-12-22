import FigureSavings
/-! A singleton prescribed side has exactly one incident link in every realization. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (q : Branch I.n)

variable {H d M q} {r : Branch I.n} {A B C : I.Cut} {e : Link I}
    {s : I.Site} {y : I.Point} {L : Book I.n} {U V : Position I}
    {G T : FG.Graph I.Cut} {v : FG.Edge I.Cut} {t p j w : Rat}
    {g : FG.Edge I.Cut → Link I} {xs : List (Link I)} 

theorem across_either (hl : q.Legal) (ha : A ∈ q.kids) (hb : B ∈ q.kids)
    (hc : C ∈ q.kids) (hne : A ≠ B) (h1 : e.across A=true) (h2 : e.across B=true)
    (h3 : e.across C=true) : C=A ∨ C=B := by
  have hh : up C e.src = true ∨ up C e.dst = true := by unfold Link.across at h3; grind
  rcases oriented_hits hl ha hb hne h1 h2 with ⟨hx,hy⟩|⟨hx,hy⟩
  · exact hh.imp (fun ht => hl.one hc ha ht hx) (fun ht => hl.one hc hb ht hy)
  · exact (Or.symm hh).imp (fun ht => hl.one hc ha ht hy) (fun ht => hl.one hc hb ht hx)

theorem Realized.singleton (h : Realized q (shape q.kids G [A]) g) (hl : q.Legal)
    (hp : Pendant q.kids G [A]) : arrivals ((shape q.kids G [A]).map g) A=1 := by
  obtain ⟨a,ha,b,_,_,he⟩ := hp.edge
  obtain rfl := List.mem_singleton.mp ha
  have ht := hp.near_tree.size
  have hz : localSpan [a] G=[] := by simpa using ht
  rw [shape,he,List.singleton_append,hz,List.nil_append] at h ⊢
  have hi := h.fits _ List.mem_cons_self
  rw [arrivals,List.map_cons,rs_cons,hi.1,ind_true,rs_map,rs_eq_zero,Rat.add_zero]
  intro v hv
  have hh := hp.far_tree.support _ hv
  have hr := h.tail.ends _ hv
  have he' := h.tail.fits _ hv
  have heq : (g v).across a = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    have ha' := hp.small.incl a (by simp)
    rcases across_either hl hr.1 hr.2.1 ha' hr.2.2 he'.1 he'.2 hc with h1|h2
    · exact (mem_removePath.mp hh.1).2 (List.mem_singleton.mpr h1.symm)
    · exact (mem_removePath.mp hh.2).2 (List.mem_singleton.mpr h2.symm)
  rw [heq]
  rfl

theorem Supply.leaf (u : H.Supply d M q t G) (hp : Pendant q.kids G [A])
    {i : ConstrainedForest.Outcome (List (Link I))} (hi : i ∈ H.figure d M q G [A]) :
    arrivals i.val A=1 := by
  obtain ⟨g,hg,he,_⟩ := u.projected hp hi
  rw [he]
  exact hg.singleton u.legal hp
end ConstrainedForest.Instance.TrailSystem
