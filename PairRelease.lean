import Positions
/-! A cheap link at a large merger supplies either a two-child
zero set or a single zero child. -/
set_option autoImplicit false
namespace ConstrainedForest
open Off Strata Kruskal BSet
theorem Strata.unite_single {n : Nat} (A : Planar.Mask n) : unite [A] = A := by
  apply BSet.ext
  intro i; simp

namespace Instance.TrailSystem
variable {I : Instance} {q : Branch I.n} {A C : I.Cut} {e : Link I}
    {H : I.TrailSystem} {d : Table I.n} {M : Engine I}

theorem oriented_hits (hl : q.Legal) (ha : A ∈ q.kids) (hc : C ∈ q.kids) (hd : A ≠ C)
    (h1 : e.across A = true) (h2 : e.across C = true) :
    (up A e.src = true ∧ up C e.dst = true) ∨ (up C e.src = true ∧ up A e.dst = true) := by
  have h3 : up A e.src = true → up C e.src = true → False :=
    fun hx hy => hd (hl.one ha hc hx hy)
  have h4 : up A e.dst = true → up C e.dst = true → False :=
    fun hx hy => hd (hl.one ha hc hx hy)
  unfold Link.across at h1 h2
  grind

def Compatible (I : Instance) (A C : I.Cut) :=
  I.f A = true → I.f C = true → I.f (cup A C) = false
theorem compatible_of_hits (hl : q.Legal) (ha : A ∈ q.kids) (hc : C ∈ q.kids) (hd : A ≠ C)
    (h1 : e.across A = true) (h2 : e.across C = true)
    (hb : badEdge I q e.src e.dst = false) : Compatible I A C := by
  intro hA hC
  apply Bool.eq_false_iff.mpr
  intro hu
  apply Bool.noConfusion (hb.symm.trans ((bad_iff hl).mpr ?_))
  rcases oriented_hits hl ha hc hd h1 h2 with ⟨hx,hy⟩|⟨hx,hy⟩
  · exact ⟨A,ha,C,hc,hd,hx,hy,hA,hC,hu⟩
  · exact ⟨C,hc,A,ha,Ne.symm hd,hx,hy,hC,hA,by rw [cup_comm]; exact hu⟩

def release (I : Instance) (A C : I.Cut) : List I.Cut :=
  if I.f A == I.f C then [A,C] else if I.f A then [C] else [A]

theorem release_zero (hz : disj A C) (hh : Compatible I A C) :
    I.f (unite (release I A C)) = false := by
  cases ha : I.f A <;> cases hc : I.f C <;> simp [release,ha,hc,unite_pair,unite_single]
  · rw [I.proper.add ha hz,hc]
  · exact hh ha hc

theorem Priced.cheap_zero (h : H.Priced d) (hq : q ∈ H.book d) (hb : H.large d q = true)
    (ha : A ∈ q.kids) (hc : C ∈ q.kids) (hd : A ≠ C) (he : e ∈ H.cheapLocal d M q)
    (h1 : e.across A = true) (h2 : e.across C = true) :
    I.f (unite (release I A C)) = false := by
  have hl := (h.coarse.member q hq).2.1
  exact release_zero (hl.disjoint ha hc hd) (compatible_of_hits hl ha hc hd h1 h2
    (h.cheap_compatible hq hb (List.mem_filter.mp he).2))
end Instance.TrailSystem
end ConstrainedForest
