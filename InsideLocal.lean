import ClosedChildren
/-! Exactly the original local links with both ends in a child union are owned by its restriction. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (q : Branch I.n)

variable {H d M q} {r : Branch I.n} {A B C : I.Cut} {e : Link I}
    {s : I.Site} {y : I.Point} {L : Book I.n} {U V : Position I}
    {G T : FG.Graph I.Cut} {v : FG.Edge I.Cut} {t p j w : Rat}
    {g : FG.Edge I.Cut → Link I} {xs : List (Link I)}

theorem owns_union (hl : q.Legal) (hu : InSet q.kids U) (x y : Node I.n) :
    (q.restrictTo U).owns x y = (q.owns x y && Strata.both (unite U) x y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Branch.restrictTo,Branch.owns,Strata.both,Bool.and_eq_true,Bool.not_eq_true',
    List.any_eq_false]
  constructor
  · rintro ⟨⟨hx,hy⟩,he⟩
    have hs := up_sub (unite_sub (fun _ ha => hl.below _ (hu _ ha)))
    refine ⟨⟨⟨hs _ hx,hs _ hy⟩,?_⟩,hx,hy⟩
    intro A ha
    intro hh
    obtain ⟨B,hb,hx'⟩ := up_unite.mp hx
    have hh' := hl.one ha (hu _ hb) hh.1 hx'
    have ha' : A ∈ U := hh'.symm ▸ hb
    exact he A ha' hh
  · rintro ⟨⟨_,he⟩,hh⟩
    exact ⟨hh,fun _ ha => he _ (hu _ ha)⟩

theorem restricted_iff (M : Engine I) (hl : q.Legal) (hu : InSet q.kids U) (e : Link I) :
    e.localAt (q.restrictTo U) = (e.localAt q && (ends M).within (unite U) e) := by
  rw [Link.localAt,owns_union hl hu]
  change (e.localAt q && _) = _
  cases he : e.localAt q with
  | false => rfl
  | true =>
    obtain ⟨hx,hy,_⟩ := end_info M hl he
    rw [hx,hy]
    rfl

theorem inner_stock (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (hl : q.Legal) (hu : InSet q.kids U) :
    (ends M).internal (H.localList d M q) (Link.rate H) (unite U) =
      Strata.load (H.market d M) (q.restrictTo U) := by
  rw [←local_load,Ends.internal,localList,localList,rs_filter,rs_filter]
  apply rs_congr
  intro e _
  rw [restricted_iff M hl hu]
  cases e.localAt q <;> cases (ends M).within (unite U) e <;> simp
end ConstrainedForest.Instance.TrailSystem
