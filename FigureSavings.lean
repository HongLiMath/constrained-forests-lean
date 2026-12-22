import FigureMass
/-! An armed prescribed shape saves one full price by deleting its first link. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (q : Branch I.n)

def markDraw (P : Position I) (c : Bool) (xs : List (Link I)) : Draw I :=
  if c then ⟨xs,P,xs.tail⟩ else Draw.plain xs
@[simp] theorem mark_full (P : Position I) (c : Bool) (xs : List (Link I)) :
    (markDraw P c xs).full=xs := by cases c <;> rfl

variable {H d M q} {r : Branch I.n} {A B C : I.Cut} {e : Link I}
    {s : I.Site} {y : I.Point} {L : Book I.n} {U V : Position I}
    {G T : FG.Graph I.Cut} {v : FG.Edge I.Cut} {t p j w : Rat}
    {g : FG.Edge I.Cut → Link I} {xs : List (Link I)} 

variable {c : Bool} {i : ConstrainedForest.Outcome (List (Link I))}
theorem tail_map_eq {α β : Type} (xs : List α) (g : α → β) :
    (xs.map g).tail = xs.tail.map g := by cases xs <;> rfl

namespace Supply
variable (u : H.Supply d M q t G) (hp : Pendant q.kids G U)
    (hi : i ∈ H.figure d M q G U)
include u hp hi
theorem after_first (P : Position I) (hP : P ∈ [leftover q.kids [U],U]) :
    Joins P (kidGraph P i.val.tail) := by
  obtain ⟨g,hg,he,_⟩ := u.projected hp hi
  rw [he,tail_map_eq]
  apply hg.tail.lift
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hP
  rcases hP with rfl|rfl
  · simpa [leftover,removePath] using hp.tail_back
  · exact hp.tail_front

theorem price_saving :
    rs i.val.tail (Link.ticket H d)+q.p ≤ rs i.val (Link.ticket H d) := by
  have hs := u.figure_size hp hi
  have hm := u.legal.arity_ge
  have hi' := (u.projected hp hi).choose_spec.2.2
  cases he : i.val with
  | nil =>
    rw [he,List.length_nil] at hs
    simp at hs
    grind
  | cons e xs =>
    rw [he] at hi'
    have hx := u.ticket _ (hi' _ List.mem_cons_self)
    rw [List.tail_cons,rs_cons,Rat.add_comm _ q.p]
    exact price_add hx Rat.le_refl

theorem figure_possible (hz : c=true → I.f (unite U)=false) :
    (markDraw U c i.val).possible H d M q := by
  obtain ⟨g,hg,he,hx⟩ := u.projected hp hi
  have hh : Joins q.kids (kidGraph q.kids i.val) := he.symm ▸ hg.lift hp.shape_joined
  cases c with
  | false => exact ⟨hx,hh,fun hv => by contradiction⟩
  | true =>
    exact ⟨hx,hh,fun _ => ⟨hp.grouping,hz rfl,fun _ hm => List.mem_of_mem_tail hm,
      u.after_first hp hi,u.price_saving hp hi⟩⟩
end Supply
end ConstrainedForest.Instance.TrailSystem
