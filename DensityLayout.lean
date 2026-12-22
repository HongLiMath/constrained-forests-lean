import UniformDensity
/-! Perturbed local maximum density is preserved with a uniform rank budget through all contractions. -/
set_option autoImplicit false
namespace ConstrainedForest.Cuts
open Planar BSet FG Strata
variable {n : Nat} {P A B D : Mask n} {V S U W : List (Mask n)} {G : FG.Graph (Mask n)}
    {L R : Book n} {p e t : Rat} {w : Mask n → Mask n → Rat} {h : Mask n → Rat}
    {tip ok : Mask n → Prop} {rule : Branch n → Prop} {q : Branch n} {k : Nat}

variable {z b : Rat} {K : Nat}

def denseBook (w : Mask n → Mask n → Rat) (t : Rat) (q : Branch n) :=
  bottom (fun V => densest V w t) q.p q.kids.length q.kids (fun _ => [])

namespace DenseData
variable (g : DenseData P h w K z b e t)
include g
theorem floor (hd : Division P V) (hs : DenseState h K e b V)
    (hu : Selected V w t S) : 1-e ≤ density w S := by
  have ht := g.top
  rw [← hd.united,←g.union _ hd _ ⟨hd.unique,whole _⟩] at ht
  have hh := (g.system _ hd).selection_floor hu g.slope ht
  have ha := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hs.1) g.slope
  have hb := g.room
  grind

theorem step (hd : Division P V) (hs : DenseState h K e b V)
    (hu : Selected V w t S) :
    GoodDensity h w K b e t (onSet p S) ∧ DenseState h K e b (shrink V S) := by
  have hi := g.floor hd hs hu
  have h1 := account_step hd.unique hu.inside hu.many hi (g.union _ hd _ hu.inside)
  have h2 := Rat.le_trans h1 hs.2
  have hn := List.exists_mem_of_ne_nil S (by have := hu.many; intro he; rw [he] at this; contradiction)
  have hx := shrink_division hd hu.inside hn
  have ht := child_bound (g.system _ hx) (account_bound g.error h2)
    (A:=unite S) (List.mem_append.mpr (.inr (by simp)))
  have hv := Rat.le_trans ((g.system _ hd).portion_excess hu.inside) (account_bound g.error hs.2)
  refine ⟨⟨Nat.le_trans hu.inside.size hs.1,ht,hv,hi,hu.slack g.slope⟩,?_,h2⟩
  have h3 := shrink_size hd.unique hu.inside
  have h4 := hu.many
  have h5 := hs.1
  omega

theorem permits (p : Rat) : Allows (fun V => densest V w t) p P
    (DenseState h K e b) (Adequate h w p K b e t) := by
  constructor
  intro V hd hm hs
  have hu := select_spec hd.unique hm w t
  have hh := g.step (p:=p) hd hs hu
  exact ⟨hu.inside,hu.many,⟨rfl,hh.1⟩,fun _ => hh.2⟩
end DenseData

theorem dense_layout (g : DenseData q.top h w K z b e t) (hl : q.Legal)
    (hk : q.kids.length ≤ K) (hz : ∀ A ∈ q.kids, h A ≤ 2+z) :
    Layout (fun A => A ∈ q.kids) (Adequate h w q.p K b e t) q.top (denseBook w t q) :=
  (g.permits q.p).build hl.toDivision hl.many (g.initial hl.toDivision hk hz hl.many)
    (Nat.le_refl _) (fun _ ha => Layout.leaf (hl.live _ ha) ha)
#print axioms dense_layout
end ConstrainedForest.Cuts
