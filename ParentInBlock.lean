import AvoidChoice
/-! If another block extends out of a child and meets it, it contains the entire parent. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}

open FG
variable {x y : Fin n} {D : Mask n} {F : Branch n → Graph (Fin n)} {e : Edge (Fin n)}


theorem Layout.encloses_child (h : Layout tip rule P L) (hq : q ∈ L) (ha : A ∈ q.kids)
    (hb : IsBlock P L B) (hx : A x=true) (hy : A y=false)
    (hu : B x=true) (hv : B y=true) : sub q.top B := by
  obtain ⟨hp,hl,_⟩ := h.member _ hq
  rcases hb with rfl|⟨r,hr,hb⟩
  · exact hp
  have hk := (h.member _ hr).2.1
  have hx' := hl.below _ ha x hx
  have hu' := hk.below _ hb x hu
  rcases h.position hq hr with he|⟨D,hd,hs⟩|⟨D,hd,hs⟩|hd
  · subst r
    have he := hl.separate _ ha _ hb x hx hu
    subst B
    exact False.elim (Bool.noConfusion (hy.symm.trans hv))
  · rw [hk.separate _ hb _ hd x hu (hs _ hx')]
    exact hs
  · have he := hl.separate _ ha _ hd x hx (hs _ hu')
    subst D
    exact False.elim (Bool.noConfusion (hy.symm.trans (hs _ (hk.below _ hb _ hv))))
  · exact False.elim (Bool.noConfusion ((hd x hx').symm.trans hu'))

theorem Joined.no_tip_cross (h : Joined u P L F) (ha : IsBlock P L A)
    (hb : IsBlock P L B) (he : e ∈ atTip u B) : straddles A e=false := by
  have hs := h.subset_block hb
  obtain ⟨hx,hy,_⟩ := on_tip he
  have hz : ZeroOn u B := by
    unfold atTip at he
    split at he
    next hm => exact flat_iff.mp hm
    contradiction
  rcases ha with rfl | ⟨q,hq,ha⟩
  · simp [straddles,hs _ hx,hs _ hy]
  have hh (ht : sub q.top B) : False :=
    (h.member _ hq).2.2.1 (fun i j hi hj => hz _ _ (ht i hi) (ht j hj))
  cases h1 : A e.1 <;> cases h2 : A e.2
  · simp [straddles,h1,h2]
  · exact False.elim (hh (h.encloses_child hq ha hb h2 h1 hy hx))
  · exact False.elim (hh (h.encloses_child hq ha hb h1 h2 hx hy))
  · simp [straddles,h1,h2]
end ConstrainedForest.Strata
