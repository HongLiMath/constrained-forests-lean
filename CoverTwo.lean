import SafeEdges
/-! A two-element cover of all usable edges forces every other vertex to see both centers. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} [DecidableEq α] {V U W C R : List α} {G T : Graph α}
    {a b c d e w x y z : α} {k : Nat}

def Hits (V : List α) (G : Graph α) (U : List α) :=
  ∀ a ∈ V, ∀ b ∈ V, Adj G a b → a ∈ U ∨ b ∈ U

def OutsideEdge (V : List α) (G : Graph α) (k : Nat) :=
  ∀ U, Subfamily V U → U.length ≤ k →
    ∃ a ∈ V, ∃ b ∈ V, a ≠ b ∧ Adj G a b ∧ a ∉ U ∧ b ∉ U

omit [DecidableEq α] in
theorem evades_of (h : ∀ U, Subfamily V U → U.length ≤ k → Hits V G U → False) :
    Evades V G k := by
  intro U hu hn
  apply Classical.byContradiction
  intro he
  apply h U hu hn
  intro x hx y hy hxy
  exact Classical.or_iff_not_imp_left.mpr fun h1 => Classical.byContradiction fun h2 =>
    he ⟨_,hx,_,hy,hxy,h1,h2⟩

omit [DecidableEq α] in
theorem two_exhaust (hu : U.length ≤ 2) (ha : a ∈ U) (hb : b ∈ U) (hne : a ≠ b)
    (hx : x ∈ U) : x=a ∨ x=b := by
  by_cases hh : x=a ∨ x=b
  · exact hh
  have hd : [x,a,b].Nodup := by simp [hne]; grind
  have hi : InSet U [x,a,b] := by simp [InSet]; grind
  have hl := length_included hd hi
  simp at hl
  omega

theorem Intact.both_centers (h : Intact V G) (hm : 3 ≤ V.length) (hu : U.length ≤ 2)
    (hc : Hits V (safeEdges V G) U) (hx : x ∈ V) (hn : x ∉ U) (ha : a ∈ U) :
    Adj G x a := by
  obtain ⟨b,c,hb,hd,hne⟩ := h.two_neighbors hm hx
  have h1 := (hc _ hx _ hb.right (h.safe hb)).resolve_left hn
  have h2 := (hc _ hx _ hd.right (h.safe hd)).resolve_left hn
  rcases two_exhaust hu h1 h2 hne ha with rfl|rfl
  · exact hb.edge
  · exact hd.edge

theorem Intact.some_center (h : Intact V G) (hm : 3 ≤ V.length)
    (hc : Hits V (safeEdges V G) U) (hx : x ∈ V) (hn : x ∉ U) :
    ∃ a ∈ U, Adj G x a := by
  obtain ⟨a,_,he,_⟩ := h.two_neighbors hm hx
  exact ⟨a,(hc _ hx _ he.right (h.safe he)).resolve_left hn,he.edge⟩
end ConstrainedForest.FG
