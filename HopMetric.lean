import Restricted
/-! Unit graph metrics and their one-point unions. An exact predecessor
on every nonempty route suffices to reconstruct geodesics. -/
set_option autoImplicit false
namespace ConstrainedForest.Planar
abbrev Hop (V : Type) := V → V → Nat
abbrev Drawing := (V : Type) → (V → V → Prop) → Prop
def adj {V : Type} (d : Hop V) (x y : V) := d x y = 1
def FiniteList (V : Type) := ∃ xs : List V, ∀ a : V, a ∈ xs

structure Unit {V : Type} (d : Hop V) : Prop where
  diag : ∀ x, d x x = 0
  sep : ∀ {x y}, d x y = 0 → x=y
  symm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y+d y z
  pred : ∀ x y, x ≠ y → ∃ z, d x z+1=d x y ∧ adj d z y

structure Plane (π : Drawing) {V : Type} (d : Hop V) : Prop extends Unit d where
  finite : FiniteList V
  planar : π V (adj d)

variable {U V : Type}
def Wedge (a : U) (b : V) := {z : U × V // z.1 = a ∨ z.2 = b}

variable {a : U} {b : V} {d : Hop U} {e : Hop V}
namespace Wedge
def L (x : Wedge a b) := x.val.1
def R (x : Wedge a b) := x.val.2
theorem side (x : Wedge a b) : x.L = a ∨ x.R = b := x.property
theorem ext {x y : Wedge a b} (hl : x.L = y.L) (hr : x.R = y.R) : x=y :=
  Subtype.ext (Prod.ext hl hr)
def inL (a : U) (b : V) (x : U) : Wedge a b := ⟨(x,b),.inr rfl⟩
def inR (a : U) (b : V) (x : V) : Wedge a b := ⟨(a,x),.inl rfl⟩

def dist (d : Hop U) (e : Hop V) : Hop (Wedge a b) :=
  fun x y => d x.L y.L + e x.R y.R
def joined (f : U → U → Prop) (g : V → V → Prop) (x y : Wedge a b) :=
  (f x.L y.L ∧ x.R = y.R) ∨ (x.L = y.L ∧ g x.R y.R)

theorem finite (h : FiniteList U) (g : FiniteList V) : FiniteList (Wedge a b) := by
  obtain ⟨xs,hx⟩ := h
  obtain ⟨ys,hy⟩ := g
  refine ⟨xs.map (inL a b) ++ ys.map (inR a b),fun x => ?_⟩
  rcases x.side with hl|hr
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨x.R,hy _,ext hl.symm rfl⟩)
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨x.L,hx _,ext rfl hr.symm⟩)

theorem stepL (h : Unit d) (g : Unit e) (x y : Wedge a b) (hy : y.R=b) (ne : x.L ≠ y.L) :
    ∃ z : Wedge a b, dist d e x z+1=dist d e x y ∧ adj (dist d e) z y := by
  obtain ⟨u,hu,hv⟩ := h.pred _ _ ne
  refine ⟨inL a b u,?_,?_⟩
  · change d x.L u+e x.R b+1 = d x.L y.L+e x.R y.R
    rw [hy]; omega
  · change d u y.L+e b y.R = 1
    rw [hy,g.diag,Nat.add_zero]; exact hv
theorem stepR (h : Unit d) (g : Unit e) (x y : Wedge a b) (hy : y.L=a) (ne : x.R ≠ y.R) :
    ∃ z : Wedge a b, dist d e x z+1=dist d e x y ∧ adj (dist d e) z y := by
  obtain ⟨u,hu,hv⟩ := g.pred _ _ ne
  refine ⟨inR a b u,?_,?_⟩
  · change d x.L a+e x.R u+1 = d x.L y.L+e x.R y.R
    rw [hy]; omega
  · change d a y.L+e u y.R = 1
    rw [hy,h.diag,Nat.zero_add]; exact hv

theorem unit (h : Unit d) (g : Unit e) : Unit (dist (a:=a) (b:=b) d e) := by
  constructor
  · intro x; simp [dist,h.diag,g.diag]
  · intro x y he; unfold dist at he; exact ext (h.sep (by omega)) (g.sep (by omega))
  · intro x y; rw [dist,dist,h.symm x.L,g.symm x.R]
  · intro x y z
    have := h.tri x.L y.L z.L
    have := g.tri x.R y.R z.R
    unfold dist; omega
  · intro x y ne
    rcases y.side with hl|hr
    · by_cases h1 : x.R=y.R
      · have h2 : x.L ≠ y.L := fun he => ne (ext he h1)
        exact stepL h g x y (h1.symm.trans (x.side.resolve_left (fun he => h2 (he.trans hl.symm)))) h2
      · exact stepR h g x y hl h1
    · by_cases h1 : x.L=y.L
      · have h2 : x.R ≠ y.R := fun he => ne (ext h1 he)
        exact stepR h g x y (h1.symm.trans (x.side.resolve_right (fun he => h2 (he.trans hr.symm)))) h2
      · exact stepL h g x y hr h1

theorem graph (h : Unit d) (g : Unit e) :
    adj (dist (a:=a) (b:=b) d e) = joined (adj d) (adj e) := by
  funext x y
  apply propext
  unfold adj dist joined
  constructor
  · intro he
    by_cases hx : d x.L y.L = 0
    · exact .inr ⟨h.sep hx,by omega⟩
    · exact .inl ⟨by omega,g.sep (by omega)⟩
  · rintro (⟨he,hx⟩ | ⟨hx,he⟩)
    · rw [he,hx,g.diag]
    · rw [he,hx,h.diag]
end Wedge

/-- Standard closure of planar graphs under a vertex sum. -/
def OneSum (π : Drawing) := ∀ {A B : Type} (a : A) (b : B) {f : A → A → Prop} {g : B → B → Prop},
    π A f → π B g → π (Wedge a b) (Wedge.joined f g)
theorem Plane.join {π : Drawing} (h : Plane π d) (g : Plane π e) (hs : OneSum π) :
    Plane π (Wedge.dist (a:=a) (b:=b) d e) := by
  refine ⟨Wedge.unit h.toUnit g.toUnit,Wedge.finite h.finite g.finite,?_⟩
  rw [Wedge.graph h.toUnit g.toUnit]
  exact hs a b h.planar g.planar
end ConstrainedForest.Planar
