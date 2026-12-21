import Chords
/-! Reading a tree of polygons as a sum of cut distances. An attachment
atom of either subtree can be represented by any element in that atom. -/
set_option autoImplicit false
namespace ConstrainedForest.Planar
open BSet
variable {n : Nat} {P : Mask n} {π : Drawing}
def agrees (xs : List (Mask n)) (x a : Fin n) := ∀ X ∈ xs, X x = X a

/-- A binary parenthesization of a tree of polygons. At an attachment,
each element lies in the attaching atom on at least one side. -/
inductive Tree (P : Mask n) : List (Mask n) → Prop where
  | cell {xs} : Polygon P xs → Tree P xs
  | glue {xs ys} {a b : Fin n} : Tree P xs → Tree P ys → P a = true → P b = true →
      (∀ x, P x = true → agrees xs x a ∨ agrees ys x b) → Tree P (xs ++ ys)
  | order {xs ys} : Tree P xs → xs.Perm ys → Tree P ys

/-- External planar partial-cube theorem for arrangements of distinct lines.
The coordinates need not be distinct. -/
def Arrangement (π : Drawing) :=
  ∀ {n : Nat} (P : Mask n) (z : Coords n) (ls : List Line),
    (ls.map Line.offset).Nodup → (∀ l ∈ ls, ∀ a, P a = true → l.clear (z a)) →
    ∃ (V : Type) (m : Hop V) (f : Fin n → V), Plane π m ∧
      ∀ a b, P a = true → P b = true →
        (m (f a) (f b):Rat) = rs ls (fun l => ind (l.sign (z a) != l.sign (z b)))

def splitDist (xs : List (Mask n)) (w : Mask n → Rat) (a b : Fin n) :=
  rs xs (fun X => w X*ind (X a != X b))
def Coding (π : Drawing) (P : Mask n) (d : Kruskal.Table n) :=
  ∃ (V : Type) (m : Hop V) (f : Fin n → V), Plane π m ∧
    ∀ a b, P a = true → P b = true → (m (f a) (f b):Rat) = d a b

variable {xs ys : List (Mask n)} {w : Mask n → Rat}
theorem agrees.zero {x a : Fin n} (h : agrees xs x a) (w : Mask n → Rat) :
    splitDist xs w x a = 0 := by
  apply rs_eq_zero
  intro X hx
  simp [h X hx]
theorem agree_image {V : Type} {m : Hop V} {f : Fin n → V} (hm : Unit m)
    (hf : ∀ x y, P x = true → P y = true → (m (f x) (f y):Rat) = splitDist xs w x y)
    {x y : Fin n} (hx : P x = true) (hy : P y = true) (he : agrees xs x y) :
    f x = f y := by
  have hh := hf x y hx hy
  rw [he.zero] at hh
  apply hm.sep
  apply Rat.natCast_inj.mp
  exact hh

theorem Coding.glue (hs : OneSum π) (h : Coding π P (splitDist xs w))
    (g : Coding π P (splitDist ys w)) {a b : Fin n}
    (ha : P a = true) (hb : P b = true)
    (hc : ∀ x, P x = true → agrees xs x a ∨ agrees ys x b) :
    Coding π P (splitDist (xs ++ ys) w) := by
  obtain ⟨U,d,f,hf,df⟩ := h
  obtain ⟨V,e,g,hg,eg⟩ := g
  have hw : ∀ x, P x = true → (f x = f a ∨ g x = g b) := fun x hx =>
    (hc x hx).imp (agree_image hf.toUnit df hx ha) (agree_image hg.toUnit eg hx hb)
  let F : Fin n → Wedge (f a) (g b) := fun x =>
    if he : P x = true then ⟨(f x,g x),hw x he⟩ else Wedge.inL _ _ (f a)
  refine ⟨_,_,F,hf.join hg hs,?_⟩
  intro x y hx hy
  simp only [F,dif_pos hx,dif_pos hy,Wedge.dist,Wedge.L,Wedge.R,Rat.natCast_add,df x y hx hy,
    eg x y hx hy,splitDist,rs_append]

theorem Polygon.code (ha : Arrangement π) (h : Polygon P xs) (k : Mask n → Nat) :
    Coding π P (splitDist xs (fun X => (k X:Rat))) := by
  obtain ⟨z,hz⟩ := h
  let copies := xs.flatMap (fun X => List.replicate (k X) X)
  have he : ∀ X ∈ copies, ∃ l, Shows P z X l := by
    intro X hx
    obtain ⟨Y,hy,hm⟩ := List.mem_flatMap.mp hx
    have := (List.mem_replicate.mp hm).2
    subst X
    exact hz _ hy
  obtain ⟨ls,hd,hc,hf⟩ := realize_chords he
  obtain ⟨V,m,f,hp,hm⟩ := ha P z ls hd hc
  refine ⟨_,_,f,hp,?_⟩
  intro a b hu hv
  rw [hm a b hu hv,hf a b hu hv]
  unfold copies splitDist
  rw [rs_flat]
  exact rs_congr (fun X _ => rs_copies X _ _)

theorem Tree.code (ha : Arrangement π) (hs : OneSum π) (h : Tree P xs) (k : Mask n → Nat) :
    Coding π P (splitDist xs (fun X => (k X:Rat))) := by
  induction h with
  | cell hh => exact hh.code ha k
  | glue _ _ hl hr he ih ig => exact ih.glue hs ig hl hr he
  | order _ hp ih =>
    obtain ⟨V,m,f,hf,hm⟩ := ih
    exact ⟨V,m,f,hf,fun a b hu hv => (hm _ _ hu hv).trans (Off.perm_rs hp _)⟩
end ConstrainedForest.Planar
