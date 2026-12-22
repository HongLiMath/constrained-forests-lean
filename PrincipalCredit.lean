import PrincipalPath
/-! Replace the generic budget for each selected green path by its own transit allowance. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem.Palette
open Paint Kruskal BSet FG FourWay Strata Off
variable {I : Instance} 
    {A : Palette I (Color 2)} {H : I.TrailSystem} {d : Table I.n}
    {p : Trail I} {q : Tile I} {j k : Key I} {y : I.Point} {v : Pin I}
    {w : (Color 2) → (Color 2) → Rat} {L : Book I.n} {a : I.Cut → Bool} {M : Engine I}
    {U : I.Cut} {D : Gates I} {n : Nat} {r : Branch I.n} {Z : Fin 2 → I.Cut}

variable {J : List (Key I)} {R : Key I → Trail I → Rat} {s : I.Site}

variable (h : A.Fits H d w) (hc : H.Placed d y) (hp : p ∈ H.G) (hq : q ∈ H.tiles d p)

def credit (A : Palette I (Color 2)) (H : I.TrailSystem) (d : Table I.n)
    (R : Key I → Trail I → Rat) (j : Key I) (p : Trail I) :=
  R j p-5*(changes (H.greenAt d j p) (A.inner j)+A.damageAt H d p j)

structure Principal (A : Palette I (Color 2)) (H : I.TrailSystem) (d : Table I.n)
    (J : List (Key I)) (R : Key I → Trail I → Rat) : Prop where
  unique : J.Nodup
  groups : ∀ j ∈ J, j ∈ H.groups d
  zero : ∀ j ∈ J, ∀ p ∈ H.G, H.green d j p≠true → R j p=0
  bound : ∀ j ∈ J, ∀ p ∈ H.G, H.green d j p=true → ∀ k, label (I:=I) p=some k →
    transit (A.inner j) A.terminal (H.parts d p) k.1 k.2 ≤
      ink (A.terminal k.1) (A.terminal k.2)+R j p

namespace Principal
variable (g : A.Principal H d J R)
include g hp

theorem zero_credit (hj : j ∈ J) (hg : H.green d j p≠true) :
    A.credit H d R j p=0 := by
  have hh : A.damageAt H d p j=0 := by
    unfold damageAt
    split
    · rfl
    simp [Bool.eq_false_iff.mpr hg]
  rw [credit,g.zero j hj p hp hg,greenAt,if_neg hg,changes,rs_nil,hh]
  decide +kernel

include hc in
theorem one_credit (hj : j ∈ J) (hg : H.green d j p=true) :
    rs J (fun k => A.credit H d R k p)=
      R j p-5*(changes (H.parts d p) (A.inner j)+A.damageAt H d p j) := by
  rw [rs_single g.unique hj,credit,greenAt,if_pos hg]
  intro k hk hn
  exact g.zero_credit hp hk (fun hh => hn (hc.own_unique hp (g.groups k hk) (g.groups j hj)
    (green_iff.mp hh).2.1 (green_iff.mp hg).2.1))

include hc in
theorem selected (hf : A.Fits H d ink) (hj : j ∈ J) (hg : H.green d j p=true)
    (hl : label (I:=I) p=some k) :
    A.score H d p ink ≤ ink (A.terminal k.1) (A.terminal k.2)+
      5*(A.total H d p+A.damage H d p)+rs J (fun j => A.credit H d R j p) := by
  rw [g.one_credit hc hp hj hg]
  have hs := hf.principal_path hc hp (g.groups j hj) hg hl
  have hu := g.bound j hj p hp hg k hl
  unfold transit at hu
  have he := rs_ge (f:=A.damageAt H d p) (fun _ _ => A.damageAt_nn _ _ _ _) (g.groups j hj)
  exact (show ∀ x a b c d e f v t : Rat, x≤a+b+c+5*(d-b) → a+b+c≤v+t → e≤f →
    x≤v+5*(d+f)+(t-5*(b+e)) by intros;grind) _ _ _ _ _ _ _ _ _ hs hu he
end Principal
end ConstrainedForest.Instance.TrailSystem.Palette
