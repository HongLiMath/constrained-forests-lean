import TraceLimit
/-! Only a polynomial list of pairs of precomputed near-minimum cuts is tested. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint BSet Kruskal Strata Off
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (S : Choice I) (X : Fin 2 → I.Cut)

def inkRows := (H.smallCuts M).flatMap fun U =>
  (H.smallCuts M).flatMap fun V => H.checkInk d M (duo U V)

variable {H d M L a S X} {q r v : Branch I.n} {j k : Key I} {p : Trail I}
    {s : I.Site} {y : I.Point} {A B U V Z : I.Cut} {x z : I.Vertex}
    {b : Bool} {c : Color 2} {W C F T τ : Rat} {Q : Book I.n}

theorem inkTest (ht : I.Tested y (H.inkRows d M)) (hx : H.Marking d M X) :
    I.Tested y (H.checkInk d M X) := by
  have he : X=duo (X 0) (X 1) := by
    funext i
    have hh : i=0 ∨ i=1 := by omega
    rcases hh with rfl|rfl <;> rfl
  rw [he]
  apply ht.sub
  intro r hr
  exact List.mem_flatMap.mpr ⟨_,hx.small 0,List.mem_flatMap.mpr ⟨_,hx.small 1,hr⟩⟩

theorem need_live (hn : I.f U=true) : Live U := by
  apply Classical.byContradiction
  intro hh
  have he : U=nil := funext fun i => Bool.eq_false_iff.mpr fun hi => hh ⟨i,hi⟩
  rw [he,I.proper.empty] at hn
  contradiction

theorem need_fixed (hz : I.f H.P=false) (hs : sub U H.P) : H.need U=I.f U := by
  rw [need,if_neg (by simp [hz]),BSet.cap_eq_of_sub hs]

theorem ink_impossible {t u m r a b c p q x : Rat}
    (ht : 10000*t ≤ 1) (hu : 1000000000*u ≤ 1) (_hm : 0 ≤ m) (hr : 0 ≤ r) (hs : m+r ≤ u)
    (ha : a ≤ 2+4*t+5*u) (hb : b ≤ 2+4*t+5*u) (hc : c ≤ 2+4*t+5*u)
    (hp : p ≤ 6*m+6*t) (hq : q = a-2+(b-2)) (hx : 2*x=a+b+c)
    (hl : 4 ≤ x+10*(q+p)+r) : False := by
  grind
end ConstrainedForest.Instance.TrailSystem
