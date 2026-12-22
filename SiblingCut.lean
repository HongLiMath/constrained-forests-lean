import WithoutLoad
/-! The sibling cut is the symmetric difference of the top and child cuts. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

def entryAt (A : I.Cut) (e : Link I) := ind (e.enters q && e.across A)
def reachMass (A : I.Cut) := H.spend d M (entryAt q A)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {m : Branch I.n → Law (Draw I)} {G : FG.Graph I.Cut}
    {b : Law (List (Link I))} {xs es : List (Link I)} {x : Draw I}
    {p w z : Rat} {D : Branch I.n → Book I.n}

theorem remaining_size {α : Type} [DecidableEq α] {U : List α} {X : α}
    (hd : U.Nodup) (hx : X ∈ U) : (without U X).length+1=U.length := by
  have hh := rs_omit hd hx (fun _ => 1)
  simp only [rs_const,Rat.mul_one] at hh
  exact_mod_cast hh

theorem sibling_bits (hl : q.Legal) (ha : A ∈ q.kids) (x : Node I.n) :
    up (unite (without q.kids A)) x = (up q.top x != up A x) := by
  apply Bool.eq_iff_iff.mpr
  rw [up_unite]
  constructor
  · rintro ⟨B,hb,hx⟩
    obtain ⟨hb,hn⟩ := mem_without.mp hb
    have hy : up A x=false := Bool.eq_false_iff.mpr (fun ht => hn (hl.one hb ha hx ht))
    simp [hy,up_sub (hl.below _ hb) _ hx]
  · intro he
    have hs := up_sub (hl.below _ ha) x
    have ht : up q.top x=true ∧ up A x=false := by grind
    have hh := ht.1
    rw [←hl.united] at hh
    obtain ⟨B,hb,hx⟩ := up_unite.mp hh
    exact ⟨B,mem_without.mpr ⟨hb,fun he =>
      Bool.noConfusion (ht.2.symm.trans (he ▸ hx))⟩,hx⟩

theorem sibling_identity (hl : q.Legal) (ha : A ∈ q.kids) (e : Link I) :
    2*entryAt q A e + ind (e.across (unite (without q.kids A))) =
      ind (e.across q.top)+ind (e.across A) := by
  simp only [entryAt,Link.enters,Link.across,sibling_bits hl ha]
  cases up q.top e.src <;> cases up q.top e.dst <;> cases up A e.src <;>
    cases up A e.dst <;> decide +kernel

theorem crossing_identity (hl : q.Legal) (ha : A ∈ q.kids) (e : Link I) :
    ind (e.localAt q)*ind (e.across A)+entryAt q A e=ind (e.across A) := by
  by_cases he : e.across A=true
  · cases ht : e.enters q with
    | true => simp [entryAt,ht,he,e.entry_unowned ht]
    | false =>
      have h1 := up_sub (hl.below _ ha) e.src
      have h2 := up_sub (hl.below _ ha) e.dst
      have hh : e.localAt q=true := by
        unfold Link.across at he
        unfold Link.enters at ht
        simp only [Link.localAt,Branch.owns,Strata.both,Bool.and_eq_true,Bool.not_eq_true',
          List.any_eq_false]
        refine ⟨by grind,?_⟩
        intro B hb ht'
        have hn : A ≠ B := by intro h; subst B;grind
        have hw : up A e.src ≠ true := fun hx => hn (hl.one ha hb hx ht'.1)
        have hy : up A e.dst ≠ true := fun hx => hn (hl.one ha hb hx ht'.2)
        grind
      simp [entryAt,ht,he,hh]
  · simp [entryAt,Bool.eq_false_iff.mpr he]
end ConstrainedForest.Instance.TrailSystem
