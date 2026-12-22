import ConditionalPair
/-! One remaining arrival has a directly checkable success estimate. Zero arrivals always leave the parent free. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {m : Branch I.n → Law (Draw I)} {G : FG.Graph I.Cut}
    {b : Law (List (Link I))} {xs es : List (Link I)} {x : Draw I}
    {p w z : Rat} {D : Branch I.n → Book I.n}

variable {l : Law (Draw I)} {Z : I.Cut} {t : Rat}

theorem arrivals_append (xs es : List (Link I)) (A : I.Cut) :
    arrivals (xs++es) A = arrivals xs A+arrivals es A := rs_append _ _ _

theorem few_chance (hl : q.Legal) (hs : Promised q m p G) (hg : Escapes q G 1)
    (he : arrivals xs q.top ≤ 1) : p ≤ chance q m xs := by
  apply hs.few hl hg
  have hh := occupied_arrivals xs hl
  rw [←occupied_size] at hh
  exact Rat.natCast_le_natCast.mp (Rat.le_trans hh he)

theorem binary_zero (hl : q.Legal) (hv : (m v).Valid)
    (hu : ∀ x, (m v).Occurs x → x.full.length ≤ 1)
    (hs : Promised q m p G) (hg : Escapes q G 1)
    (he : arrivals xs q.top=0) : p ≤ withParent q m v xs := by
  apply hv.lower
  intro i hi
  apply few_chance hl hs hg
  rw [arrivals_append,he,Rat.zero_add]
  exact Rat.le_trans (arrival_length _ _) (Rat.natCast_le_natCast.mpr (hu _ ⟨i,hi,rfl⟩))

def OpenPairs (q : Branch I.n) (v : Branch I.n) (m : Branch I.n → Law (Draw I))
    (G : FG.Graph I.Cut) (Z : I.Cut) (t : Rat) :=
  ∀ W ∈ q.kids, W ≠ Z → ∃ A ∈ q.kids, ∃ B ∈ q.kids,
    Adj G A B ∧ A ≠ W ∧ B ≠ W ∧ hitProb q (m v) A+hitProb q (m v) B ≤ 1-t

theorem binary_one (hl : q.Legal) (hq : (m q).Valid) (hv : (m v).Valid) (hp : 0 ≤ p)
    (hs : Promised q m p G) (hg : OpenPairs q v m G Z t)
    (hz : Z ∈ q.kids) (he : arrivals xs q.top=1) (ha : attached xs q Z=false) :
    p*t ≤ withParent q m v xs := by
  have HH : (occupiedKids q xs).length ≤ 1 := by
    have hh := occupied_arrivals xs hl
    rw [←occupied_size,he] at hh
    exact Rat.natCast_le_natCast.mp hh
  have he' : ∃ W ∈ q.kids, W ≠ Z ∧ ∀ A ∈ occupiedKids q xs, A=W := by
    cases hk : occupiedKids q xs with
    | nil =>
      obtain ⟨W,hw,hn⟩ := hl.other hl.many hz
      exact ⟨W,hw,hn,fun _ hh => by contradiction⟩
    | cons W U =>
      rw [hk,List.length_cons] at HH
      have hh : U=[] := List.eq_nil_of_length_eq_zero (by omega)
      subst U
      have hw : W ∈ occupiedKids q xs := by simp [hk]
      obtain ⟨hw,ht⟩ := List.mem_filter.mp hw
      exact ⟨W,hw,fun he => Bool.noConfusion (ha.symm.trans (he ▸ ht)),
        fun _ hh => List.mem_singleton.mp hh⟩
  obtain ⟨W,hw,hn,hh⟩ := he'
  obtain ⟨A,hA,B,hB,hg',h1,h2,hf⟩ := hg W hw hn
  exact pair_after_parent hq hv hp hs hg'
    (absent_attached hA (fun hx => h1 (hh A hx)))
    (absent_attached hB (fun hx => h2 (hh B hx))) hf
end ConstrainedForest.Instance.TrailSystem
