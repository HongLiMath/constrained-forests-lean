import CheapPair
/-! Probabilities of hitting each child under a single external draw. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

def hitProb (l : Law (Draw I)) (A : I.Cut) := l.event fun x => attached x.full q A
def withParent (m : Branch I.n → Law (Draw I)) (v : Branch I.n) (xs : List (Link I)) :=
  (m v).mean fun x => chance q m (xs++x.full)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {m : Branch I.n → Law (Draw I)} {G : FG.Graph I.Cut}
    {b : Law (List (Link I))} {xs es : List (Link I)} {x : Draw I}
    {p w z : Rat} {D : Branch I.n → Book I.n}

variable {l : Law (Draw I)} {Z : I.Cut} {t : Rat}

theorem hit_nn (hl : l.Valid) : Nonnegative q.kids (hitProb q l) :=
  fun _ _ => hl.lower fun _ _ => ind_nonneg _

theorem arrival_length (A : I.Cut) (xs : List (Link I)) : arrivals xs A ≤ (xs.length:Rat) := by
  have hh := rs_mono (xs:=xs) (fun e _ => ind_le (e.across A))
  rw [rs_const,Rat.mul_one] at hh
  exact hh

theorem hit_total (hl : l.Valid) (hq : q.Legal) (hh : ∀ x, l.Occurs x → x.full.length ≤ 1) :
    rs q.kids (hitProb q l) ≤ 1 := by
  change rs q.kids (fun A => l.mean fun x => ind (attached x.full q A)) ≤ _
  rw [←mean_sum l q.kids (fun x A => ind (attached x.full q A))]
  apply hl.upper
  intro i hi
  exact Rat.le_trans (occupied_arrivals i.val.full hq)
    (Rat.le_trans (arrival_length _ _) (Rat.natCast_le_natCast.mpr (hh _ ⟨i,hi,rfl⟩)))

theorem Tickets.hit_bound (u' : H.Tickets d M v w l) (hw : 0 ≤ w)
    (h : H.Placed d y) (hm : H.Ready M) (q : Branch I.n) (A : I.Cut) :
    hitProb q l A ≤ (1+w)*H.reachMass d M q A := by
  have hx := u'.loads (entryAt q A) (fun _ _ => ind_nonneg _)
  apply Rat.le_trans (u'.valid.mono (g:=fun x => rs x.full (entryAt q A))
    (fun i _ => any_count i.val.full _))
  apply Rat.le_trans hx
  apply Rat.mul_le_mul_of_nonneg_left _ (Rat.add_nonneg (by decide +kernel) hw)
  exact rs_restrict _ (fun _ he => Rat.mul_nonneg (rate_nn h hm he) (ind_nonneg _))

theorem Tickets.binary (u' : H.Tickets d M v w l) (hk : v.kids.length=2)
    (hx : l.Occurs x) : x.full.length ≤ 1 := by
  have he := u'.size _ hx
  rw [Branch.k,hk] at he
  have hh : (x.full.length:Rat) ≤ 1 := by
    change (x.full.length:Rat)+1=2 at he
    grind
  exact Rat.natCast_le_natCast.mp hh
end ConstrainedForest.Instance.TrailSystem
