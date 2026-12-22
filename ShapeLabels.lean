import FigureLeaf
/-! The label list includes every safe directed pair and every allowable singleton. Duplicate labels retain separate mass. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (q : Branch I.n)

abbrev Request (I : Instance) := Position I × Bool

def requests (G : FG.Graph I.Cut) : List (Request I) :=
  if 3 ≤ q.kids.length then
    (safeEdges q.kids G).map (fun v => (release I v.1 v.2,true)) ++
    (q.kids.filter (fun A => linked (without q.kids A) (induced (without q.kids A) G))).map
      (fun A => ([A],false))
  else []

def Permitted (G : FG.Graph I.Cut) (b : Request I) :=
  Pendant q.kids G b.1 ∧ (b.2=true → I.f (unite b.1)=false)
def Enabling (G : FG.Graph I.Cut) :=
  ∀ A B, Adj G A B → Compatible I A B

variable {H d M q} {r : Branch I.n} {A B C : I.Cut} {e : Link I}
    {s : I.Site} {y : I.Point} {L : Book I.n} {U V : Position I}
    {G T : FG.Graph I.Cut} {v : FG.Edge I.Cut} {t p j w : Rat}
    {g : FG.Edge I.Cut → Link I} {xs : List (Link I)}

variable {b : Request I}
theorem requests_pair (hl : q.Legal) (hm : 3 ≤ q.kids.length)
    (he : Adj (safeEdges q.kids G) A B) : (release I A B,true) ∈ requests q G := by
  rw [requests,if_pos hm]
  have hu := (safe_iff hl.unique).mp he
  exact List.mem_append.mpr (.inl (List.mem_map.mpr
    ⟨(A,B),generated.mpr ⟨hu.left,hu.right,(safe_test hl.unique hu.left hu.right).mpr hu⟩,rfl⟩))

theorem requests_single (hp : Intact q.kids G) (hm : 3 ≤ q.kids.length) (ha : A ∈ q.kids) :
    ([A],false) ∈ requests q G := by
  rw [requests,if_pos hm]
  exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨A,List.mem_filter.mpr
    ⟨ha,(join_test (without_sub hp.unique A).unique G).mpr (hp.delete _ ha)⟩,rfl⟩))

theorem requests_length (q : Branch I.n) (G : FG.Graph I.Cut) :
    (requests q G).length ≤ q.kids.length*q.kids.length+q.kids.length := by
  rw [requests]
  split
  · rw [List.length_append,List.length_map,List.length_map]
    refine Nat.add_le_add ?_ (List.length_filter_le ..)
    unfold safeEdges generate
    apply length_flat_bound
    intro A _
    rw [List.length_map]
    exact List.length_filter_le ..
  · exact Nat.zero_le _

theorem requests_bound (q : Branch I.n) (G : FG.Graph I.Cut) (hl : q.Legal) :
    ((requests q G).length:Rat) ≤ 2*q.k*q.k := by
  have h1 := Rat.natCast_le_natCast.mpr (requests_length q G)
  rw [Rat.natCast_add,Rat.natCast_mul] at h1
  have hk := hl.arity_ge
  have hh := Rat.mul_le_mul_of_nonneg_right hk (show 0 ≤ q.k by grind)
  unfold Branch.k at *
  grind
end ConstrainedForest.Instance.TrailSystem
