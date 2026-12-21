import Dual
import ExpansionGraph
/-! Independence of the growth and pruning requirements, exact feasibility
under joining blocks, and the single-net augmentation. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet
variable (I : Instance)

abbrev Need := I.Cut → Bool
def withNeed (f : I.Need) (p : Proper f) : Instance where
  n := I.n
  m := I.m
  left := I.left
  right := I.right
  price := I.price
  nonneg := I.nonneg
  f := f
  full := p.full
  symmetry := p.symm
  unionZero _ _ := p.union

def augment (R : List (Fin I.n)) : I.Need := fun S => I.f S || splits S R
theorem augment_proper (R : List (Fin I.n)) : Proper (I.augment R) :=
  I.proper.either (split_proper R)

def extraNet (R : List (Fin I.n)) := I.withNeed (I.augment R) (I.augment_proper R)

theorem augment_spec (R : List (Fin I.n)) (F : I.Edges) :
    (I.extraNet R).feasible F ↔
      I.feasible F ∧ ∀ u ∈ R, ∀ v ∈ R, (I.components F).cell u v = true := by
  constructor
  · intro h
    have orig : I.feasible F := by
      intro S hS
      exact h S (by change (I.f S || splits S R) = true; simp [hS])
    refine ⟨orig,?_⟩
    intro u hu v hv
    cases he : (I.components F).cell u v with
    | true => rfl
    | false =>
      let C := (I.components F).cell u
      have sp : splits C R = true :=
        splits_iff.mpr ⟨⟨u,hu,(I.components F).refl u⟩,v,hv,he⟩
      have hm := (I.components_spec F C).mp ((I.components F).stable_cell u)
      have hh := ((I.extraNet R).feasible_cuts _).mp h C hm
      change (I.f C || splits C R) = false at hh
      simp [sp] at hh
  · rintro ⟨hf,hR⟩
    rw [feasible_cuts]
    intro S hs
    change I.misses F S at hs
    have hst := (I.components_spec F S).mpr hs
    have hz := (I.feasible_cuts F).mp hf S hs
    change (I.f S || splits S R) = false
    rw [hz,Bool.false_or]
    cases he : splits S R with
    | false => rfl
    | true =>
      obtain ⟨⟨u,hu,h1⟩,v,hv,h2⟩ := splits_iff.mp he
      have := hst u v (hR u hu v hv)
      grind

theorem compressed_feasible (F H : I.Edges) :
    (I.compressed (I.components F)).feasible H ↔ I.feasible (cup F H) := by
  rw [feasible_cuts,I.feasible_cuts]
  constructor
  · intro h S hs
    obtain ⟨hF,hH⟩ := I.miss_union.mp hs
    have hc := ((I.components F).stable_rep S).mp ((I.components_spec _ _).mpr hF)
    have he := h S (by
      intro e he
      change S ((I.components F).rep (I.left e)) = S ((I.components F).rep (I.right e))
      rw [hc,hc,hH e he])
    change I.f (fun v => S ((I.components F).rep v)) = false at he
    rwa [show (fun v => S ((I.components F).rep v)) = S from funext hc] at he
  · intro h S hs
    let T := fun v => S ((I.components F).rep v)
    change I.f T = false
    apply h
    rw [I.miss_union]
    refine ⟨?_,hs⟩
    intro e he
    exact congrArg S ((I.components F).rep_eq.mpr (I.edge_connected he))

theorem quotient_crosses {B : I.Partition} {F : I.Edges}
    (hf : (I.compressed B).acyclic F) {e : Fin I.m} (he : F e = true) :
    B.cell (I.left e) (I.right e) = false := by
  obtain ⟨S,hc,_⟩ := hf e he
  cases h : B.cell (I.left e) (I.right e) with
  | false => rfl
  | true => exact False.elim (hc (congrArg S (B.rep_eq.mpr h)))

theorem quotient_zero (F : I.Edges) :
    (I.compressed (I.components F)).feasible nil ↔ I.feasible F := by
  rw [I.compressed_feasible]
  have eq : cup F nil = F := by funext v; simp [cup,nil]
  rw [eq]

theorem rate_single (B : I.Partition) (e : Fin I.m) :
    I.rate B e =
    rs (List.finRange I.n) (fun v => ind (I.act B v)*
      ind ((I.compressed B).cutBit (Proper.singleton v) e)) := rfl

theorem minimal_with_need (f : I.Need) (pf : Proper f) (B : I.Partition)
    (F : I.Edges) (h : ((I.withNeed f pf).compressed B).minimal F) :
    (I.compressed B).acyclic F :=
  ((I.withNeed f pf).compressed B).minimal_forest h

theorem compressed_cost (B : I.Partition) (F : I.Edges) :
    (I.compressed B).cost F = I.cost F := rfl

theorem degree_with_need (f : I.Need) (pf : Proper f) (B : I.Partition)
    (F : I.Edges) (A : I.Cut) :
    ((I.withNeed f pf).compressed B).activeDegree F A =
      (I.compressed B).activeDegree F A := rfl

theorem extra_active {B : I.Partition} {R : List (Fin I.n)}
    (v : Fin I.n) (h : (I.extraNet R).act B v = true) :
    I.act B v = true ∨ ∃ u ∈ R, B.rep u = v := by
  change (I.act B v || splits (B.fiber v) R) = true at h
  rcases (Bool.or_eq_true _ _).mp h with h | h
  · exact .inl h
  · obtain ⟨u,hu,hmem⟩ := (splits_iff.mp h).1
    exact .inr ⟨u,hu,B.fiber_mem.mp hmem⟩

def exceptional (B : I.Partition) (R : List (Fin I.n)) (v : Fin I.n) : Bool :=
  !(I.act B v) && R.any (fun u => decide (B.rep u = v))

theorem exception_count (B : I.Partition) (R : List (Fin I.n)) :
    mass (I.exceptional B R) ≤ rs R (fun u => ind (!(I.activeAt B u))) := by
  let f := fun (v u : Fin I.n) =>
    if B.rep u = v then ind (!(I.activeAt B u)) else 0
  have h : mass (I.exceptional B R) ≤ rs (List.finRange I.n) (fun v => rs R (f v)) := by
    apply rs_mono_fin
    intro v
    have h0 : ∀ u ∈ R, 0 ≤ f v u := by
      intro u _
      unfold f
      split
      · exact ind_nonneg _
      · exact Rat.le_refl
    cases he : I.exceptional B R v with
    | false => exact rs_nonneg h0
    | true =>
      simp [exceptional,List.any_eq_true] at he
      obtain ⟨ha,u,hu,hrep⟩ := he
      have hh := rs_ge h0 hu
      have heq : f v u = 1 := by
        have hd := I.act_rep B u
        rw [hrep,ha] at hd
        simp [f,hrep,← hd]
      rw [heq] at hh
      exact hh
  apply Rat.le_trans h
  rw [rs_swap]
  apply rs_mono
  intro u _
  rw [rs_one (a:=B.rep u) (by intro v hv; simp [f,Ne.symm hv])]
  simp [f]
  exact Rat.le_refl

end ConstrainedForest.Instance
