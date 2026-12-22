import RecordsFlat
/-! Additional terminal links at one merger, counted with their original multiplicities. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)

def sourceCut (X : I.Cut) := evaluate (H.market d M)
  (fun x y => ind (q.owns x y && (up X x != up X y)))

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

theorem sourceCut_sum (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (q : Branch I.n) (X : I.Cut) :
    H.sourceCut d M q X=rs (H.localList d M q) (fun e => e.rate H * ind (e.across X)) := by
  rw [sourceCut,←spend_eval,localList,rs_filter,spend]
  apply rs_congr
  intro e _
  dsimp only [Link.localAt,Link.across]
  rw [Planar.both]
  grind

theorem child_hit (hl : r.Legal) (ha : A ∈ r.kids)
    (hc : ∀ B ∈ r.kids, B ≠ A → Constant (verts B) X)
    (p l : Node I.n) :
    ind (hitInside r.top X p l) =
      ind (hitInside A X p l)+ind (r.owns p l && (up X p != up X l)) := by
  by_cases he : up X p=up X l
  · simp [hitInside,he]
  have h1 : Strata.both r.top p l=true ↔ Strata.both A p l=true ∨ r.owns p l=true := by
    constructor
    · intro htop
      by_cases hb : r.kids.any (fun B => Strata.both B p l)=true
      · obtain ⟨B,hmember,hboth⟩ := List.any_eq_true.mp hb
        by_cases hn : B=A
        · exact .inl (hn ▸ hboth)
        obtain ⟨hx,hy⟩ := (Bool.and_eq_true _ _).mp hboth
        cases p with
        | none => contradiction
        | some x =>
          cases l with
          | none => contradiction
          | some y => exact False.elim (he (hc B hmember hn _ (mem_verts.mpr hx) _ (mem_verts.mpr hy)))
      · right;simp [Branch.owns,htop,hb]
    · rintro (h|h)
      · obtain ⟨hx,hy⟩ := (Bool.and_eq_true _ _).mp h
        exact (Bool.and_eq_true _ _).mpr ⟨up_sub (hl.below _ ha) _ hx,up_sub (hl.below _ ha) _ hy⟩
      · exact ((Bool.and_eq_true _ _).mp h).1
  have h2 : Strata.both A p l=true → r.owns p l=true → False := fun hb ho =>
    Branch.separated ho ha ((Bool.and_eq_true _ _).mp hb).1 ((Bool.and_eq_true _ _).mp hb).2
  have ht : (up X p != up X l)=true := by simpa using he
  simp only [hitInside,ht,Bool.and_true]
  cases hx : Strata.both r.top p l <;> cases hy : Strata.both A p l <;>
    cases hz : r.owns p l <;> first | decide +kernel | grind

theorem split_inside (hl : r.Legal) (ha : A ∈ r.kids)
    (hc : ∀ B ∈ r.kids, B ≠ A → Constant (verts B) X) :
    H.internalCut d M r.top X=H.internalCut d M A X+H.sourceCut d M r X := by
  rw [internalCut,internalCut,sourceCut,←eval_add]
  congr 1
  funext x y
  exact child_hit hl ha hc x y
end ConstrainedForest.Instance.TrailSystem
