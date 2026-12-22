import Matcher
/-! A subfamily of children is a division of its union.
The cut identity for that union bounds all internal pairs. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open Planar BSet Kruskal Off
variable {n : Nat} {P A : Mask n} {xs ys : List (Mask n)} {q : Branch n}

def unite (xs : List (Mask n)) : Mask n := tab fun x => xs.any fun A => A x
@[simp] theorem in_unite {x : Fin n} : unite xs x = true ↔ ∃ A ∈ xs, A x = true := by
  simp [unite]
theorem sub_unite (ha : A ∈ xs) : sub A (unite xs) :=
  fun _ hx => in_unite.mpr ⟨_,ha,hx⟩
theorem unite_sub (hs : ∀ A ∈ xs, sub A P) : sub (unite xs) P := by
  intro x hx
  obtain ⟨B,hb,he⟩ := in_unite.mp hx
  exact hs _ hb _ he
theorem unite_pair (A C : Mask n) : unite [A,C] = cup A C := by
  apply BSet.ext
  intro i
  simp [cup]
theorem Division.united (h : Division P xs) : unite xs = P :=
  BSet.ext (fun _ => ⟨unite_sub h.below _,fun hx => in_unite.mpr (h.covers _ hx)⟩)

theorem Division.limit (h : Division P xs) (hy : Subfamily xs ys) :
    Division (unite ys) ys :=
  ⟨hy.unique,fun _ ha => h.live _ (hy.incl _ ha),fun _ ha => sub_unite ha,
    fun _ hx => in_unite.mp hx, fun _ ha _ hc => h.separate _ (hy.incl _ ha) _ (hy.incl _ hc)⟩

def Branch.restrictTo (q : Branch n) (ys : List (Mask n)) : Branch n :=
  ⟨unite ys,ys,q.p⟩

theorem Branch.Legal.restrict (hl : q.Legal) (hy : Subfamily q.kids ys)
    (hn : 2 ≤ ys.length) : (q.restrictTo ys).Legal := ⟨hl.limit hy,hn⟩

theorem Branch.Legal.subset_degree (hl : q.Legal) (G : Near.Graph n) :
    2*load G q = rs q.kids (degree G) - degree G q.top := by
  have he := load_eq G hl
  unfold income excess Branch.k at he
  rw [rs_sub,rs_const] at he
  grind

theorem Branch.Legal.internal_iff (hl : q.Legal) (x y : Node n) :
    rs q.kids (fun A => ind (up A x != up A y)) = 2 ↔ q.owns x y = true := by
  rw [hl.cut]
  cases h : q.owns x y with
  | false =>
    have := ind_le (up q.top x != up q.top y)
    simp only [ind_false]
    grind
  | true =>
    obtain ⟨hx,hy⟩ := Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp h).1
    simp [hx,hy]
end ConstrainedForest.Strata
