import SplitStep
/-! One simultaneous scan per scale suffices. Equal counts certify absence of every weak cut. -/
set_option autoImplicit false
namespace ConstrainedForest.Cuts
open Planar BSet FG Strata
variable {n : Nat} {P A B D : Mask n} {V S U W : List (Mask n)} {G : FG.Graph (Mask n)}
    {L R : Book n} {p e t : Rat} {w : Mask n → Mask n → Rat} {h : Mask n → Rat}
    {tip ok : Mask n → Prop} {rule : Branch n → Prop} {q : Branch n} {k : Nat}

variable {z b : Rat} {K : Nat}

variable {a : Nat → Rat} {j : Nat} {r : Branch n}

theorem split_growth (L : Book n) (h : Mask n → Rat) (t : Rat) :
    L.length ≤ (L.flatMap (splitOnce h t)).length ∧
      ((L.flatMap (splitOnce h t)).length=L.length → ∀ r ∈ L, weakSet h t r.kids=none) := by
  induction L with
  | nil => simp
  | cons q L ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    have hs := split_length (h:=h) (q:=q) (t:=t)
    constructor
    · omega
    · intro he r hr
      rcases List.mem_cons.mp hr with rfl|hx
      · exact hs.2 (by omega)
      · exact ih.2 (by omega) _ hx

def levels (h : Mask n → Rat) (a : Nat → Rat) (q : Branch n) : Nat → Book n
  | 0 => [q]
  | j+1 => (Strata.splice q.top (levels h a q j) (splitOnce h (a (j+1)))).take q.kids.length

def levelStable (h : Mask n → Rat) (a : Nat → Rat) (q : Branch n) (j : Nat) :=
  decide ((levels h a q (j+1)).length=(levels h a q j).length)

def Stage (h : Mask n → Rat) (a : Nat → Rat) (K : Nat) (q : Branch n) (j : Nat) :=
  Layout (fun A => A ∈ q.kids) (Capped q.p K (bounded h (a j))) q.top (levels h a q j)

theorem Stage.advance (hs : Stage h a K q j) (hl : q.Legal) (ha : a j ≤ a (j+1)) :
    Stage h a K q (j+1) ∧ (levels h a q j).length ≤ (levels h a q (j+1)).length ∧
    (levelStable h a q j=true → ∀ r ∈ levels h a q j, weakSet h (a (j+1)) r.kids=none) := by
  unfold Stage at hs
  have hw : ∀ A, bounded h (a j) A → bounded h (a (j+1)) A :=
    fun _ he => Rat.le_trans he (price_add Rat.le_refl ha)
  have hf : ∀ r ∈ levels h a q j,
      Layout (fun A => A ∈ r.kids) (Capped q.p K (bounded h (a (j+1))))
        r.top (splitOnce h (a (j+1)) r) := by
    intro r hr
    obtain ⟨_,hd,hc⟩ := hs.member _ hr
    exact split_capped hd ⟨hc.price,hc.bound,hw _ hc.parent,fun _ hx => hw _ (hc.children _ hx)⟩
  obtain ⟨hh,he⟩ := hs.local_splice hl.toDivision hf
  have hr : Refinement q (Strata.splice q.top (levels h a q j) (splitOnce h (a (j+1)))) :=
    Layout.change hh (fun _ _ hu => hu.price)
  have hle := hr.count hl
  unfold Branch.k at hle
  have hlt := (show ∀ x y : Rat, x ≤ y-1 → x < y by intros; grind) _ _ hle
  have hx : levels h a q (j+1) =
      Strata.splice q.top (levels h a q j) (splitOnce h (a (j+1))) := by
    rw [levels,List.take_of_length_le (Nat.le_of_lt (Rat.natCast_lt_natCast.mp hlt))]
  have hs' : (levels h a q (j+1)).length =
      ((levels h a q j).flatMap (splitOnce h (a (j+1)))).length := by
    have hh' := he (fun _ => 1)
    rw [rs_const,rs_const,Rat.mul_one,Rat.mul_one] at hh'
    rw [hx]
    exact_mod_cast hh'
  have hv := split_growth (levels h a q j) h (a (j+1))
  exact ⟨by unfold Stage; rw [hx]; exact hh,by rw [hs'];exact hv.1,fun hx => hv.2 (hs'.symm.trans (of_decide_eq_true hx))⟩
end ConstrainedForest.Cuts
