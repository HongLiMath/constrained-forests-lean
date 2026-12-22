import ShrinkDivision
/-! A potential counts current degree excess plus a reserve proportional to the remaining arity. -/
set_option autoImplicit false
namespace ConstrainedForest.Cuts
open Planar BSet FG Strata
variable {n : Nat} {P A B D : Mask n} {V S U W : List (Mask n)} {G : FG.Graph (Mask n)}
    {L R : Book n} {p e t : Rat} {w : Mask n → Mask n → Rat} {h : Mask n → Rat}
    {tip ok : Mask n → Prop} {rule : Branch n → Prop} {q : Branch n} {k : Nat}

theorem remove_sum {α : Type} [DecidableEq α] {V S : List α} (hd : V.Nodup)
    (hs : Subfamily V S) (f : α → Rat) :
    rs V f=rs (removePath V S) f+rs S f := by
  have ht : (removePath V S++S).Nodup := by
    refine List.nodup_append.mpr ⟨(remove_sub hd S).unique,hs.unique,?_⟩
    intro a ha b hb he
    exact (mem_removePath.mp ha).2 (he.symm ▸ hb)
  rw [←rs_append]
  apply same_sum hd ht
  intro a
  rw [List.mem_append,mem_removePath]
  have := hs.incl a
  grind

def account (h : Mask n → Rat) (e : Rat) (V : List (Mask n)) :=
  rs V (fun x => h x-2) + (V.length:Rat)*(2*e)

theorem account_step (hd : V.Nodup) (hs : Subfamily V S) (hm : 2 ≤ S.length)
    (he : 1-e ≤ density w S) (hc : cut h w S = h (unite S)) :
    account h e (shrink V S) ≤ account h e V := by
  have hi := density_identity hm h w
  rw [hc] at hi
  have hl := congrArg (fun n : Nat => (n:Rat)) (shrink_size hd hs)
  simp only [Rat.natCast_add,Rat.natCast_ofNat] at hl
  have hh := Rat.mul_le_mul_of_nonneg_right (show 1-density w S ≤ e by grind)
    (show 0 ≤ 2*((S.length:Rat)-1) by have := cast_many hm; grind)
  have hz := congrArg (· * (2*e)) hl
  dsimp only at hz
  have hk : rs (shrink V S) (fun x => h x-2) =
      rs (removePath V S) (fun x => h x-2) + (h (unite S)-2) := by
    simp [shrink,rs_append]
  unfold account
  rw [hk,remove_sum hd hs]
  grind
theorem account_bound (he : 0 ≤ e) (hb : account h e V ≤ t) :
    rs V (fun a => h a-2) ≤ t := by
  have := Rat.mul_nonneg (Rat.natCast_nonneg (a:=V.length)) (show 0 ≤ 2*e by grind)
  unfold account at hb
  grind
end ConstrainedForest.Cuts
