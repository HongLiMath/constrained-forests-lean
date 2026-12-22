import CopyGraph
import Event
/-! Clear denominators in the proof of the rectangle cost estimate only. -/
set_option autoImplicit false
namespace ConstrainedForest.Rect
variable {α : Type} (P : List α) (x y : α → Nat) (c w : α → Rat)

variable {P x y c w} {a p : α} {S T : List α} {k n i j : Nat}

theorem decimal {p : Rat} (hp : 0 ≤ p) : (p.num.toNat:Rat)=p*(p.den:Rat) := by
  have he := Rat.num_divInt_den p
  rw [Rat.divInt_eq_div,Rat.intCast_natCast] at he
  rw [← Rat.intCast_natCast p.num.toNat,Int.toNat_of_nonneg (Rat.num_nonneg.mpr hp)]
  exact ((congrArg (fun x => x*(p.den:Rat)) he.symm).trans
    (Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr p.den_pos)))).symm

theorem multiplicities (hw : ∀ p ∈ P, 0 ≤ w p) :
    ∃ k : Nat, 0 < k ∧ ∃ S : List α, (∀ p ∈ S, p ∈ P) ∧
    ∀ f : α → Rat, rs S f = 3*(k:Rat)*rs P (fun p => w p*f p) := by
  induction P with
  | nil => exact ⟨1,by decide,[],by simp,by simp⟩
  | cons a P ih =>
    have ha := decimal (hw a List.mem_cons_self)
    obtain ⟨k,hk,S,hs,he⟩ := ih (fun p hp => hw p (List.mem_cons_of_mem _ hp))
    refine ⟨k*(w a).den,Nat.mul_pos hk (w a).den_pos,
      List.replicate (3*k*(w a).num.toNat) a ++ S.flatMap (List.replicate (w a).den),?_,?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with ht|ht
      · rw [(List.mem_replicate.mp ht).2];exact List.mem_cons_self
      · obtain ⟨u,hu,hv⟩ := List.mem_flatMap.mp ht
        rw [(List.mem_replicate.mp hv).2]
        exact List.mem_cons_of_mem _ (hs _ hu)
    · intro f
      rw [rs_append,rs_copies,rs_flat,rs_cons]
      simp only [rs_copies,Rat.natCast_mul,Rat.natCast_ofNat,ha]
      rw [rs_smul,he]
      grind

theorem indexed (S : List α) (f : α → Rat) :
    rs (List.finRange S.length) (fun i => f (S.get i)) = rs S f := by
  have h : (List.finRange S.length).map S.get = S := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [List.getElem_finRange]
  rw [← rs_map,h]
end ConstrainedForest.Rect
