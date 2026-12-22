import SecondPass
/-! Separate one independent source from an additive cost or a product of permissions. -/
set_option autoImplicit false
namespace ConstrainedForest
open FG
variable {α : Type} [DecidableEq α] {V : List α} {x : α}
theorem rs_omit (hd : V.Nodup) (hx : x ∈ V) (f : α → Rat) :
    rs (without V x) f + f x = rs V f := by
  have hh := Cuts.remove_sum hd (S:=[x]) ⟨by simp,fun y hy => (List.mem_singleton.mp hy).symm ▸ hx⟩ f
  simpa [without,removePath] using hh.symm

theorem Law.mult_omit (hd : V.Nodup) (hx : x ∈ V) (f : α → Rat) :
    mult V f = mult (without V x) f * f x := by
  induction V with
  | nil => contradiction
  | cons y V ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
    by_cases he : y=x
    · subst y
      have hv : without V x=V := List.filter_eq_self.mpr fun u hu =>
        decide_eq_true (fun he => hn (he ▸ hu))
      have hb : without (x::V) x=without V x := by simp [without]
      rw [hb,hv,mult,Rat.mul_comm]
    · have hb : without (y::V) x=y::without V x := by simp [without,he]
      rw [hb,mult,mult,ih hd ((List.mem_cons.mp hx).resolve_left (Ne.symm he)),Rat.mul_assoc]
end ConstrainedForest
