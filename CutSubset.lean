import CutVolumes
/-! Reorderings, monotonicity and complements for a family of distinct children. -/
set_option autoImplicit false
namespace ConstrainedForest.Cuts
open FG
variable {α : Type} {V U W C R S : List α} {G : FG.Graph α} {x y z a b c : α}
    {w : α → α → Rat} {h : α → Rat} {e t : Rat}

theorem same_sum (hd : V.Nodup) (hu : U.Nodup) (he : ∀ a, a ∈ V ↔ a ∈ U)
    (h : α → Rat) : rs V h = rs U h :=
  Strata.coincident_sum (p:=fun _ => true) hd hu (fun a _ => he a) h

theorem same_cut (hd : V.Nodup) (hu : U.Nodup) (he : ∀ a, a ∈ V ↔ a ∈ U)
    (h : α → Rat) (w : α → α → Rat) : cut h w V = cut h w U := by
  unfold cut vol
  rw [same_sum hd hu he h,same_sum hd hu he]
  exact congrArg (rs U h - ·) (rs_congr fun _ _ => same_sum hd hu he _)

theorem whole (V : List α) : InSet V V := fun _ hx => hx
theorem one_in (hx : x ∈ V) : InSet V [x] := fun _ ha => (List.mem_singleton.mp ha).symm ▸ hx
theorem more_in (ha : x ∈ V) (hu : InSet V U) : InSet V (x::U) :=
  fun _ hh => (List.mem_cons.mp hh).elim (fun he => he.symm ▸ ha) (hu _)
theorem append_in (hu : InSet V U) (hs : InSet V S) : InSet V (U++S) :=
  fun _ hh => (List.mem_append.mp hh).elim (hu _) (hs _)

theorem Matrix.mono (m : Matrix V w) (hu : Subfamily V U) (hs : Subfamily V S)
    (hr : InSet V R) (hc : InSet V C) (h1 : InSet R U) (h2 : InSet C S) :
    vol w U S ≤ vol w R C := by
  apply Rat.le_trans (b:=vol w U C)
  · exact rs_mono fun _ ha => rs_included hs.unique h2
      (fun _ hb => m.nn _ (hu.incl _ ha) _ (hc _ hb))
  · exact rs_included hu.unique h1
      (fun _ ha => rs_nonneg fun _ hb => m.nn _ (hr _ ha) _ (hc _ hb))

namespace System
variable (s : System V h w)
include s
theorem degree (hx : x ∈ V) : 2 ≤ h x := by
  rw [←s.one hx h]
  exact s.lower _ ⟨by simp,one_in hx⟩ ⟨_,List.mem_singleton_self _⟩

omit s in
theorem cut_out (U : List α) :
    cut h w U = rs U (out h w V) + (vol w U V - vol w U U) := by
  unfold cut out vol
  rw [rs_sub]
  grind
theorem cut_sum_le (hu : Subfamily V U) : cut h w U ≤ rs U h := by
  have := s.pos hu.incl hu.incl
  unfold cut
  grind
theorem external_le (hu : Subfamily V U) : rs U (out h w V) ≤ cut h w V := by
  rw [← all_out]
  exact rs_included hu.unique hu.incl s.outer
end System
end ConstrainedForest.Cuts
