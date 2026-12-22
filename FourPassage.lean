import FourRanks
/-! On an unbroken arc a path of surviving types can shift only once, from its left hue to its right hue. -/
set_option autoImplicit false
namespace ConstrainedForest.FourWay
open Paint
variable {α : Type} {R : Leg α → Prop} {x y z : α} {es : List (Leg α)} {b c : Bool}

namespace Types
variable {P Q T : Types}
theorem forward.trans (ha : P.forward Q) (hb : Q.forward T) : P.forward T :=
  ⟨fun b h => hb.1 b (ha.1 b h),fun b h => ha.2 b (hb.2 b h)⟩

theorem clean_step (_hs : P.limited) (ht : Q.limited) (he : P.forward Q)
    (hl : P.left b=true) (hr : Q.right c=true) :
    ink P.tone Q.tone + ink Q.tone (rColor c)=ink P.tone (rColor c) := by
  by_cases hq : Q.opened
  · rw [Q.unique_right hr hq ht,ink_same,Rat.add_zero]
  have hp : ¬P.opened := mt (P.forward_open Q he) hq
  rw [P.unique_left hl hp,Q.unique_left (he.1 b hl) hq,ink_same,Rat.zero_add]

theorem clean_start (hs : P.limited) (hl : P.left b=true) (hr : P.right c=true) :
    ink (lColor b) P.tone+ink P.tone (rColor c) = ink (lColor b) (rColor c) := by
  by_cases hh : P.opened
  · rw [P.unique_right hr hh hs,ink_same,Rat.add_zero]
  rw [P.unique_left hl hh,ink_same,Rat.zero_add]
end Types

variable (F : α → Types)
theorem clean_walk (h : Walk R x es y) (hs : (F x).limited)
    (ht : ∀ e ∈ es, (F e.y).limited) (hh : rs es (faults F)<1) :
    (F x).forward (F y) ∧ ∀ b c, (F x).left b=true → (F y).right c=true →
      changes es (tones F)+ink (tones F y) (rColor c)=ink (tones F x) (rColor c) := by
  induction h with
  | nil =>
    refine ⟨⟨fun _ h => h,fun _ h => h⟩,?_⟩
    intro b c _ _
    rw [changes,rs_nil,Rat.zero_add]
  | @cons e es z _ _ ih =>
    rw [rs_cons] at hh
    have hu := (show ∀ a b : Rat, 0≤a → 0≤b → a+b<1 → a<1 ∧ b<1 by intros;grind)
      _ _ (faults_nn F e) (fault_sum F es) hh
    have hv := ht _ List.mem_cons_self
    have hg : (F e.x).forward (F e.y) := Types.progress _ _ hu.1
    obtain ⟨hw,hc⟩ := ih hv (fun _ h => ht _ (List.mem_cons_of_mem _ h)) hu.2
    refine ⟨hg.trans hw,?_⟩
    intro b c hl hr
    change line (tones F) e+changes es (tones F)+_=_
    rw [Rat.add_assoc,hc b c (hg.1 b hl) hr]
    exact Types.clean_step hs hv hg hl (hw.2 c hr)

theorem ideal_walk (h : Walk R x es y) (hs : (F x).limited)
    (ht : ∀ e ∈ es, (F e.y).limited) (hh : rs es (faults F)<1)
    (hl : (F x).left b=true) (hr : (F y).right c=true) :
    ink (lColor b) (tones F x)+changes es (tones F)+ink (tones F y) (rColor c) =
      ink (lColor b) (rColor c) := by
  obtain ⟨hh,hc⟩ := clean_walk F h hs ht hh
  rw [Rat.add_assoc,hc b c hl hr]
  exact Types.clean_start hs hl (hh.2 c hr)
end ConstrainedForest.FourWay
