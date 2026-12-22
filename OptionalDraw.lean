import ExchangeClosure
/-! A distribution with a separate idle outcome. The other labels retain their conditional probabilities. -/
set_option autoImplicit false
namespace ConstrainedForest.Law
open FG
variable {α β γ : Type} {X Y : List α} {i k : α} {q : γ}
    {m : Law β} {r : α → Law β} {ρ : Rat} {s : α → Option β}

def thin (ρ : Rat) (m : Law β) : Law (Option β) :=
  ⟨1-ρ,none⟩ :: (m.push some).times ρ

theorem thin_occurs {x : β} (h : (thin ρ m).Occurs (some x)) : m.Occurs x := by
  obtain ⟨i,hi,he⟩ := h
  rcases List.mem_cons.mp hi with rfl|hi
  · contradiction
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
  exact ⟨k,hk,Option.some.inj he⟩

theorem mean_thin (ρ : Rat) (m : Law β) (f : Option β → Rat) :
    (thin ρ m).mean f = (1-ρ)*f none + ρ*m.mean (fun x => f (some x)) := by
  change (1-ρ)*f none + ((m.push some).times ρ).mean f=_
  rw [mean_times,mean_push]

theorem Valid.thin_ok (h : m.Valid) (hp : 0 < ρ) (hu : ρ < 1) : (thin ρ m).Valid := by
  constructor
  · intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact (show ∀ a : Rat, a<1 → 0 < 1-a by intros;grind) _ hu
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact Rat.mul_pos hp ((h.push some).pos j hj)
  · rw [←mean_one,mean_thin,h.constant]
    grind

def offValue (w : β → Rat) (x : Option β) := x.elim 0 w
def offBit (w : β → Bool) (x : Option β) := x.elim false w
theorem thin_cost (m : Law β) (w : β → Rat) :
    (thin ρ m).mean (offValue w)=ρ*m.mean w := by
  rw [mean_thin]
  change (1-ρ)*0+ρ*m.mean w=_
  rw [Rat.mul_zero,Rat.zero_add]

theorem thin_event (m : Law β) (w : β → Bool) :
    (thin ρ m).event (offBit w)=ρ*m.event w := by
  rw [event,mean_thin]
  change (1-ρ)*0+ρ*m.event w=_
  rw [Rat.mul_zero,Rat.zero_add]

theorem thin_hit (h : m.Valid) :
    (thin ρ m).event (fun x => !x.isNone)=ρ := by
  rw [event,mean_thin]
  change (1-ρ)*0+ρ*m.mean (fun _ => 1)=_
  rw [h.constant,Rat.mul_zero,Rat.zero_add,Rat.mul_one]
end ConstrainedForest.Law
