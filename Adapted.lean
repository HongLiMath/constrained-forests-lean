import MissAffine
/-! Affine operations for finite independent sources. -/
set_option autoImplicit false
namespace ConstrainedForest.Law
variable {α β γ : Type} {X Y : List α} {i j : α}
    {p m e : α → Law β} {d : β} {ρ : α → Nat} {s t : α → β}
    {f g : (α → Law β) → Rat}


def Draw (X : List α) (p : α → Law β) (s : α → β) :=
  ∀ i ∈ X, (p i).Occurs (s i)
def readOut (d : β) (m : α → Law β) (i : α) := (m i).headVal d

theorem Valid.first {v : Law β} (h : v.Valid) (d : β) : v.Occurs (v.headVal d) := by
  cases v with
  | nil => obtain ⟨_,ha⟩ := h.exists_outcome; contradiction
  | cons i v => exact ⟨i,List.mem_cons_self,rfl⟩

theorem Narrower.draw (h : Narrower X p m) (d : β) : Draw X p (readOut d m) :=
  fun i hi => h.support i hi _ ((h.valid i hi).first d)

variable [DecidableEq α]
namespace AffineOn

theorem const (X : List α) (c : Rat) : AffineOn (β:=β) X (fun _ => c) :=
  fun _ hm _ hi => (hm _ hi).constant c

theorem add (hf : AffineOn X f) (hg : AffineOn X g) :
    AffineOn X (fun m => f m + g m) := by
  intro m hm i hi
  rw [mean_add,hf m hm i hi,hg m hm i hi]

theorem sub (hf : AffineOn X f) (hg : AffineOn X g) :
    AffineOn X (fun m => f m - g m) := by
  intro m hm i hi
  rw [mean_sub,hf m hm i hi,hg m hm i hi]

theorem scale (c : Rat) (hf : AffineOn X f) :
    AffineOn X (fun m => c*f m) := by
  intro m hm i hi
  rw [mean_smul,hf m hm i hi]

theorem sum (U : List γ) {F : γ → (α → Law β) → Rat}
    (h : ∀ k ∈ U, AffineOn X (F k)) :
    AffineOn X (fun m => rs U (fun k => F k m)) := by
  intro m hm i hi
  rw [mean_sum]
  exact rs_congr fun k hk => h k hk m hm i hi

theorem one (X : List α) (j : α) (F : β → Rat) :
    AffineOn X (fun m => (m j).mean F) :=
  fun _ hm _ hi => mean_set (hm _ hi) _ _

theorem avoidance (hd : X.Nodup) (F : α → β → Bool) :
    AffineOn X (miss X F) :=
  fun _ _ _ hi => miss_mean hd hi _ _
end AffineOn
end ConstrainedForest.Law
