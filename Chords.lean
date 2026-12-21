import HopMetric
/-! Parallel translates implement multiplicity in a planar arrangement.
An intercept is chosen away from finitely many earlier intercepts. -/
set_option autoImplicit false
namespace ConstrainedForest.Planar
open BSet
abbrev Mask (n : Nat) := BSet (Fin n)
abbrev Coords (n : Nat) := Fin n → Rat × Rat
abbrev Slope := Option Rat
def coord (s : Slope) (v : Rat × Rat) : Rat :=
  match s with
  | none => v.1
  | some m => v.2-m*v.1

structure Line where
  slope : Slope
  offset : Rat
def Line.sign (l : Line) (v : Rat × Rat) := decide (l.offset < coord l.slope v)
def Line.clear (l : Line) (v : Rat × Rat) := l.offset ≠ coord l.slope v

variable {n : Nat} {P : Mask n} {z : Coords n}
def Shows (P : Mask n) (z : Coords n) (X : Mask n) (l : Line) :=
  (∀ a, P a = true → l.clear (z a)) ∧
  ∀ a b, P a = true → P b = true → (l.sign (z a) != l.sign (z b)) = (X a != X b)

def Polygon (P : Mask n) (xs : List (Mask n)) :=
  ∃ z : Coords n, ∀ X ∈ xs, ∃ l : Line, Shows P z X l

theorem fresh_interval {a b : Rat} (h : a < b) (xs : List Rat) :
    ∃ c : Rat, a < c ∧ c < b ∧ c ∉ xs := by
  induction xs generalizing b with
  | nil =>
    have := twice_half (a+b)
    exact ⟨(a+b)/2,by grind,by grind,by simp⟩
  | cons x xs ih =>
    by_cases he : a < x ∧ x < b
    · obtain ⟨c,hl,hr,hc⟩ := ih he.1
      exact ⟨c,hl,lt_lt hr he.2,fun ht => (List.mem_cons.mp ht).elim (Rat.ne_of_lt hr) hc⟩
    obtain ⟨c,hl,hr,hc⟩ := ih h
    exact ⟨c,hl,hr,fun ht => (List.mem_cons.mp ht).elim
      (fun e => he (e ▸ And.intro hl hr)) hc⟩
theorem rising_bound (a : Rat) (xs : List Rat) :
    ∃ b, a < b ∧ ∀ x ∈ xs, a < x → b ≤ x := by
  induction xs with
  | nil => exact ⟨a+1,by grind,by simp⟩
  | cons x xs ih =>
    obtain ⟨b,hb,hh⟩ := ih
    by_cases he : a < x ∧ x < b
    · refine ⟨x,he.1,?_⟩
      intro r hr ht
      exact (List.mem_cons.mp hr).elim (fun e => by rw [e]; exact Rat.le_refl)
        (fun hy => Rat.le_trans (Rat.le_of_lt he.2) (hh _ hy ht))
    refine ⟨b,hb,?_⟩
    intro r hr ht
    rcases List.mem_cons.mp hr with rfl|hr
    · exact Rat.not_lt.mp (fun h => he ⟨ht,h⟩)
    exact hh _ hr ht

theorem Shows.fresh {X : Mask n} {l : Line} (h : Shows P z X l) (ys : List Rat) :
    ∃ r : Line, Shows P z X r ∧ r.offset ∉ ys := by
  obtain ⟨b,hb,he⟩ := rising_bound l.offset ((List.finRange n).map (fun a => coord l.slope (z a)))
  obtain ⟨c,hl,hr,hc⟩ := fresh_interval hb ys
  have h1 : ∀ a, l.offset < coord l.slope (z a) → c < coord l.slope (z a) :=
    fun a hv => lt_le hr (he _ (List.mem_map.mpr ⟨a,mem_all _,rfl⟩) hv)
  let m : Line := ⟨l.slope,c⟩
  have h2 : ∀ a, m.sign (z a) = l.sign (z a) := by
    intro a
    have hi : c < coord l.slope (z a) ↔ l.offset < coord l.slope (z a) :=
      ⟨lt_lt hl,h1 a⟩
    simp only [Line.sign,m,hi]
  refine ⟨m,⟨?_,?_⟩,hc⟩
  · intro a _ ee
    change c = coord l.slope (z a) at ee
    exact Rat.ne_of_lt (h1 a (by rw [← ee]; exact hl)) ee
  · intro a b ha hb
    rw [h2,h2]; exact h.2 a b ha hb

theorem realize_chords {xs : List (Mask n)} (h : ∀ X ∈ xs, ∃ l : Line, Shows P z X l) :
    ∃ ls : List Line, (ls.map Line.offset).Nodup ∧
    (∀ l ∈ ls, ∀ a, P a = true → l.clear (z a)) ∧
    ∀ a b, P a = true → P b = true →
      rs ls (fun l => ind (l.sign (z a) != l.sign (z b))) =
        rs xs (fun X => ind (X a != X b)) := by
  induction xs with
  | nil => exact ⟨[],.nil,by simp,by intros; rfl⟩
  | cons X xs ih =>
    obtain ⟨ls,hd,hc,hm⟩ := ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx))
    obtain ⟨l,hl⟩ := h X List.mem_cons_self
    obtain ⟨r,hr,hf⟩ := hl.fresh (ls.map Line.offset)
    refine ⟨r::ls,List.nodup_cons.mpr ⟨hf,hd⟩,?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact hr.1
      exact hc _ hx
    · intro a b ha hb
      rw [rs_cons,rs_cons,hr.2 a b ha hb,hm a b ha hb]
end ConstrainedForest.Planar
