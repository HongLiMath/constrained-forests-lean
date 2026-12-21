import Affine
import IntervalDepth
/-! A lower or upper envelope selects a single affine piece on
each interval where the ordering of the list of lines is fixed. -/
set_option autoImplicit false
namespace ConstrainedForest.Piecewise
open Kruskal
def crosses (ls : List Line) := ls.flatMap (fun a => ls.map (fun b => a.cross b))
def Fixed (i : Leg Rat) (ls : List Line) : Prop :=
  ∀ a ∈ ls, ∀ b ∈ ls, Below i a b ∨ Below i b a
def Matches (i : Leg Rat) (f : Rat → Rat) (a : Line) : Prop :=
  ∀ t, On i t → f t = a.val t
def Fits (i : Leg Rat) (ls : List Line) (f : Rat → Rat) : Prop :=
  ∃ a ∈ ls, Matches i f a
def Linear (i : Leg Rat) (f : Rat → Rat) : Prop := ∃ a, Matches i f a
def most (a b : Rat) := if a ≤ b then b else a

variable {i : Leg Rat} {xs : List Rat} {ls : List Line} {a b : Line}
    {f g : Rat → Rat} {s t : Rat}

theorem crosses_length (ls : List Line) : (crosses ls).length = ls.length*ls.length := by
  have aux : ∀ as : List Line,
      (as.flatMap (fun a => ls.map (fun b => a.cross b))).length = as.length*ls.length := by
    intro as
    induction as with
    | nil => simp
    | cons a as ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.add_mul]
      omega
  exact aux _

theorem Cell.fixed (h : Cell xs i) (hs : ∀ t ∈ crosses ls, t ∈ xs) : Fixed i ls := by
  intro a ha b hb
  exact Line.compare (h.clear _ (hs _ (List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩)))

theorem Fits.linear (hf : Fits i ls f) : Linear i f := by
  obtain ⟨a,_,ha⟩ := hf; exact ⟨a,ha⟩

theorem Fits.congr (hf : Fits i ls f) (h : ∀ t, On i t → g t = f t) : Fits i ls g := by
  obtain ⟨a,ha,he⟩ := hf
  exact ⟨a,ha,fun t ht => (h t ht).trans (he t ht)⟩

theorem Fits.least (hf : Fits i ls f) (hg : Fits i ls g) (ho : Fixed i ls) :
    Fits i ls (fun t => Kruskal.least (f t) (g t)) := by
  obtain ⟨a,ha,he⟩ := hf
  obtain ⟨b,hb,hk⟩ := hg
  rcases ho a ha b hb with hl|hl
  · refine ⟨a,ha,?_⟩
    intro t ht
    dsimp only
    rw [he t ht,hk t ht,Kruskal.least,if_pos (hl _ ht)]
  · refine ⟨b,hb,?_⟩
    intro t ht
    dsimp only
    rw [he t ht,hk t ht,Kruskal.least]
    split
    next h => exact Rat.le_antisymm h (hl _ ht)
    rfl

theorem Fits.most (hf : Fits i ls f) (hg : Fits i ls g) (ho : Fixed i ls) :
    Fits i ls (fun t => Piecewise.most (f t) (g t)) := by
  obtain ⟨a,ha,he⟩ := hf
  obtain ⟨b,hb,hk⟩ := hg
  rcases ho a ha b hb with hl|hl
  · refine ⟨b,hb,?_⟩
    intro t ht
    dsimp only
    rw [he t ht,hk t ht,Piecewise.most,if_pos (hl _ ht)]
  · refine ⟨a,ha,?_⟩
    intro t ht
    dsimp only
    rw [he t ht,hk t ht,Piecewise.most]
    split
    next h => exact Rat.le_antisymm (hl _ ht) h
    rfl

theorem Fits.compare_const (hf : Fits i ls f) (ho : Fixed i ls) (hm : Line.flat s ∈ ls) :
    (∀ t, On i t → f t ≤ s) ∨ (∀ t, On i t → s ≤ f t) := by
  obtain ⟨a,ha,he⟩ := hf
  rcases ho a ha _ hm with hl|hl
  · left; intro t ht; rw [he _ ht,← Line.flat_val s t]; exact hl t ht
  · right; intro t ht; rw [he _ ht,← Line.flat_val s t]; exact hl t ht

def interpolate (i : Leg Rat) (f : Rat → Rat) : Line :=
  ⟨(f i.y-f i.x)/(i.y-i.x), f i.x - (f i.y-f i.x)/(i.y-i.x)*i.x⟩

theorem Linear.between (hf : Linear i f) (hi : i.x ≤ i.y) (ht : On i t) :
    (f i.x ≤ f t ∧ f t ≤ f i.y) ∨ (f i.y ≤ f t ∧ f t ≤ f i.x) := by
  obtain ⟨l,hl⟩ := hf
  rw [hl t ht,hl i.x ⟨Rat.le_refl,hi⟩,hl i.y ⟨hi,Rat.le_refl⟩]
  exact l.between ht
end ConstrainedForest.Piecewise
