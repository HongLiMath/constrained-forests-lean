import FunctionalDegree
/-! Recursive three-coloring by deleting a low-indegree vertex.
The values at both possible incident neighbors are tested at reinsertion. -/
set_option autoImplicit false
namespace ConstrainedForest.Pointing
variable {α : Type} (f : α → α) (V : List α) (c : α → Nat)

structure ProperColor : Prop where
  range : ∀ a ∈ V, c a ≤ 2
  diff : ∀ a ∈ V, ∀ b ∈ V, a ≠ b → f a = b → c a ≠ c b
variable [DecidableEq α]
def putBack (a : α) : α → Nat :=
  let x := third (c (f a)) (c ((inbound f V a).headD a))
  fun i => if i=a then x else c i
def paint (f : α → α) : Nat → List α → α → Nat
  | 0,_ => fun _ => 0
  | k+1,W =>
    match light f W with
    | none => fun _ => 0
    | some a => putBack f W (paint f k (W.erase a)) a

variable {f V c} {a : α}
theorem reinsert (hx : light f V = some a) (h : ProperColor f (V.erase a) c) :
    ProperColor f V (putBack f V c a) := by
  have hh := third_spec (c (f a)) (c ((inbound f V a).headD a))
  constructor
  · intro i hi
    by_cases he : i=a
    · simp only [putBack,he,↓reduceIte]; exact hh.1
    · simp only [putBack,he,↓reduceIte]; exact h.range _ ((List.mem_erase_of_ne he).mpr hi)
  · intro i hi j hj he hu
    by_cases hx' : i=a
    · subst i
      simp only [putBack,Ne.symm he,↓reduceIte]
      rw [← hu]
      exact hh.2.1
    by_cases hy' : j=a
    · cases hy'
      simp only [putBack,hx',↓reduceIte]
      have ht := hh.2.2
      rw [only_incoming hx hi hu] at ht ⊢
      exact Ne.symm ht
    simp only [putBack,hx',hy',↓reduceIte]
    exact h.diff _ ((List.mem_erase_of_ne hx').mpr hi) _ ((List.mem_erase_of_ne hy').mpr hj) he hu

theorem paint_spec (f : α → α) (hd : V.Nodup) {n : Nat} (hn : V.length ≤ n) :
    ProperColor f V (paint f n V) := by
  induction n generalizing V with
  | zero =>
    have hv := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    subst V
    exact ⟨by simp,by simp⟩
  | succ k ih =>
    by_cases he : V=[]
    · subst V; exact ⟨by simp,by simp⟩
    obtain ⟨a,ha⟩ := escape f hd he
    rw [paint,ha]
    apply reinsert ha
    exact ih (hd.sublist List.erase_sublist)
      (by rw [List.length_erase_of_mem (light_spec ha).1]; omega)

def shade (V : List α) (c : α → Nat) (i : Nat) := V.filter (fun a => decide (c a=i))
omit [DecidableEq α] in
theorem total_shades (h : ProperColor f V c) :
    (shade V c 0).length + (shade V c 1).length + (shade V c 2).length = V.length := by
  induction V with
  | nil => rfl
  | cons a V ih =>
    have ht := h.range a List.mem_cons_self
    have hs : ProperColor f V c :=
      ⟨fun i hi => h.range i (List.mem_cons_of_mem _ hi),fun i hi j hj =>
        h.diff i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj)⟩
    have he := ih hs
    unfold shade at he ⊢
    have : c a=0 ∨ c a=1 ∨ c a=2 := by omega
    rcases this with hw|hw|hw <;> simp [hw] <;> omega
end ConstrainedForest.Pointing
