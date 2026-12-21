import GluePolygons
/-! Normalized near-minimum cuts. The exterior vertex is present in
the polygon theorem and omitted only after projection. -/
set_option autoImplicit false
namespace ConstrainedForest.Near
open Planar Off BSet
abbrev Graph (n : Nat) := List (Leg (Node n))
variable {n : Nat}
def vertexSet (P : Mask n) : Mask (n+1) := Fin.cases true P
def encode (X : Mask n) : Mask (n+1) := Fin.cases false X

structure Suitable (P : Mask n) (G : Graph n) : Prop where
  nn : ∀ e ∈ G, 0 ≤ e.len
  ends : ∀ e ∈ G, e.x ≠ e.y → marked P e.x = true ∧ marked P e.y = true
  lower : ∀ X, sub X P → (∃ i, X i = true) → 2 ≤ boundary G (up X)

def NearCut (P : Mask n) (G : Graph n) (X : Mask n) :=
  sub X P ∧ (∃ i, X i = true) ∧ boundary G (up X) ≤ 11/5

/-- Benczúr and Goemans, sections 4–6. Only the representation of a
cross-connected family by a single polygon and the cut count are supplied
externally. The orientation omits the exterior vertex. Coordinates and
separating lines may be rational since only finitely many strict tests
must be preserved. The count bound is weakened to the ambient square. -/
def BenczurGoemans : Prop :=
  ∀ {n : Nat} {P : Mask n} {G : Graph n}, Suitable P G →
    ∀ xs : List (Mask n), xs.Nodup →
      (∀ X ∈ xs, sub X P ∧ (∃ i, X i = true) ∧ 5*boundary G (up X) < 6*2) →
      (Splits.Connected (vertexSet P) (xs.map encode) →
        Polygon (vertexSet P) (xs.map encode)) ∧ xs.length ≤ (n+1)^2

variable {P : Mask n} {G : Graph n} {X : Mask n} {xs : List (Mask n)}
theorem BenczurGoemans.family (hb : BenczurGoemans) (h : Suitable P G)
    (xs : List (Mask n)) (hd : xs.Nodup)
    (hx : ∀ X ∈ xs, sub X P ∧ (∃ i, X i = true) ∧ 5*boundary G (up X) < 6*2) :
    Tree (vertexSet P) (xs.map encode) ∧ xs.length ≤ (n+1)^2 := by
  refine ⟨Splits.assemble ?_ ?_,(hb h xs hd hx).2⟩
  · intro W hw b
    obtain ⟨X,hm,rfl⟩ := List.mem_map.mp hw
    obtain ⟨hs,⟨j,hj⟩,_⟩ := hx X hm
    cases b with
    | false => exact ⟨0,by simp [vertexSet],by simp [encode]⟩
    | true => exact ⟨j.succ,by simp [vertexSet,hs j hj],by simp [encode,hj]⟩
  intro t ht hc
  obtain ⟨ys,hy,rfl⟩ := List.sublist_map_iff.mp ht
  exact (hb h ys (hd.sublist hy) (fun X hm => hx X (hy.subset hm))).1 hc

theorem Suitable.project (h : Suitable P G) (hb : BenczurGoemans)
    (hn : ∃ a, P a = true) (hd : xs.Nodup) (hx : ∀ X ∈ xs, NearCut P G X) :
    Tree P xs ∧ xs.length ≤ (n+1)^2 := by
  have hs := hb.family h xs hd (fun X hm =>
    ⟨(hx X hm).1,(hx X hm).2.1,(show ∀ x : Rat, x ≤ 11/5 → 5*x < 6*2 by
      intros; grind) _ (hx X hm).2.2⟩)
  have ht := hs.1.project (g:=Fin.succ) hn (fun i hi => by simp [vertexSet,hi])
  have he : pull Fin.succ ∘ (encode (n:=n)) = id := by
    funext X i
    simp [pull,encode]
  rw [List.map_map,he,List.map_id] at ht
  exact ⟨ht,hs.2⟩

def trim (P : Mask n) (Y : BSet (Node n)) : Mask n :=
  tab (fun i => P i && Y (some i))
theorem trim_sub (P : Mask n) (Y : BSet (Node n)) : sub (trim P Y) P := by
  intro i hi; simp [trim] at hi; exact hi.1
theorem trim_eq {i : Fin n} (hi : P i = true) (Y : BSet (Node n)) :
    trim P Y i = Y (some i) := by simp [trim,hi]
theorem Suitable.trim_cost (h : Suitable P G) {Y : BSet (Node n)} (hy : Y none = false) :
    boundary G (up (trim P Y)) = boundary G Y := by
  have hh : ∀ x, marked P x = true → up (trim P Y) x = Y x := by
    rintro (_|i) hi
    · exact hy.symm
    · exact trim_eq hi Y
  apply rs_congr
  intro e he
  by_cases hz : e.x = e.y
  · rw [hz]; simp
  · obtain ⟨hl,hr⟩ := h.ends e he hz
    rw [hh _ hl,hh _ hr]

def same (X Y : Mask n) := List.ofFn X = List.ofFn Y
instance (X Y : Mask n) : Decidable (same X Y) := inferInstanceAs (Decidable (_ = _))
def uniq (xs : List (Mask n)) := reps same xs
theorem uniq_nodup (xs : List (Mask n)) : (uniq xs).Nodup :=
  reps_nodup same xs (fun _ _ => rfl)
@[simp] theorem in_uniq : X ∈ uniq xs ↔ X ∈ xs := by
  refine ⟨reps_sub same xs X,?_⟩
  intro hx
  obtain ⟨Y,hy,he⟩ := reps_cover same xs hx rfl
  have : X = Y := by
    funext i
    have ht := congrArg (fun ys : List Bool => ys[i.val]?) he
    simpa [i.isLt] using ht
  rw [this]; exact hy
end ConstrainedForest.Near
