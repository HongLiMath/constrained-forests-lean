import WalkOut
/-! Every proper, nonempty part of a connected graph has an entry.
Inside a degree-two part the walk from an entry exhausts its component. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
variable {α : Type} [DecidableEq α] (V : List α) (T : Graph α) (U : List α)
def starts := V.filter (fun v => decide (v ∈ U) && nextTo V T (fun x => decide (x ∉ U)) v)
def removePath (U P : List α) := U.filter (fun v => decide (v ∉ P))
variable {V T U} {P : List α} {v z : α} {k : Nat}
@[simp] theorem mem_removePath : v ∈ removePath U P ↔ v ∈ U ∧ v ∉ P := by
  simp [removePath]
theorem start_iff : v ∈ starts V T U ↔
    v ∈ V ∧ v ∈ U ∧ ∃ w ∈ V, Adj T v w ∧ w ∉ U := by
  simp [starts,nextTo]

theorem Tree.start_exists (t : Tree V T) (hs : InSet V U) (hz : z ∈ V)
    (hn : z ∉ U) (hv : v ∈ U) : starts V T U ≠ [] := by
  intro hh
  let X := fun x => decide (x ∈ U)
  have h1 : ∀ x ∈ V, ∀ y ∈ V, Adj T x y → x ∈ U → y ∈ U := by
    intro x hx y hy he hu
    apply Classical.byContradiction
    intro hn'
    have hm : x ∈ starts V T U := start_iff.mpr ⟨hx,hu,y,hy,he,hn'⟩
    simp [hh] at hm
  have hc : Coherent V T X := by
    intro x hx y hy he
    apply Bool.eq_iff_iff.mpr
    simp only [X,decide_eq_true_iff]
    exact ⟨h1 _ hx _ hy he,h1 _ hy _ hx he.symm⟩
  have he := t.connected.joins t.support X hc v (hs _ hv) z hz
  simp [X,hv,hn] at he

theorem follow_spec (hd : U.Nodup) (hv : v ∈ U) (hz : z ∉ U) (he : Adj T v z)
    (hg : ∀ x ∈ U, degree T x = 2) (hk : U.length ≤ k) :
    Segment T U v (followFrom T k U v) := by
  induction k generalizing U v z with
  | zero => have := List.length_pos_of_mem hv; omega
  | succ k ih =>
    rw [followFrom]
    split
    next h => exact segment_stop hv h
    next w h =>
      obtain ⟨hw,ha⟩ := depart_some h
      have hs := without_shorter hd hv
      exact Segment.extend hv hz he (hg _ hv) hw ha
        (ih (hd.sublist List.filter_sublist) hw (by simp) ha.symm
          (fun _ hx => hg _ (mem_without.mp hx).1) (by omega))
end ConstrainedForest.FG
