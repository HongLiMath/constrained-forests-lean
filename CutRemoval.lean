import HeldChild
/-! A zero set certifies any cut once both differences from it are zero sets. A common boundary edge disappears from both differences. -/
set_option autoImplicit false
namespace ConstrainedForest.FG.Exchange
open BSet
variable {α : Type} {V : List α} {T D S : Graph α} {X Y U Z : BSet α}
    {e f a : Edge α} {p : BSet α → Bool} {H : BSet α → Prop}

theorem reconcile (h : Proper p) (hy : p Y=false)
    (hx : p (diff X Y)=false) (hz : p (diff Y X)=false) : p X=false := by
  have he : diff X (diff X Y)=diff Y (diff Y X) := by
    funext i
    unfold diff
    cases X i <;> cases Y i <;> rfl
  rw [←h.remove hx (show sub (diff X Y) X from fun _ hi => ((Bool.and_eq_true _ _).mp hi).1),
    he,h.remove hz (show sub (diff Y X) Y from fun _ hi => ((Bool.and_eq_true _ _).mp hi).1),hy]

structure Closed (H : BSet α → Prop) : Prop where
  reverse : ∀ {X}, H X → H (compl X)
  take : ∀ {X Y}, H X → H Y → H (diff X Y)

def Along (T : Graph α) (X Y : BSet α) := ∀ i ∈ T, X i.1=X i.2 → Y i.1=Y i.2

structure Reduction (T : Graph α) (H : BSet α → Prop) (p : BSet α → Bool)
    (X : BSet α) (e : Edge α) (Y : BSet α) : Prop where
  held : H Y
  zero : p Y=false
  subset : Along T X Y
  edge : Y e.1≠Y e.2

theorem orient (h : Reduction T H p X e Y) (hh : Closed H) (hp : Proper p)
    (hx : X e.1 ≠ X e.2) :
    ∃ U, Reduction T H p X e U ∧ X e.1=U e.1 ∧ X e.2=U e.2 := by
  have hy := h.edge
  by_cases he : X e.1=Y e.1
  · exact ⟨_,h,he,(show ∀ a b c d : Bool, a≠b → c≠d → a=c → b=d by decide +kernel) _ _ _ _ hx hy he⟩
  refine ⟨compl Y,⟨hh.reverse h.held,(hp.symm _).trans h.zero,?_,?_⟩,?_,?_⟩
  · intro i hi hh'
    simp only [compl,h.subset i hi hh']
  · exact (show ∀ a b : Bool, a≠b → (!a)≠(!b) by decide +kernel) _ _ hy
  · exact (show ∀ a b : Bool, a≠b → a=(!b) by decide +kernel) _ _ he
  · exact (show ∀ a b c d : Bool, a≠b → c≠d → a≠c → b=(!d) by decide +kernel) _ _ _ _ hx hy he

theorem reduce (h : Tree V T) (hp : LocalDemand V p) (hh : Closed H)
    (hr : ∀ X, H X → (∀ i ∈ T, X i.1 ≠ X i.2 → i ∈ D) →
      ∀ e ∈ T, X e.1 ≠ X e.2 → ∃ Y, Reduction T H p X e Y)
    (hx : H X) (hs : ∀ i ∈ T, X i.1 ≠ X i.2 → i ∈ D) : p X=false := by
  suffices ∀ R : Graph α, ∀ Z, H Z → (∀ i ∈ T, Z i.1 ≠ Z i.2 → i ∈ D) →
      (∀ i ∈ T, Z i.1 ≠ Z i.2 → i ∈ R) → p Z=false from this D X hx hs hs
  intro R
  induction R with
  | nil =>
    intro Z _ _ hz
    exact hp.zero (h.connected Z (fun _ hi => Classical.byContradiction fun hn =>
      List.not_mem_nil (hz _ hi hn)))
  | cons e R ih =>
    intro Z hZ hd hz
    by_cases he : e ∈ T ∧ Z e.1 ≠ Z e.2
    · obtain ⟨Y,hy⟩ := hr _ hZ hd e he.1 he.2
      obtain ⟨U,hu,h1,h2⟩ := orient hy hh hp.toProper he.2
      have both (W : BSet α) (hw : H W) (h0 : Along T Z W) (heq : W e.1=W e.2) :
          p W=false :=
        ih W hw (fun _ hi hn => hd _ hi (mt (h0 _ hi) hn)) fun i hi hn =>
          (List.mem_cons.mp (hz _ hi (mt (h0 _ hi) hn))).resolve_left (fun hv =>
            hn (hv.symm ▸ heq))
      apply reconcile hp.toProper hu.zero
      · apply both _ (hh.take hZ hu.held)
        · intro i hi h'; simp only [diff,h',hu.subset i hi h']
        · simp [diff,h1,h2]
      · apply both _ (hh.take hu.held hZ)
        · intro i hi h'; simp only [diff,h',hu.subset i hi h']
        · simp [diff,h1,h2]
    exact ih Z hZ hd fun i hi hn =>
      (List.mem_cons.mp (hz i hi hn)).resolve_left (fun ht => he (ht ▸ And.intro hi hn))
end ConstrainedForest.FG.Exchange
