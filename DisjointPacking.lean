import LeafYield
/-! Maximal disjoint subfamilies by one scan of a finite list.
The input need not be free of repetitions. -/
set_option autoImplicit false
namespace ConstrainedForest
variable {α : Type} {V P Q : List α} {Z W : List (List α)} {a : α}
theorem Pieces.prepend (h : Pieces V Z) (hp : Subfamily V P) (hn : ∃ a, a ∈ P)
    (hd : ∀ a ∈ P, a ∉ Z.flatten) : Pieces V (P::Z) := by
  have hx : P ∉ Z := by
    intro hh
    obtain ⟨a,ha⟩ := hn
    exact hd a ha (List.mem_flatten.mpr ⟨P,hh,ha⟩)
  refine ⟨List.nodup_cons.mpr ⟨hx,h.unique⟩,?_,?_,?_⟩
  · intro A ha
    rcases List.mem_cons.mp ha with rfl|he
    · exact hn
    · exact h.nonempty _ he
  · intro A ha
    rcases List.mem_cons.mp ha with rfl|he
    · exact hp
    · exact h.within _ he
  · intro A ha B hb a hu hv
    rcases List.mem_cons.mp ha with rfl|he <;> rcases List.mem_cons.mp hb with rfl|hf
    · rfl
    · exact False.elim (hd a hu (List.mem_flatten.mpr ⟨_,hf,hv⟩))
    · exact False.elim (hd a hv (List.mem_flatten.mpr ⟨_,he,hu⟩))
    · exact h.separate _ he _ hf a hu hv

theorem Pieces.empty (V : List α) : Pieces V [] := ⟨by simp,by simp,by simp,by simp⟩

structure Packing (V : List α) (Z W : List (List α)) : Prop extends Pieces V W where
  selected : InSet Z W
  maximal : ∀ P ∈ Z, ∃ a ∈ P, a ∈ W.flatten

def disjointScan [DecidableEq α] : List (List α) → List (List α)
  | [] => []
  | P::Z =>
    let W := disjointScan Z
    if P.any (fun a => decide (a ∈ W.flatten)) then W else P::W

theorem disjoint_spec [DecidableEq α] (h : ∀ P ∈ Z, Subfamily V P ∧ ∃ a, a ∈ P) :
    Packing V Z (disjointScan Z) := by
  induction Z with
  | nil => exact ⟨Pieces.empty _,by simp [InSet,disjointScan],by simp⟩
  | cons P Z ih =>
    obtain ⟨hs,hn⟩ := h P List.mem_cons_self
    have ht := ih (fun _ hp => h _ (List.mem_cons_of_mem _ hp))
    rw [disjointScan]
    split
    next he =>
      refine ⟨ht.toPieces,fun _ hp => List.mem_cons_of_mem _ (ht.selected _ hp),?_⟩
      intro Q hq
      rcases List.mem_cons.mp hq with rfl|hh
      · simpa using he
      · exact ht.maximal _ hh
    next he =>
      have hd : ∀ a ∈ P, a ∉ (disjointScan Z).flatten := by simpa using he
      refine ⟨ht.toPieces.prepend hs hn hd,?_,?_⟩
      · intro Q hq
        rcases List.mem_cons.mp hq with rfl|hh
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ht.selected _ hh)
      · intro Q hq
        rcases List.mem_cons.mp hq with rfl|hh
        · obtain ⟨a,ha⟩ := hn
          exact ⟨a,ha,List.mem_flatten.mpr ⟨_,List.mem_cons_self,ha⟩⟩
        · obtain ⟨a,ha,he'⟩ := ht.maximal _ hh
          exact ⟨a,ha,by rw [List.flatten_cons]; exact List.mem_append.mpr (.inr he')⟩
end ConstrainedForest
