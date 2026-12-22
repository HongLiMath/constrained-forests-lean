import EscapeTwo
/-! A new dominating center can be reached by adding at most three vertices. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} [DecidableEq α] {V U W C R : List α} {G T : Graph α}
    {a b c d e w x y z : α} {k : Nat}

def Dominating (V : List α) (G : Graph α) (U : List α) :=
  ∀ x ∈ V, x ∉ U → ∃ a ∈ U, Adj G x a
def nearSet (V : List α) (G : Graph α) (C : List α) :=
  V.filter fun x => decide (x ∈ C) || C.any fun y => decide (Adj G x y)

theorem near_iff : x ∈ nearSet V G C ↔ x ∈ V ∧ (x ∈ C ∨ ∃ a ∈ C, Adj G x a) := by
  simp [nearSet]

structure Adds (V : List α) (G : Graph α) (C : List α) (b : α) (W : List α) : Prop where
  inside : InSet V W
  keeps : InSet W C
  new : b ∈ W
  joined : Joins W G
  size : W.length ≤ C.length+3

theorem reach_center (hv : Joins V G) (hu : Dominating V G U)
    (hi : InSet V U) (hc : InSet V C) (hj : Joins C G) (hx : x ∈ C)
    (hr : ∀ a ∈ U, a ∈ C ∨ a ∈ R) (hy : y ∈ R) (hs : InSet U R) :
    ∃ b ∈ R, ∃ W, Adds V G C b W := by
  have hy' := hi _ (hs _ hy)
  by_cases he : y ∈ nearSet V G C
  · rcases (near_iff.mp he).2 with h1|⟨a,ha,hya⟩
    · exact ⟨y,hy,C,hc,fun _ ht => ht,h1,hj,Nat.le_add_right ..⟩
    · exact ⟨y,hy,y::C,by simp [InSet]; exact ⟨hy',hc⟩,
        fun _ hm => List.mem_cons_of_mem _ hm,List.mem_cons_self,
        hj.extend_one ha hya.symm,by simp⟩
  have hn : x ∈ nearSet V G C := near_iff.mpr ⟨hc x hx,Or.inl hx⟩
  obtain ⟨d,hd,e,hh,hd',he',hde⟩ := hv.cross_to (hc x hx) hy' hn he
  have hdc : d ∉ C := fun ha => he' (near_iff.mpr ⟨hh,.inr ⟨_,ha,hde.symm⟩⟩)
  obtain ⟨a,ha,hda⟩ := (near_iff.mp hd').2.resolve_left hdc
  have h1 := (hj.extend_one ha hda.symm).extend_one List.mem_cons_self hde
  have hi' : InSet V (e::d::C) := by simp [InSet]; exact ⟨hh,hd,hc⟩
  have hc' : InSet (e::d::C) C := fun _ ht =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)
  by_cases h2 : e ∈ U
  · have h3 := (hr _ h2).resolve_left fun ht => he' (near_iff.mpr ⟨hh,.inl ht⟩)
    exact ⟨e,h3,_,hi',hc',List.mem_cons_self,h1,by simp⟩
  obtain ⟨b,hb,heb⟩ := hu _ hh h2
  have h3 := (hr _ hb).resolve_left fun ht => he' (near_iff.mpr ⟨hh,.inr ⟨_,ht,heb⟩⟩)
  exact ⟨b,h3,b::e::d::C,by simp [InSet]; exact ⟨hi _ hb,hh,hd,hc⟩,
    fun _ ht => List.mem_cons_of_mem _ (hc' _ ht),List.mem_cons_self,
    h1.extend_one List.mem_cons_self heb,by simp⟩
end ConstrainedForest.FG
