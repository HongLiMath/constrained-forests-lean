import DeleteZeros
import GreenMember
/-! Expand each zero-distance leaf into an explicit star on its terminal vertices. -/
set_option autoImplicit false
namespace ConstrainedForest.Strata
open BSet Planar Kruskal
variable {n : Nat} {P A B C : Mask n} {V U W : List (Mask n)}
    {q r : Branch n} {L R : Book n} {p : Rat} {u : Table n}
    {tip : Mask n → Prop} {rule rule' : Branch n → Prop}
open FG
variable {x y z : Fin n} {T G S : Graph (Fin n)} {e i : Edge (Fin n)}


def verts (B : Mask n) := (List.finRange n).filter B
@[simp] theorem mem_verts : x ∈ verts B ↔ B x=true := by simp [verts,mem_all]
theorem verts_distinct (B : Mask n) : (verts B).Nodup := nodup_indices.filter _
theorem verts_sub (hs : sub A B) : InSet (verts B) (verts A) :=
  fun _ hx => mem_verts.mpr (hs _ (mem_verts.mp hx))
theorem verts_mass (B : Mask n) : ((verts B).length:Rat)=mass B := (mass_card _).symm

def tipFan {α : Type} : List α → Graph α
  | [] => []
  | a::xs => xs.map (fun x => (a,x))
theorem fan_tree {α : Type} {U : List α} (hn : U ≠ []) (hd : U.Nodup) :
    FG.Tree U (tipFan U) := by
  cases U with
  | nil => contradiction
  | cons a U =>
    refine ⟨hd,?_,?_,by simp [tipFan]⟩
    · intro e he
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp he
      exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ hb⟩
    · intro X hx
      have hh : ∀ z ∈ a::U, X a=X z := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · rfl
        · exact hx _ (List.mem_map.mpr ⟨_,hz,rfl⟩)
      exact fun _ hi _ hj => (hh _ hi).symm.trans (hh _ hj)

def isFlat (u : Table n) (B : Mask n) :=
  (verts B).all fun a => (verts B).all fun b => decide (u a b=0)
theorem flat_iff : isFlat u B=true ↔ ZeroOn u B := by
  simp [isFlat,List.all_eq_true,ZeroOn]
  grind
def atTip (u : Table n) (B : Mask n) : Graph (Fin n) :=
  if isFlat u B then tipFan (verts B) else []

theorem tip_tree (hl : Live B) (hz : ZeroOn u B) :
    FG.Tree (verts B) (atTip u B) := by
  rw [atTip,if_pos (flat_iff.mpr hz)]
  obtain ⟨i,hi⟩ := hl
  exact fan_tree (by have hh : i ∈ verts B := mem_verts.mpr hi;intro he;rw [he] at hh;contradiction)
    (verts_distinct _)

theorem on_tip (he : e ∈ atTip u B) : B e.1=true ∧ B e.2=true ∧ u e.1 e.2=0 := by
  have hz : ZeroOn u B := by
    unfold atTip at he
    split at he
    · exact flat_iff.mp (by assumption)
    · contradiction
  have hl : Live B := by
    apply Classical.byContradiction
    intro hn
    have hh : verts B=[] := List.eq_nil_iff_forall_not_mem.mpr
      fun _ hi => hn ⟨_,mem_verts.mp hi⟩
    simp [atTip,hh,tipFan] at he
  obtain ⟨h1,h2⟩ := (tip_tree hl hz).support _ he
  exact ⟨mem_verts.mp h1,mem_verts.mp h2,hz _ _ (mem_verts.mp h1) (mem_verts.mp h2)⟩
end ConstrainedForest.Strata
