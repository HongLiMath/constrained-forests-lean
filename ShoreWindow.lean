import TourOrder
import HitBoxes
/-! Encode an interval shore exactly, allowing equal ranks in a contracted class. -/
set_option autoImplicit false
namespace ConstrainedForest.Circular
open BSet FG Rect
variable {α β : Type} (V : List α) (r : α → Nat) (P : List β) (e : β → Edge α)
  (c w : β → Rat) (t : Rat) (U : List (BSet α))

def size := (V.map r).sum+1
def segment (A : BSet α) : Window :=
  match argmin (fun i => (r i:Rat)) (V.filter A),argmin (fun i => -(r i:Rat)) (V.filter A) with
  | some u,some v => (r u,r v+1)
  | _,_ => (0,0)

variable {V r P e c w t U} {A : BSet α} {p : β} {x y z : α} {b : Bool} {W : Window}

theorem rank_in (r : α → Nat) (hx : x ∈ V) : r x < size V r := by
  unfold size
  apply Nat.lt_succ_of_le
  induction V with
  | nil => contradiction
  | cons a V ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|hx
    · omega
    · have := ih hx; omega

theorem bounds (h : ConvexOn V r A) :
    (segment V r A).2 ≤ size V r ∧
    ∀ i ∈ V, A i=true ↔ (segment V r A).1 ≤ r i ∧ r i < (segment V r A).2 := by
  by_cases hn : V.filter A = []
  · simp [segment,hn,argmin]
    intro i hi
    apply Bool.eq_false_iff.mpr
    intro he
    have hh : i ∈ V.filter A := List.mem_filter.mpr ⟨hi,he⟩
    simp [hn] at hh
  obtain ⟨u,hu⟩ := argmin_exists (w:=fun i => (r i:Rat))
    (List.exists_mem_of_ne_nil _ hn)
  obtain ⟨v,hv⟩ := argmin_exists (w:=fun i => -(r i:Rat))
    (List.exists_mem_of_ne_nil _ hn)
  obtain ⟨hl,ha⟩ := argmin_spec hu
  obtain ⟨hr,hb⟩ := argmin_spec hv
  obtain ⟨hu',h1⟩ := List.mem_filter.mp hl
  obtain ⟨hv',h2⟩ := List.mem_filter.mp hr
  rw [segment,hu,hv]
  refine ⟨rank_in r hv',fun i hi => ⟨?_,fun ⟨h3,h4⟩ =>
    h u hu' i hi v hv' h3 (Nat.le_of_lt_succ h4) h1 h2⟩⟩
  intro hi'
  have hm := List.mem_filter.mpr ⟨hi,hi'⟩
  have hh : (r i:Rat) ≤ (r v:Rat) := by have := hb i hm;grind
  exact ⟨Rat.natCast_le_natCast.mp (ha i hm),Nat.lt_succ_of_le (Rat.natCast_le_natCast.mp hh)⟩
end ConstrainedForest.Circular
