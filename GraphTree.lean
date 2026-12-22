import FloodSearch
/-! A connectivity test and an explicit spanning tree for each
connected nonempty input. No graph oracle is used. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
open BSet
variable {α : Type} [DecidableEq α] (V : List α) (G : Graph α)
def sprout (a : α) := flood G V.length (fun v => decide (v=a))
def spanning := match V with
  | [] => []
  | v::vs => (sprout (v::vs) G v).2
def linked := V.isEmpty || decide ((spanning V G).length+1=V.length)

variable {V G} {a : α}
theorem sprout_spec (hd : V.Nodup) (hs : Supported V G) (a : α) :
    Reached V G (fun v => decide (v=a)) (sprout V G a).1 (sprout V G a).2 :=
  flood_spec hd hs (Nat.le_add_left _ _)

theorem singleton_count (hd : V.Nodup) (ha : a ∈ V) :
    (V.filter fun v => decide (v=a)).length=1 := by
  apply rat_card_eq
  rw [← rs_ind,rs_single hd ha (fun _ _ h => by simp [h])]
  simp

theorem full_reach (hd : V.Nodup) (hs : Supported V G) (ha : a ∈ V) :
    Connected V G ↔ (sprout V G a).2.length + 1 = V.length := by
  have h := sprout_spec hd hs a
  have he := h.size
  rw [singleton_count hd ha,Nat.add_comm] at he
  rw [he]
  constructor
  · intro hc
    have h1 := hc _ h.closed
    have h2 := h.grows a (by simp)
    have h3 : V.filter (sprout V G a).1 = V :=
      List.filter_eq_self.mpr fun v hv => (h1 v hv a ha).trans h2
    rw [h3]
  · intro hr c hx x hx' y hy'
    have ht := h.trace c (hx.subset h.edges) (c a) (fun v hv => by rw [of_decide_eq_true hv])
    have hf := all_marked (Nat.le_of_eq hr.symm)
    exact (ht x (hf x hx')).trans (ht y (hf y hy')).symm

theorem linked_iff (hd : V.Nodup) (hs : Supported V G) :
    linked V G = true ↔ Connected V G := by
  cases V with
  | nil => simp [linked,Connected,Constant]
  | cons v vs => simp [linked,spanning,full_reach hd hs (a:=v) List.mem_cons_self]

theorem Connected.spanning_tree (hc : Connected V G) (hd : V.Nodup) (hs : Supported V G)
    (hn : V ≠ []) : Tree V (spanning V G) ∧ Subfamily G (spanning V G) := by
  cases V with
  | nil => contradiction
  | cons a vs =>
    have ha : a ∈ a::vs := List.mem_cons_self
    have h := sprout_spec hd hs a
    refine ⟨⟨hd,hs.mono h.edges,?_,(full_reach hd hs ha).mp hc⟩,⟨h.distinct,h.edges⟩⟩
    intro c hx x hx' y hy'
    have hs' := hc _ h.closed
    have hf := h.grows a (by simp)
    have ht := h.trace c hx (c a) (fun v hv => by rw [of_decide_eq_true hv])
    exact (ht x ((hs' x hx' a ha).trans hf)).trans (ht y ((hs' y hy' a ha).trans hf)).symm

theorem Connected.size_le (hc : Connected V G) (hd : V.Nodup) (hs : Supported V G) :
    V.length ≤ G.length+1 := by
  by_cases hn : V = []
  · simp [hn]
  obtain ⟨ht,hsub⟩ := hc.spanning_tree hd hs hn
  rw [← ht.size]
  exact Nat.add_le_add_right hsub.size _
end ConstrainedForest.FG
