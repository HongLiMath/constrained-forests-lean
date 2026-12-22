import LeafSearch
/-! Off-tree neighbors at degree-two vertices are confined to
distance at most two from a leaf or branch vertex. -/
set_option autoImplicit false
namespace ConstrainedForest.FG
variable {α : Type} [DecidableEq α] {V : List α} {T G : Graph α} {v u : α}

theorem Maximal.chord (h : Maximal V G T) (hg : Supported V G)
    (he : Adj G v u) (hne : v ≠ u) (hd : degree T v = 2)
    (h1 : ∀ a, Adj T v a → degree T a = 2)
    (h2 : ∀ a b, Adj T v a → Adj T a b → degree T b = 2) : Adj T v u := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨hv,hu⟩ := he.vertices hg
  obtain ⟨i,X,hx,hi,ht⟩ := h.tree.toward hv hu hne hd
  have ha := adj_of_hit hx.edge hi
  have hu' : opposite v i ≠ u := by rintro rfl; contradiction
  obtain ⟨j,Y,hy,hj,hv',_,hb⟩ := h.tree.forward hx hi ht hu hu' (h1 _ ha)
  have hb' := adj_of_hit hy.edge hj
  have hd' := h.tree.hit_different hx.edge hi
  have hnv : hit v j = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    rcases hit_order hj with hj' | hj' <;> rw [← hj',hit_iff] at hh <;>
      exact hh.elim (fun hw => by grind) (fun hw => by grind)
  have hh : ∀ x, hit x j = true → degree T x = 2 := by
    intro x hh
    have hA := h1 _ ha
    have hB := h2 _ _ ha hb'
    rcases hit_order hj with hj' | hj' <;> rw [← hj',hit_iff] at hh <;>
      rcases hh with rfl|rfl <;> assumption
  have hl := h.tree.gain (f:=(v,u)) hy.edge hu hd hnv hh
  have hs := h.tree.replace (f:=(v,u)) hy ⟨hv,hu⟩ hv'
  exact Nat.not_lt.mpr (h.closed _ hy.edge (v,u) he hs.connected) hl

def special (T : Graph α) (v : α) := decide (degree T v ≠ 2)
def nextTo (V : List α) (T : Graph α) (p : α → Bool) (v : α) :=
  V.any fun a => decide (Adj T v a) && p a
def boundary1 (V : List α) (T : Graph α) (v : α) :=
  !special T v && nextTo V T (special T) v
def boundary2 (V : List α) (T : Graph α) (v : α) :=
  !special T v && !boundary1 V T v && nextTo V T (boundary1 V T) v
def plain (V : List α) (T : Graph α) (v : α) :=
  !special T v && !boundary1 V T v && !boundary2 V T v

theorem next_iff {p : α → Bool} :
    nextTo V T p v = true ↔ ∃ a ∈ V, Adj T v a ∧ p a = true := by simp [nextTo]
theorem plain_iff : plain V T v = true ↔
    degree T v = 2 ∧ boundary1 V T v = false ∧ boundary2 V T v = false := by
  simp [plain,special,and_assoc]
theorem not_near (hs : Supported V T) (hd : degree T v = 2)
    (h1 : boundary1 V T v = false) (ha : Adj T v u) : degree T u = 2 := by
  apply Classical.byContradiction
  intro hh
  have ht := (next_iff (p:=special T)).mpr
    ⟨u,(ha.vertices hs).2,ha,decide_eq_true hh⟩
  simp [boundary1,special,hd,show nextTo V T (special T) v = true from ht] at h1

theorem Maximal.plain_edges (h : Maximal V G T) (hg : Supported V G)
    (hv : plain V T v = true) (he : Adj G v u) (hne : v ≠ u) : Adj T v u := by
  obtain ⟨hd,h1,h2⟩ := plain_iff.mp hv
  have hx := fun {w} (hh : Adj T v w) => not_near h.tree.support hd h1 hh
  apply h.chord hg he hne hd (fun _ ha => hx ha)
  intro a b ha hb
  apply not_near h.tree.support (hx ha) _ hb
  apply Bool.eq_false_iff.mpr
  intro hh
  have ht := (next_iff (p:=boundary1 V T)).mpr ⟨a,(ha.vertices h.tree.support).2,ha,hh⟩
  simp only [boundary2,h1,ht,Bool.not_false,Bool.and_true] at h2
  simp [special,hd] at h2
end ConstrainedForest.FG
