import Reps
/-! Group indices come from paths with two terminal ends. The input
list keeps its multiplicities, only the list of indices is reduced. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Kruskal
variable {I : Instance}
abbrev Key (I : Instance) := I.Vertex × I.Vertex
def label (p : Trail I) : Option (Key I) :=
  match p.src,p.dst with
  | some a,some b => some (a,b)
  | _,_ => none

theorem label_iff {p : Trail I} {k : Key I} :
    label (I:=I) p = some k ↔ p.src = some k.1 ∧ p.dst = some k.2 := by
  cases k; unfold label; cases p.src <;> cases p.dst <;> simp

variable (H : I.TrailSystem) (d : Table I.n)
def fee (k : Key I) := bott H.P d k.1 k.2
def identified (k j : Key I) := H.sameGroup d k.1 k.2 j.1 j.2
instance (k j : Key I) : Decidable (H.identified d k j) := by
  unfold identified; infer_instance

def keys := (H.G.filter (fun p => decide (0 < H.keyPrice d p))).filterMap (label (I:=I))
def starts := (H.G.filter (H.candidate d)).filterMap (label (I:=I))
def groups := reps (H.identified d) (H.starts d)
def cluster (j : Key I) := (H.keys d).filter (fun k => decide (H.identified d k j))
def high (j : Key I) := (argmin (fun k => -H.fee d k) (H.cluster d j)).getD j
def groupPrice (j : Key I) := H.fee d (H.high d j)
def sigma (j : Key I) := H.scale d (H.groupPrice d j)

variable {H d} {k j r : Key I} {p : Trail I}
theorem key_label (h : label (I:=I) p = some k) : H.keyPrice d p = H.fee d k := by
  obtain ⟨ha,hb⟩ := label_iff.mp h
  simp [keyPrice,Off.Wire.levelPrice,ha,hb,fee]

theorem mem_keys : k ∈ H.keys d ↔
    ∃ p ∈ H.G, 0 < H.keyPrice d p ∧ label (I:=I) p = some k := by
  simp only [keys,List.mem_filterMap,List.mem_filter,decide_eq_true_eq,and_assoc]
theorem mem_starts : k ∈ H.starts d ↔
    ∃ p ∈ H.G, H.candidate d p = true ∧ label (I:=I) p = some k := by
  simp only [starts,List.mem_filterMap,List.mem_filter,and_assoc]
theorem start_key (hk : k ∈ H.starts d) : k ∈ H.keys d := by
  obtain ⟨p,hp,hc,he⟩ := mem_starts.mp hk
  exact mem_keys.mpr ⟨p,hp,(of_decide_eq_true hc).1,he⟩
theorem group_start (hj : j ∈ H.groups d) : j ∈ H.starts d := reps_sub _ _ _ hj
theorem group_key (hj : j ∈ H.groups d) : j ∈ H.keys d := start_key (group_start hj)
theorem key_pos (hk : k ∈ H.keys d) : 0 < H.fee d k := by
  obtain ⟨p,_,hp,he⟩ := mem_keys.mp hk
  rwa [key_label he] at hp

namespace Priced
variable (h : H.Priced d)
include h
theorem key_terms (hk : k ∈ H.keys d) : H.P k.1 = true ∧ H.P k.2 = true := by
  obtain ⟨p,hp,hc,he⟩ := mem_keys.mp hk
  obtain ⟨a,b,ha,hb,ha',hb',_⟩ := h.endpoints hp hc
  rw [label_iff,ha,hb] at he
  rw [← Option.some.inj he.1,← Option.some.inj he.2]
  exact ⟨ha',hb'⟩

theorem refl (hk : k ∈ H.keys d) : H.identified d k k :=
  (H.fine_ultra d h.nonneg).same_refl (h.key_terms hk).1 (h.key_terms hk).2 (H.fine_pos d (key_pos hk))
theorem symm (hk : k ∈ H.keys d) (hj : j ∈ H.keys d) (he : H.identified d k j) :
    H.identified d j k :=
  (H.fine_ultra d h.nonneg).same_symm (h.key_terms hk).1 (h.key_terms hk).2
    (h.key_terms hj).1 (h.key_terms hj).2 he
theorem trans (hk : k ∈ H.keys d) (hj : j ∈ H.keys d) (hr : r ∈ H.keys d)
    (he : H.identified d k j) (hf : H.identified d j r) : H.identified d k r :=
  (H.fine_ultra d h.nonneg).same_trans (h.key_terms hk).1 (h.key_terms hk).2
    (h.key_terms hj).1 (h.key_terms hj).2 (h.key_terms hr).1 (h.key_terms hr).2 he hf

theorem groups_nodup : (H.groups d).Nodup :=
  reps_nodup _ _ (fun _ hk => h.refl (start_key hk))
theorem group_exists (hk : k ∈ H.starts d) : ∃ j ∈ H.groups d, H.identified d k j :=
  reps_cover _ _ hk (h.refl (start_key hk))
theorem group_unique (hj : j ∈ H.groups d) (hr : r ∈ H.groups d) (he : H.identified d j r) :
    j = r := reps_eq _ hj hr he (h.symm (group_key hj) (group_key hr) he)

end Priced
end ConstrainedForest.Instance.TrailSystem
