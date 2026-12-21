import FineGroup
/-! Two paths of the same positive level belong together exactly
when they meet the same unordered pair of strict sublevel classes. -/
set_option autoImplicit false
namespace ConstrainedForest.Kruskal
variable {n : Nat}
structure UltraOn (P : BSet (Fin n)) (u : Table n) : Prop where
  nn : Nonneg P u
  diag : ∀ a, P a = true → u a a = 0
  symm : ∀ {a b}, P a = true → P b = true → u a b = u b a
  strong : ∀ {a b c}, P a = true → P b = true → P c = true →
    u a c ≤ u a b ∨ u a c ≤ u b c

def Same (u : Table n) (a b x y : Fin n) : Prop :=
  u a b = u x y ∧ ((u a x < u a b ∧ u b y < u a b) ∨ (u a y < u a b ∧ u b x < u a b))
instance (u : Table n) (a b x y : Fin n) : Decidable (Same u a b x y) := by
  unfold Same; infer_instance

def Far (u : Table n) (t : Rat) (a x y : Fin n) : Prop := t ≤ u a x ∧ t ≤ u a y
def Apart (u : Table n) (t : Rat) (a b x y : Fin n) : Prop := Far u t a x y ∨ Far u t b x y
variable {P : BSet (Fin n)} {u d : Table n}
theorem ultrametric (h : Nonneg P d) : UltraOn P (bott P d) :=
  ⟨fun _ _ ha hb => bott_nonneg h ha hb,fun _ _ => bott_self _ _ _,
    fun ha hb => bott_sym h ha hb,fun ha hb hc => ultra h ha hb hc⟩

namespace UltraOn
variable (h : UltraOn P u)
include h
theorem map {f : Rat → Rat} (hm : MonoOn f) (hf : f 0 = 0) :
    UltraOn P (fun a b => f (u a b)) := by
  constructor
  · intro a b ha hb
    have he := hm _ _ Rat.le_refl (h.nn _ _ ha hb)
    rwa [hf] at he
  · intro a ha; rw [h.diag a ha,hf]
  · intro a b ha hb; rw [h.symm ha hb]
  · intro a b c ha hb hc
    rcases h.strong ha hb hc with he | he
    · exact .inl (hm _ _ (h.nn _ _ ha hc) he)
    · exact .inr (hm _ _ (h.nn _ _ ha hc) he)

variable {a b x y r s : Fin n} (ha : P a = true) (hb : P b = true)
  (hx : P x = true) (hy : P y = true)
include ha hb
theorem same_refl (hu : 0 < u a b) : Same u a b a b :=
  ⟨rfl,.inl ⟨by rw [h.diag _ ha]; exact hu,by rw [h.diag _ hb]; exact hu⟩⟩

include hx
theorem via {t : Rat} (h1 : u a b < t) (h2 : u b x < t) : u a x < t :=
  (h.strong ha hb hx).elim (fun e => le_lt e h1) (fun e => le_lt e h2)

theorem fork : u a b ≤ u a x ∨ u a b ≤ u b x := by
  rw [h.symm hb hx]
  exact h.strong ha hx hb

include hy
theorem same_symm (hs : Same u a b x y) : Same u x y a b := by
  unfold Same at *
  rw [h.symm hx ha,h.symm hy hb,h.symm hx hb,h.symm hy ha]
  grind

omit hx hy in
theorem same_rev (hs : Same u a b x y) : Same u b a x y := by
  unfold Same at *
  rw [h.symm hb ha]
  grind

theorem same_trans (hr : P r = true) (hs : P s = true)
    (he : Same u a b x y) (hf : Same u x y r s) : Same u a b r s := by
  refine ⟨he.1.trans hf.1,?_⟩
  have hg := hf.2
  rw [← he.1] at hg
  rcases he.2 with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rcases hg with ⟨h3,h4⟩ | ⟨h3,h4⟩
  · exact .inl ⟨h.via ha hx hr h1 h3,h.via hb hy hs h2 h4⟩
  · exact .inr ⟨h.via ha hx hs h1 h3,h.via hb hy hr h2 h4⟩
  · exact .inr ⟨h.via ha hy hs h1 h4,h.via hb hx hr h2 h3⟩
  · exact .inl ⟨h.via ha hy hr h1 h4,h.via hb hx hs h2 h3⟩

theorem apart_tie (he : u a b = u x y) (hd : ¬Same u a b x y) :
    Apart u (u a b) a b x y := by
  have h1 := h.fork ha hb hx
  have h2 := h.fork ha hb hy
  unfold Same at hd
  unfold Apart Far
  grind

theorem apart_lower (he : u x y < u a b) : Apart u (u a b) a b x y := by
  have h1 := h.fork ha hb hx
  have h2 := h.fork ha hb hy
  have h3 := h.strong ha hx hy
  have h4 := h.strong hb hx hy
  unfold Apart Far
  grind
end UltraOn
end ConstrainedForest.Kruskal
