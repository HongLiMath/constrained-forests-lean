import PriceIdentity
/-! Distances and realizations in the whole strip. Vertices in
components without terminals are irrelevant to shortest paths. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet Kruskal
variable (I : Instance)

structure Space where
  P : I.Cut
  M : I.Edges
  V : I.Cut

structure Chart where
  d : Table I.n
  road : I.Vertex → I.Vertex → I.Edges

namespace Space
variable {I : Instance} (S : I.Space)
structure Ok : Prop where
  occupied : ∃ a, S.P a = true
  included : sub S.P S.V
  connected : ∀ x y, S.V x = true → S.V y = true → I.Links S.M x y

def original : I.Chart :=
  ⟨tab fun x => tab (I.dist S.M I.price x),tab fun x => tab (I.route S.M I.price x)⟩
@[simp] theorem original_d : S.original.d = I.dist S.M I.price := by simp [original]
@[simp] theorem original_road : S.original.road = I.route S.M I.price := by simp [original]

structure Sound (C : I.Chart) (F : I.Edges) : Prop extends S.Ok where
  nonneg : Nonneg S.V C.d
  diag : ∀ x, S.V x = true → C.d x x = 0
  symm : ∀ {x y}, S.V x = true → S.V y = true → C.d x y = C.d y x
  triangle : ∀ {x y z}, S.V x = true → S.V y = true → S.V z = true →
    C.d x z ≤ C.d x y + C.d y z
  physical : ∀ {x y}, S.V x = true → S.V y = true → C.d x y ≤ S.original.d x y
  support : ∀ {x y}, S.V x = true → S.V y = true → sub (C.road x y) S.M
  length : ∀ {x y}, S.V x = true → S.V y = true → I.cost (C.road x y) ≤ C.d x y
  path : ∀ {x y}, S.V x = true → S.V y = true → I.Links (cup F (C.road x y)) x y

theorem init (h : S.Ok) : S.Sound S.original nil := by
  have hc : ∀ e, S.M e = true → 0 ≤ I.price e := fun e _ => I.nonneg e
  refine ⟨h,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [S.original_d]; exact fun x y _ _ => I.dist_pos_or_zero hc x y
  · rw [S.original_d]; exact fun x _ => I.dist_self hc x
  · rw [S.original_d]; exact fun hx hy => I.dist_sym hc (h.connected _ _ hx hy)
  · rw [S.original_d]; exact fun hx hy hz => I.dist_tri hc (h.connected _ _ hx hy)
      (h.connected _ _ hy hz)
  · exact fun _ _ => Rat.le_refl
  · rw [S.original_road]; exact fun _ _ => I.route_sub
  · rw [S.original_road,S.original_d]
    intro x y _ _
    rw [← I.price_actual]
    exact Rat.le_refl
  · rw [S.original_road]
    exact fun hx hy => I.links_sub (inr_sub _ _) (I.route_links hc (h.connected _ _ hx hy))

namespace Sound
variable {S : I.Space} {C : I.Chart} {F : I.Edges} (h : S.Sound C F)
include h
theorem term_nn : Nonneg S.P C.d := fun x y hx hy =>
  h.nonneg _ _ (h.included x hx) (h.included y hy)

theorem cheap {x y : I.Vertex} (hx : S.V x = true) (hy : S.V y = true)
    {r : Rat} (hr : I.Cheap S.M x y r) : C.d x y ≤ r := by
  obtain ⟨A,hs,hl,hc⟩ := hr
  apply Rat.le_trans (h.physical hx hy)
  rw [S.original_d]
  apply Rat.le_trans _ hc
  rw [← I.price_actual]
  exact I.dist_le (fun e _ => I.nonneg e) hl hs

theorem root_le {r : Rat} (hr : 0 ≤ r) (hb : ∀ X,
    (∃ a, S.P a = true ∧ X a = true) ∧ (∃ b, S.P b = true ∧ X b = false) →
      I.Bridge S.M S.P X r) : root S.P C.d ≤ r := by
  apply root_by_cuts hr
  intro X ha hb'
  obtain ⟨a,b,h1,h2,h3,h4,h5⟩ := hb X ⟨ha,hb'⟩
  exact ⟨a,b,h1,h2,h3,h4,h.cheap (h.included a h1) (h.included b h2) h5⟩

theorem weaken {G : I.Edges} (hs : sub F G) : S.Sound C G := by
  refine { h with path := ?_ }
  intro x y hx hy
  exact I.links_sub (sub_cup (sub_trans hs (inl_sub _ _)) (inr_sub _ _)) (h.path hx hy)
end Sound
end Space

namespace Site
variable {I : Instance} (w : I.Site)
def space (v : I.Vertex) : I.Space :=
  let P := w.localTerm v
  let M := w.available v
  ⟨P,M,fun x => (List.finRange I.n).any (fun y => P y && (I.components M).cell y x)⟩
theorem space_iff {v x : I.Vertex} :
    (w.space v).V x = true ↔ ∃ y, w.localTerm v y = true ∧ I.Links (w.available v) y x := by
  simp [space,List.any_eq_true,mem_all,Links]

namespace Focus
variable {w : I.Site} {v : I.Vertex} {b : I.Batch} (h : w.Focus v b)
include h
theorem space_ok : (w.space v).Ok := by
  obtain ⟨a,_,ha,_⟩ := h.pair
  refine ⟨⟨a,ha⟩,fun x hx => w.space_iff.mpr ⟨x,hx,I.links_refl _ _⟩,?_⟩
  intro x y hx hy
  obtain ⟨p,hp,hl⟩ := w.space_iff.mp hx
  obtain ⟨q,hq,hr⟩ := w.space_iff.mp hy
  exact I.links_trans (I.links_symm hl) (I.links_trans (h.toNarrow.terminal_distance hp hq).1 hr)

theorem max_edge {C : I.Chart} {F : I.Edges} (hc : (w.space v).Sound C F) :
    root (w.localTerm v) C.d ≤ w.maxPrice v :=
  hc.root_le (h.toGood.max_nonneg v) (fun _ hs => h.toNarrow.bottleneck hs)
end Focus
end Site
end ConstrainedForest.Instance
