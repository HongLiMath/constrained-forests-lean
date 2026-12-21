import Distance
/-! Residual metrics and unions of paths for an arbitrary request list. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance
open BSet
variable (I : Instance) {M : I.Edges} {c : I.Point} {a b d : I.Vertex}

theorem dist_sym (hc : ∀ e, M e = true → 0 ≤ c e) (h : I.Links M a b) :
    I.dist M c a b = I.dist M c b a :=
  Rat.le_antisymm (I.dist_le hc (I.links_symm (I.route_links hc (I.links_symm h))) I.route_sub)
    (I.dist_le hc (I.links_symm (I.route_links hc h)) I.route_sub)

theorem dist_tri (hc : ∀ e, M e = true → 0 ≤ c e) (h : I.Links M a b) (k : I.Links M b d) :
    I.dist M c a d ≤ I.dist M c a b + I.dist M c b d :=
  Rat.le_trans (I.dist_le hc (I.links_join (I.route_links hc h) (I.route_links hc k))
    (sub_cup I.route_sub I.route_sub)) (I.price_union hc I.route_sub)

theorem dist_edge (hc : ∀ e, M e = true → 0 ≤ c e) {e : Fin I.m} (he : M e = true) :
    I.dist M c (I.left e) (I.right e) ≤ c e := by
  have h : I.Links (Proper.singleton e) (I.left e) (I.right e) :=
    I.edge_connected (e:=e) (by simp [Proper.singleton])
  have hv := I.dist_le hc h (point_sub he)
  rwa [I.point_price] at hv

theorem dist_diff (hc : ∀ e, M e = true → 0 ≤ c e) {e : Fin I.m} (he : M e = true)
    (ha : I.Links M a (I.left e)) :
    I.dist M c a (I.left e)-I.dist M c a (I.right e) ≤ c e ∧
    I.dist M c a (I.right e)-I.dist M c a (I.left e) ≤ c e := by
  have hl : I.Links M (I.left e) (I.right e) := I.edge_connected he
  have h1 := I.dist_tri hc ha hl
  have h2 := I.dist_tri hc (I.links_trans ha hl) (I.links_symm hl)
  have := I.dist_edge hc he
  have := I.dist_sym hc hl
  constructor <;> grind

theorem dist_flat {F : I.Edges} (hc : ∀ e, M e = true → 0 ≤ c e)
    (hs : sub F M) (hz : ∀ e, F e = true → c e = 0) (hl : I.Links F a b) :
    I.dist M c a b = 0 := by
  have h := I.dist_le hc hl hs
  have he : I.priceOf F c = 0 := by
    apply rs_eq_zero
    intro e _
    cases ha : F e with
    | true => rw [hz e ha,Rat.mul_zero]
    | false => simp [integral,ha]
  rw [he] at h
  exact Rat.le_antisymm h (I.dist_pos_or_zero hc _ _)

def pathsTo (M : I.Edges) (c : I.Point) (a : I.Vertex) : List I.Vertex → I.Edges
  | [] => nil
  | u::us => cup (I.route M c a u) (pathsTo M c a us)

theorem pathsTo_spec (hc : ∀ e, M e = true → 0 ≤ c e)
    {R : List I.Vertex} (h : ∀ u ∈ R, I.Links M a u) :
    let F := I.pathsTo M c a R
    sub F M ∧ I.priceOf F c ≤ rs R (I.dist M c a) ∧ ∀ u ∈ R, I.Links F a u := by
  induction R with
  | nil =>
    refine ⟨nil_sub _,?_,by simp⟩
    rw [pathsTo,I.zero_price,rs_nil]
    exact Rat.le_refl
  | cons u us ih =>
    obtain ⟨hs,hw,hl⟩ := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    rw [pathsTo,rs_cons]
    refine ⟨sub_cup I.route_sub hs,
      Rat.le_trans (I.price_union hc I.route_sub) (Rat.add_le_add_left.mpr hw),?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact I.links_sub (inl_sub _ _) (I.route_links hc (h _ List.mem_cons_self))
    · exact I.links_sub (inr_sub _ _) (hl _ hv)

def accommodate (M : I.Edges) (qs : I.History) (t : I.EventState)
    (a : I.Vertex) (R : List I.Vertex) :=
  I.restore R qs (I.pathsTo M t.d a R)

theorem accommodate_spec {qs : I.History} {t : I.EventState} {R : List I.Vertex}
    (h : I.Grows M I.initial qs t) (hr : ∀ u ∈ R, I.Links M a u) :
    let J := I.accommodate M qs t a R
    I.feasible J ∧ (∀ u ∈ R, ∀ v ∈ R, I.Links J u v) ∧ sub J M ∧
      I.cost J ≤ 2*I.growth qs - 2*I.time qs +
        rs R (fun u => I.dist M t.d a u + I.idle qs u) := by
  let X := I.pathsTo M t.d a R
  obtain ⟨ok,hf⟩ := h.terminal_ok
  obtain ⟨hs,hw,hl⟩ := I.pathsTo_spec ok.nonneg hr
  have ha : (I.extraNet R).feasible (cup t.F X) := by
    rw [I.augment_spec]
    refine ⟨I.feasible_mono (inl_sub _ _) hf,?_⟩
    intro u hu v hv
    exact I.links_sub (inr_sub _ _) (I.links_trans (I.links_symm (hl u hu)) (hl v hv))
  obtain ⟨hfeas,hsub,hcost⟩ := I.restore_spec h R ha hs
  obtain ⟨hfs,hc⟩ := (I.augment_spec _ _).mp hfeas
  refine ⟨hfs,hc,hsub,Rat.le_trans hcost ?_⟩
  rw [rs_add]
  change I.priceOf X t.d ≤ _ at hw
  grind

end ConstrainedForest.Instance
