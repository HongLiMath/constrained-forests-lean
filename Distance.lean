import Links
/-! Finite shortest-path tables. A route is stored by its edge set.
The recurrence uses one materialized row of subproblems per round. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet

def tab {n : Nat} {α : Type} (f : Fin n → α) : Fin n → α :=
  let data := List.ofFn f
  fun i => data[i.val]'(by simp [data])

@[simp] theorem tab_eq {n : Nat} {α : Type} (f : Fin n → α) : tab f = f := by
  funext i
  simp [tab]

namespace Instance
variable (I : Instance)

def pick (c : I.Point) (p : I.Edges → Bool) (xs : List I.Edges) : I.Edges :=
  (argmin (fun F => I.priceOf F c) (xs.filter p)).getD nil

theorem pick_sub {c : I.Point} {p : I.Edges → Bool} {xs : List I.Edges} {M : I.Edges}
    (h : ∀ F ∈ xs, sub F M) : sub (I.pick c p xs) M := by
  unfold pick
  cases he : argmin (fun F => I.priceOf F c) (xs.filter p) with
  | none => exact nil_sub _
  | some F => exact h F (List.mem_filter.mp (argmin_spec he).1).1

theorem pick_spec {c : I.Point} {p : I.Edges → Bool} {xs : List I.Edges} {F : I.Edges}
    (hf : F ∈ xs) (hp : p F = true) :
    let H := I.pick c p xs
    H ∈ xs ∧ p H = true ∧ I.priceOf H c ≤ I.priceOf F c := by
  have h := List.mem_filter.mpr ⟨hf,hp⟩
  obtain ⟨G,hg⟩ := argmin_exists (w:=fun H => I.priceOf H c) ⟨_,h⟩
  obtain ⟨hmem,hb⟩ := argmin_spec hg
  unfold pick
  rw [hg]
  exact ⟨(List.mem_filter.mp hmem).1,(List.mem_filter.mp hmem).2,hb F h⟩

def extensions (M : I.Edges) (t : I.Vertex → I.Edges) (b : I.Vertex) : List I.Edges :=
  nil :: (((List.finRange I.m).filter M).map (fun e => cup (t (I.other e b)) (Proper.singleton e)))

def paths (M : I.Edges) (c : I.Point) (a : I.Vertex) : Nat → I.Vertex → I.Edges
  | 0 => fun _ => nil
  | k+1 =>
    let t := paths M c a k
    tab fun b => I.pick c (fun F => (I.components F).cell a b) (I.extensions M t b)

variable {M F : I.Edges} {c : I.Point} {a b : I.Vertex}

theorem paths_sub (k : Nat) (b : I.Vertex) : sub (I.paths M c a k b) M := by
  induction k generalizing b with
  | zero => exact nil_sub _
  | succ k ih =>
    rw [paths,tab_eq]
    apply I.pick_sub
    intro G hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact nil_sub _
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hg
      exact sub_cup (ih _) (point_sub (List.mem_filter.mp he).2)

theorem paths_self (k : Nat) (a : I.Vertex) :
    I.Links (I.paths M c a k a) a a ∧ I.priceOf (I.paths M c a k a) c ≤ 0 := by
  refine ⟨I.links_refl _ _,?_⟩
  cases k with
  | zero => rw [paths,I.zero_price]; exact Rat.le_refl
  | succ k =>
    rw [paths,tab_eq]
    have h := (I.pick_spec (c:=c) (p:=fun F => (I.components F).cell a a)
      (xs:=I.extensions M (I.paths M c a k) a) (F:=nil)
      List.mem_cons_self (I.links_refl _ _)).2.2
    rwa [I.zero_price] at h

theorem paths_spec (hc : ∀ e, M e = true → 0 ≤ c e) (k : Nat)
    (hl : I.Links F a b) (hs : sub F M) (hk : card F ≤ k) :
    I.Links (I.paths M c a k b) a b ∧ I.priceOf (I.paths M c a k b) c ≤ I.priceOf F c := by
  induction k generalizing F b with
  | zero =>
    by_cases he : a = b
    · subst b
      exact ⟨I.links_refl _ _,Rat.le_trans (I.paths_self _ _).2
        (I.price_nonneg (fun e he => hc e (hs e he)))⟩
    obtain ⟨e,he,ho,_⟩ := I.last_edge hl he
    have := card_strict (I.avoid_sub F b) he ho
    omega
  | succ k ih =>
    by_cases he : a = b
    · subst b
      exact ⟨I.links_refl _ _,Rat.le_trans (I.paths_self _ _).2
        (I.price_nonneg (fun e he => hc e (hs e he)))⟩
    obtain ⟨e,he,ho,hj,hend⟩ := I.last_edge hl he
    have hsub := I.avoid_sub F b
    have hlt := card_strict hsub he ho
    obtain ⟨hroute,hprice⟩ := ih hj (sub_trans hsub hs) (by omega)
    let P := I.paths M c a k (I.other e b)
    let H := cup P (Proper.singleton e)
    have hmem : H ∈ I.extensions M (I.paths M c a k) b :=
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨mem_all e,hs e he⟩,rfl⟩)
    have hbest := I.pick_spec (c:=c) (p:=fun F => (I.components F).cell a b)
      hmem (I.links_join hroute hend)
    have h1 := I.price_union (F:=P) (H:=Proper.singleton e) hc (I.paths_sub _ _)
    rw [I.point_price] at h1
    have h2 := I.price_with_edge (fun d hd => hc d (hs d hd)) hsub he ho
    rw [paths,tab_eq]
    refine ⟨hbest.2.1,Rat.le_trans hbest.2.2 (Rat.le_trans h1 ?_)⟩
    exact Rat.le_trans (Rat.add_le_add_right.mpr hprice) h2

def route (M : I.Edges) (c : I.Point) (a b : I.Vertex) := I.paths M c a I.m b
def dist (M : I.Edges) (c : I.Point) (a b : I.Vertex) := I.priceOf (I.route M c a b) c

theorem route_sub : sub (I.route M c a b) M := I.paths_sub _ _
theorem route_links (hc : ∀ e, M e = true → 0 ≤ c e) (h : I.Links M a b) :
    I.Links (I.route M c a b) a b := (I.paths_spec hc _ h (sub_refl _) (card_le_n _)).1

theorem dist_le (hc : ∀ e, M e = true → 0 ≤ c e) (h : I.Links F a b) (hf : sub F M) :
    I.dist M c a b ≤ I.priceOf F c := (I.paths_spec hc _ h hf (card_le_n _)).2

theorem dist_pos_or_zero (hc : ∀ e, M e = true → 0 ≤ c e) (a b : I.Vertex) :
    0 ≤ I.dist M c a b := I.price_nonneg (fun e he => hc e (I.route_sub e he))

theorem dist_self (hc : ∀ e, M e = true → 0 ≤ c e) (a : I.Vertex) :
    I.dist M c a a = 0 := by
  have h := I.dist_le hc (I.links_refl nil a) (nil_sub M)
  rw [I.zero_price] at h
  have := I.dist_pos_or_zero hc a a
  grind

end Instance
end ConstrainedForest
