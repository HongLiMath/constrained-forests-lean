import ConflictTest
/-! The terminal capacity graph, with an exterior node. Directed
endpoints are used only to index occurrences of undirected links. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet Paint Kruskal Off
section
variable {α : Type} {n : Nat}
def evaluate (G : List (Leg α)) (f : α → α → Rat) := rs G (fun e => e.len*f e.x e.y)
def wireUp (e : Leg (Fin n)) : Leg (Node n) := ⟨some e.x,some e.y,e.len⟩
theorem eval_append (G T : List (Leg α)) (f : α → α → Rat) :
    evaluate (G ++ T) f = evaluate G f + evaluate T f := rs_append _ _ _
theorem eval_nonneg {G : List (Leg α)} {f : α → α → Rat}
    (hn : ∀ e ∈ G, 0 ≤ e.len) (hf : ∀ a b, 0 ≤ f a b) : 0 ≤ evaluate G f :=
  rs_nonneg (fun _ he => Rat.mul_nonneg (hn _ he) (hf _ _))
theorem eval_cut (G : List (Leg α)) (X : BSet α) :
    evaluate G (fun a b => ind (X a != X b)) = boundary G X :=
  rs_congr (fun _ _ => Rat.mul_comm _ _)
end

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
def market := H.graph M.root ++ (H.outerLinks d M).map wireUp
theorem market_cut (X : I.Cut) :
    evaluate (H.market d M) (fun a b => ind (up X a != up X b)) = H.bar d M X := by
  rw [market,eval_append,eval_cut,H.graph_cost,bar,eval_cut,ConstrainedForest.boundary,rs_map]
  rfl
theorem market_sum (f : Node I.n → Node I.n → Rat) :
    evaluate (H.market d M) f = H.extra*f (some M.root) none +
      I.copySize * rs H.G (fun p => f p.src p.dst) +
      linkCost (fun x y => f (some x) (some y)) (H.outerLinks d M) := by
  rw [market,eval_append,graph,evaluate,rs_cons,rs_map,rs_smul,evaluate,rs_map]
  rfl

variable {H d M} {y : I.Point} (h : H.Placed d y) (hm : H.Ready M)
include h hm
theorem Placed.market_ok : Near.Suitable H.P (H.market d M) := by
  have hs := h.suitable hm.root
  have hl : legal H.P (H.outerLinks d M) := (h.outer_table hm).valid
  constructor
  · intro e he
    rcases List.mem_append.mp he with ht|ht
    · exact hs.nn _ ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    exact (hl _ ha).2.2
  · intro e he hd
    rcases List.mem_append.mp he with ht|ht
    · exact hs.ends _ ht hd
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    exact ⟨(hl _ ha).1,(hl _ ha).2.1⟩
  · intro X hx hn
    rw [← eval_cut,market_cut,bar,← graph_cost]
    exact Rat.le_trans (hs.lower _ hx hn)
      ((show ∀ a b : Rat, 0 ≤ b → a ≤ a+b by intros; grind) _ _ (hl.load X))
theorem Placed.bar_lower {X : I.Cut} (hx : sub X H.P) (hn : ∃ i, X i = true) :
    2 ≤ H.bar d M X := by
  rw [← market_cut,eval_cut]
  exact (h.market_ok hm).lower X hx hn

theorem Placed.market_ge {β : Type} (A : Palette I β) (o : β) {w : β → β → Rat}
    (hw : Charge w) :
    A.prescribed H o w ≤ evaluate (H.market d M)
      (fun a b => w (shade A.terminal o a) (shade A.terminal o b)) := by
  rw [market_sum]
  have ht := Rat.mul_nonneg H.extra_nonneg (hw.nn (shade A.terminal o (some M.root))
    (shade A.terminal o none))
  have hu := (h.outer_table hm).valid.cost (d:=fun a b =>
    w (shade A.terminal o (some a)) (shade A.terminal o (some b))) (fun _ _ _ _ => hw.nn _ _)
  exact (show ∀ x a b : Rat, 0 ≤ a → 0 ≤ b → x ≤ a+x+b by intros; grind) _ _ _ ht hu
end Instance.TrailSystem
end ConstrainedForest
