import BranchRows
/-! Keep occurrences of trails and table links, not just endpoint
pairs, so a sampled link still names its path. Reserve links are used
only in the auxiliary spanning tree construction. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Off Kruskal BSet Strata

inductive Link (I : Instance)
  | path (p : Trail I)
  | table (e : Leg I.Vertex)
  | access (a : I.Vertex)
  | reserve (a b : I.Vertex)

variable {I : Instance}

namespace Link
def src : Link I → Node I.n
  | path p => p.src
  | table e => some e.x
  | access a => some a
  | reserve a _ => some a
def dst : Link I → Node I.n
  | path p => p.dst
  | table e => some e.y
  | access _ => none
  | reserve _ b => some b

def rate (H : I.TrailSystem) : Link I → Rat
  | path _ => I.copySize
  | table e => e.len
  | access _ => H.extra
  | reserve _ _ => 0
def length (H : I.TrailSystem) (d : Table I.n) : Link I → Rat
  | path p => H.pathCost p
  | table e => d e.x e.y
  | access _ => 0
  | reserve a b => d a b
def tinted (H : I.TrailSystem) (d : Table I.n) : Link I → Bool
  | path p => H.anyGreen d p
  | _ => false

variable (H : I.TrailSystem) (d : Table I.n) (e : Link I)
def capacity : Leg (Node I.n) := ⟨e.src,e.dst,e.rate H⟩
def price := pairFee (H.coarseBott d) e.src e.dst
def live := decide (0 < e.price H d)
def premiumCost := posPart (e.length H d-e.price H d)
def ticket := e.price H d + e.premiumCost H d
def extraCost := if e.live H d then e.premiumCost H d else 0
def grayCost := if e.tinted H d then 0 else e.price H d
def localAt (q : Branch I.n) := q.owns e.src e.dst

theorem ticket_is_max : e.ticket H d =
    if e.length H d ≤ e.price H d then e.price H d else e.length H d := by
  unfold ticket premiumCost posPart
  exact (show ∀ a b : Rat, b+(if 0 ≤ a-b then a-b else 0) =
    if a ≤ b then b else a by intros; split <;> split <;> apply Rat.le_antisymm <;> grind) _ _
theorem premium_nn : 0 ≤ e.premiumCost H d := (posPart_bounds _).1
theorem length_bound : e.length H d ≤ e.ticket H d := by
  rw [ticket_is_max]; split
  · assumption
  · exact Rat.le_refl
theorem ticket_ge : e.price H d ≤ e.ticket H d := by
  exact (show ∀ a b : Rat, 0 ≤ b → a ≤ a+b by intros; grind) _ _ (e.premium_nn H d)
theorem path_price (p : Trail I) : (path p).price H d = H.rounded d (H.keyPrice d p) := by
  obtain ⟨(_|a),(_|b),es⟩ := p <;>
    simp only [price,src,dst,pairFee,keyPrice,Wire.levelPrice,H.coarse_zero'] <;> rfl
theorem table_price (a : Leg I.Vertex) : (table a).price H d = H.coarseBott d a.x a.y := rfl
end Link

variable (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
def inventory := Link.access M.root :: (H.G.map Link.path ++ (H.outerLinks d M).map Link.table)
def spend (f : Link I → Rat) := rs (H.inventory d M) (fun e => e.rate H*f e)
def Jex := H.spend d M (Link.extraCost H d)
def Jng := H.spend d M (Link.grayCost H d)
def localList (q : Branch I.n) := (H.inventory d M).filter (fun e => e.localAt q)

theorem capacity_graph :
    (H.inventory d M).map (Link.capacity H) = H.market d M := by
  rw [inventory,List.map_cons,List.map_append,List.map_map,List.map_map,market,graph,
    List.cons_append]
  rfl

theorem spend_sum (f : Link I → Rat) :
    H.spend d M f = H.extra*f (.access M.root) + (I.copySize*rs H.G (fun p => f (.path p)) +
      rs (H.outerLinks d M) (fun a => a.len * f (.table a))) := by
  rw [spend,inventory,rs_cons,rs_append,rs_map,rs_map,← rs_smul]
  rfl

theorem spend_eval (w : Node I.n → Node I.n → Rat) :
    H.spend d M (fun e => w e.src e.dst) = evaluate (H.market d M) w := by
  rw [← capacity_graph,evaluate,rs_map]; rfl

theorem local_load (q : Branch I.n) :
    rs (H.localList d M q) (Link.rate H) = Strata.load (H.market d M) q := by
  rw [localList,rs_filter,Strata.load,← H.spend_eval]
  exact rs_congr fun _ _ => Rat.mul_comm _ _

variable {H d M} {e : Link I} {q : Branch I.n} {L : Book I.n}
theorem local_fee (hc : H.Coarse d L) (hq : q ∈ L) (he : e.localAt q = true) :
    e.price H d = q.p ∧ e.live H d = true := by
  obtain ⟨_,hl,hr⟩ := hc.member _ hq
  have hp : e.price H d = q.p := hr.price hl he
  exact ⟨hp,decide_eq_true (by rw [hp]; exact hr.pos)⟩

theorem rate_nn {y : I.Point} (h : H.Placed d y) (hm : H.Ready M)
    (he : e ∈ H.inventory d M) : 0 ≤ e.rate H := by
  have hs : e.capacity H ∈ H.market d M := by
    rw [← capacity_graph]; exact List.mem_map.mpr ⟨_,he,rfl⟩
  exact (h.market_ok hm).nn _ hs
end ConstrainedForest.Instance.TrailSystem
