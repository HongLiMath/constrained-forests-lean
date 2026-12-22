import OptionalLink
/-! One capped selection realizes the truncated total mass of every nested event exactly. -/
set_option autoImplicit false
namespace ConstrainedForest.PrefixLaw
open Kruskal
variable {α β : Type} {xs ys : List α} {V : List β} {p : β → α → Bool}
    {f w : α → Rat} {a b c x y z : Rat} {u : α} {q r : β} {m : Law α}

def pool (xs : List α) (w : α → Rat) (p : β → α → Bool) (V : List β) (c : Rat) :=
  takeMass w (line xs p V) c
def lottery (xs : List α) (w : α → Rat) (p : β → α → Bool) (V : List β) (c : Rat) :=
  optional (pool xs w p V c)

theorem line_nn (hn : Nonnegative xs w) : Nonnegative (line xs p V) w :=
  fun u hu => hn u (line_mem.mp hu)

theorem pool_nn (hn : Nonnegative xs w) (hc : 0 ≤ c) :
    Nonnegative (pool xs w p V c) Outcome.prob :=
  fun _ hi => (take_support (line_nn hn) hc hi).2

theorem pool_cap (hn : Nonnegative xs w) (hc : 0 ≤ c) : (pool xs w p V c).total ≤ c := by
  have he := take_prefix (P:=fun _ => true) (xs:=line xs p V)
    (line_nn hn) (order_all fun _ _ _ _ _ => rfl) hc
  unfold Law.event at he
  simp only [ind_true,Law.mean_one] at he
  rw [pool,he]
  exact least_left _ _

theorem valid (hn : Nonnegative xs w) (hc : 0 ≤ c) (hu : c < 1) :
    (lottery xs w p V c).Valid :=
  optional_valid (pool_nn hn hc) (le_lt (pool_cap hn hc) hu)

theorem support (hn : Nonnegative xs w) (hc : 0 ≤ c) {us : List α}
    (he : (lottery xs w p V c).Occurs us) : us=[] ∨ ∃ u ∈ xs, us=[u] := by
  obtain ⟨i,hi,rfl⟩ := he
  rcases optional_mem hi with ht|⟨j,hj,ht⟩
  · exact .inl ht
  exact .inr ⟨_,line_mem.mp (take_support (line_nn hn) hc hj).1,ht⟩

theorem price (hn : Nonnegative xs w) (hc : 0 ≤ c) (hx : 0 ≤ x) (hf : Nonnegative xs f) :
    (lottery xs w p V c).mean (fun l => rs l (fun u => x+f u)) ≤
      c*x+rs xs (fun u => w u*f u) := by
  rw [lottery,optional_cost (pool_nn hn hc),Law.mean_add,Law.mean_const]
  apply price_add (Rat.mul_le_mul_of_nonneg_right (pool_cap hn hc) hx)
  rw [←line_sum xs p V (fun u => w u*f u)]
  exact take_cost (line_nn hn) (line_nn hf) _

theorem chance (hn : Nonnegative xs w) (hc : 0 ≤ c) (hs : Nested xs p V) (hq : q ∈ V) :
    (lottery xs w p V c).event (fun l => l.any (p q)) =
      least c (rs xs (fun u => w u*ind (p q u))) := by
  rw [lottery,optional_event (pool_nn hn hc),pool,
    take_prefix (line_nn hn) (initial hs hq) hc,line_sum]
#print axioms chance
end ConstrainedForest.PrefixLaw
