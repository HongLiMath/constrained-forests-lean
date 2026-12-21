import OuterDue
/-! Real links from each foreign interface. The exterior uses both
terminal ports and the core uses the first port. -/
set_option autoImplicit false
namespace ConstrainedForest
open Kruskal Rounding
variable {α β : Type}

def Leg.scaled (k : Rat) (a : Leg α) : Leg α := ⟨a.x,a.y,k*a.len⟩
def inflate (k : Rat) (xs : List (Leg α)) := xs.map (Leg.scaled k)
theorem span_inflate (k : Rat) (xs : List (Leg α)) : span (inflate k xs) = k*span xs := by
  rw [span,inflate,rs_map]
  exact rs_smul xs k Leg.len
theorem span_flat (xs : List α) (f : α → List (Leg β)) :
    span (xs.flatMap f) = rs xs (fun a => span (f a)) := rs_flat _ _ _
theorem span_below {xs : List (Leg α)} {f : Leg α → Bool} (h : ∀ a ∈ xs, 0 ≤ a.len) :
    span (xs.filter f) ≤ span xs := by
  rw [span,rs_filter]
  apply rs_mono
  intro a ha
  cases f a
  · rw [ind_false,Rat.zero_mul]; exact h a ha
  · rw [ind_true,Rat.one_mul]; exact Rat.le_refl

namespace Instance.TrailSystem
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n)
def hookAt (j : Key I) (p : Trail I) (q : Tile I) (b : I.Vertex) : LineSeg I :=
  ⟨H.socket d j p q,.site b,H.atInterface d j p q b⟩
def hooked (j : Key I) (p : Trail I) (q : Tile I) :=
  H.retain d j && !H.twice d j p && H.breaksTile d j p q

def hooksAt (outer : Bool) (j : Key I) (p : Trail I) (q : Tile I) : Lines I :=
  if H.hooked d j p q then
    let k := H.contacts d j p q
    let first := H.hookAt d j p q k.1
    if outer then [first,H.hookAt d j p q k.2] else [first]
  else []

def hooks (outer : Bool) (j : Key I) : Lines I :=
  H.G.flatMap (fun p => (H.tiles d p).flatMap (H.hooksAt d outer j p))

variable {H d} {p : Trail I} {q : Tile I} {j : Key I} {y : I.Point} {s : LineSeg I} {b : Bool}
theorem hooked_iff : H.hooked d j p q = true ↔
    H.retain d j = true ∧ H.twice d j p = false ∧ H.breaksTile d j p q = true := by
  simp [hooked,and_assoc]

theorem hook_in (he : s ∈ H.hooksAt d b j p q) :
    H.hooked d j p q = true ∧
      (s = H.hookAt d j p q (H.contacts d j p q).1 ∨
       (b=true ∧ s = H.hookAt d j p q (H.contacts d j p q).2)) := by
  cases b <;> by_cases hh : H.hooked d j p q = true <;> simp_all [hooksAt]

theorem hooks_in (he : s ∈ H.hooks d b j) :
    ∃ p ∈ H.G, ∃ q ∈ H.tiles d p, s ∈ H.hooksAt d b j p q := by
  simpa only [hooks,List.mem_flatMap] using he

namespace Placed
variable (h : H.Placed d y)
include h
theorem hook_fair (hp : p ∈ H.G) (hj : j ∈ H.groups d)
    (hq : q ∈ H.tiles d p) (hb : H.breaksTile d j p q = true) {a : I.Vertex}
    (ha : H.P a = true) : H.Fair d (H.hookAt d j p q a) := by
  obtain ⟨hl,hr⟩ := h.tile_range hp hq (h.interface_on hp hj hq hb)
  have he := h.location (h.ground hp _ (mem_tiles.mp hq).1.mem) hl hr
  have ht := h.contained _ ha
  exact ⟨he.nn _ ht,he.profile,h.profile ht,(he.contact _ ht).restrict h.contained⟩

theorem hook_spec (hj : j ∈ H.groups d) (hs : s ∈ H.hooks d b j) :
    H.Fair d s ∧ ∃ a, H.P a = true ∧ s.y = .site a ∧ s.len = s.x.dist d a := by
  obtain ⟨p,hp,q,hq,he⟩ := hooks_in hs
  obtain ⟨hh,he⟩ := hook_in he
  have hb := (hooked_iff.mp hh).2.2
  have ht := h.key_terms (start_key (h.contacts_spec hp hj hq hb).1)
  rcases he with rfl|⟨_,rfl⟩
  · exact ⟨h.hook_fair hp hj hq hb ht.1,_,ht.1,rfl,rfl⟩
  · exact ⟨h.hook_fair hp hj hq hb ht.2,_,ht.2,rfl,rfl⟩
end Placed
end Instance.TrailSystem
end ConstrainedForest
