import FarChoice
/-! A failed packing leaves no cheap star on residual terminals. Pruning loses at most four times the total issue. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet Cuts FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (a : I.Cut → Bool) (N : Decomposer (Link I)) (j : Nat) (q : Branch I.n)

variable (S : Choice I)
variable (o : Rise I.n) 

open Paint
variable {colors₀ : Fin 2 → I.Cut} {r₁ r₂ w : Branch I.n} {y₀ y₁ : I.Vertex}

open Trades
variable {E E' : List (Rise I.n)} {m : Move I} {h₁ h₂ : Link I}

variable {π : Edge I.Vertex → Bool} {B₁ B₂ B₃ B₄ : Bid I} {m₁ m₂ : Law (Bid I)}

variable {σ σ' : Rise I.n → Bool} {U₀ V₀ : Bool → I.Cut}

variable {A₁ : Trades I (Branch I.n)} {op : Law (Move I)} {δ : Bool} {o₁ o₂ : Rise I.n}

variable {θ : Branch I.n → Rise I.n → Bool} {Ω : Branch I.n → Law (Move I)}

variable {ν : Law (Move I)} {P₀ : Move I → Bool}

variable {π' : Edge I.Vertex → Bool}

open GreedyPort
variable {x₁ x₂ y₂ z₁ z₂ : I.Vertex} {A' B' : I.Cut}

variable {D₀ : Gates I} {g g' : Fork I} {L₀ : List (Fork I)}

variable {D₁ : Gates I} {k₀ k₁ : Key I} {p₀ : Trail I} {y₃ : I.Vertex}

def spare (r : Branch I.n) (D₀ : Gates I) (U : I.Cut) : I.Cut := fun x =>
  U x && decide (0<balance Fork.ports (H.portQuota d M r) (H.forks d r D₀) x)
def spareGate (r : Branch I.n) (D₀ : Gates I) : Gates I where
  left := fun b => H.spare d M r D₀ (D₀.left b)
  right := fun b => H.spare d M r D₀ (D₀.right b)

variable {H d M L a N j q} {A B : I.Cut} {r v u : Branch I.n}
    {s : I.Site} {y : I.Point} {W C F T : Rat} {e : Link I}

variable {S : Choice I} {i k : Edge I.Vertex} {x z : I.Vertex} {X : I.Cut}

variable {U V Y Z D : I.Cut} {b c : Bool} {α β τ : Rat} {p l : Node I.n}

variable {o o' : Rise I.n} {Q R : Book I.n}

open Sampled
variable {f r' : Branch I.n} {j' : Key I} {G : Graph I.Vertex}

namespace Sampled
variable (t : H.Sampled d M L a W S) (h : H.Arena d M s) (hi : H.InitialBounds d M s W C F T)
    (ht : I.Tested s.y (H.inkRows d M)) (hn : ConvexRecovery N)
include t h

omit t h in
theorem spare_iff : H.spare d M r D₀ U x=true ↔ U x=true ∧
    0<balance Fork.ports (H.portQuota d M r) (H.forks d r D₀) x := by simp [spare]

omit t h in
theorem spare_sub : sub (H.spare d M r D₀ U) U := fun _ hx => (spare_iff.mp hx).1

omit t h in
theorem spare_cup : H.spare d M r D₀ (cup U V)=
    cup (H.spare d M r D₀ U) (H.spare d M r D₀ V) := by
  funext x;apply Bool.eq_iff_iff.mpr
  simp only [cup,spare_iff,Bool.or_eq_true]
  grind

omit t in
theorem spare_forbidden (g : Fork I) (hg : g ∈ H.forks d r (H.spareGate d M r D₀)) : False := by
  obtain ⟨hk,ha,hb,hc,hd,he⟩ := fork_mem.mp hg
  obtain ⟨ha,ha'⟩ := spare_iff.mp ha
  obtain ⟨hb,hb'⟩ := spare_iff.mp hb
  obtain ⟨hc,hc'⟩ := spare_iff.mp hc
  obtain ⟨hd,hd'⟩ := spare_iff.mp hd
  have ht : g ∈ H.forks d r D₀ := fork_mem.mpr ⟨hk,ha,hb,hc,hd,he⟩
  obtain ⟨x,hx,hz⟩ := GreedyPort.maximal (portQuota_nn h r) (fun z _ => fork_live z) _ ht
  simp only [Fork.ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> first
    | exact Rat.lt_irrefl (hz ▸ ha')
    | exact Rat.lt_irrefl (hz ▸ hb')
    | exact Rat.lt_irrefl (hz ▸ hc')
    | exact Rat.lt_irrefl (hz ▸ hd')

theorem spare_cost (hr : r ∈ H.ordList L a) (hu : Upstream r U) (D₀ : Gates I) :
    H.sourceCut d M r U ≤ H.sourceCut d M r (H.spare d M r D₀ U)+4*(H.shipments d M r D₀).total := by
  let X := H.spare d M r D₀ U
  have hs : sub X U := spare_sub
  have he := hu.split (H:=H) (d:=d) (M:=M) hs (diff_sub_left U X) (disj_symm (diff_disjoint _ _))
  rw [diff_union hs,←t.portQuota_total hr (hu.narrower (diff_sub_left U X))] at he
  rw [he]
  apply Rat.add_le_add_left.mpr
  apply GreedyPort.exhausted (portQuota_nn h r) (fun g _ => fork_live g)
    (verts_distinct _) (fun g _ => fork_four g)
  intro x hx hb
  have ha := mem_verts.mp hx
  exact Bool.noConfusion ((diff_disjoint U X x ha).symm.trans
    (spare_iff.mpr ⟨diff_sub_left _ _ _ ha,hb⟩))

end Sampled
end ConstrainedForest.Instance.TrailSystem
