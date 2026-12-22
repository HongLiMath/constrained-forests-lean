import TradeBound
/-! Both service requests of a retained block are sent to distinct ordinary groups. -/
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

def servers := [o.parent,H.lead d M L a j o]
def mate (r : Branch I.n) := if r=o.parent then H.lead d M L a j o else o.parent
def mail (E : List (Rise I.n)) (r : Branch I.n) := E.filter fun w =>
  decide (r ∈ H.servers d M L a j w)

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
include t

omit t in
theorem served (ho : o ∈ H.keptPosts d M L a j S) :
    r ∈ H.servers d M L a j o ↔ H.Partners d M L a j o r (H.mate d M L a j o r) := by
  have hp := retained_main ho
  simp only [servers,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (rfl|rfl)
    · rw [mate,if_pos rfl];exact hp
    · rw [mate,if_neg (lead_apart hp.1)];exact partner_swap hp
  exact fun he => he.2.imp And.left And.right

omit t in
theorem partner_member (hp : H.Partners d M L a j o r v) : r ∈ H.servers d M L a j o := by
  simp only [servers,List.mem_cons,List.not_mem_nil,or_false]
  exact hp.2.imp And.left And.right

omit t in
theorem partner_mate (hp : H.Partners d M L a j o r v) : H.mate d M L a j o r=v := by
  rcases hp with ⟨hd,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact if_pos rfl
  · exact if_neg (lead_apart hd)

omit t in
theorem server_pair (ho : o ∈ H.keptPosts d M L a j S) (hp : H.Partners d M L a j o r v) :
    Subfamily (H.ordList L a) [r,v] ∧
    ∀ w, w ∈ H.servers d M L a j o ↔ w ∈ [r,v] := by
  refine ⟨⟨by simp [partner_apart hp],by simp [InSet,(serving_ord ho hp).1,
    (serving_ord ho (partner_swap hp)).1]⟩,?_⟩
  rcases hp.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [servers,or_comm]

omit t in
theorem servers_sub (ho : o ∈ H.keptPosts d M L a j S) :
    Subfamily (H.ordList L a) (H.servers d M L a j o) :=
  (server_pair ho (retained_main ho)).1

omit t in
theorem mail_iff : o ∈ H.mail d M L a j E r ↔ o ∈ E ∧ r ∈ H.servers d M L a j o := by
  simp [mail]

theorem server_no_stop (ho : o ∈ H.keptPosts d M L a j S) (hq : q ∈ H.stops d M L a j S o) :
    q ∉ H.servers d M L a j o := by
  intro hv
  have hb := (stops_iff.mp hq).2.1
  exact (superior_iff.mp (t.serving_senior ho ((served ho).mp hv))).2 hb

end Sampled
end ConstrainedForest.Instance.TrailSystem
