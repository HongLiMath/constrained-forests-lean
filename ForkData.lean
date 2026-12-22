import QuotaSide
/-! Enumerate actual four-arm stars at vertices of the physical cluster. The four gates specify the required end types. -/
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

structure Fork (I : Instance) where
  hub : I.Vertex
  lp : I.Vertex
  ls : I.Vertex
  rp : I.Vertex
  rs' : I.Vertex
  deriving DecidableEq

structure Gates (I : Instance) where
  left : Bool → I.Cut
  right : Bool → I.Cut

def gate (σ : Rise I.n → Bool) (o o' : Rise I.n) : Gates I where
  left := fun b => H.tip d M L a j S o (if b then σ o else !(σ o))
  right := fun b => H.tip d M L a j S o' (if b then σ o' else !(σ o'))

def Fork.ports (g : Fork I) := [g.lp,g.ls,g.rp,g.rs']
def Fork.roads (g : Fork I) := g.ports.map (fun x => (g.hub,x))
def Fork.bill (g : Fork I) (d : Table I.n) :=
  d g.hub g.lp+d g.hub g.ls+d g.hub g.rp+d g.hub g.rs'

def Fork.propose (r : Branch I.n) (g : Fork I) : Move I where
  main := fun _ => (g.lp,g.rp)
  extra := [(g.lp,g.ls),(g.rp,g.rs')]
  roads := g.roads
  debit := rent r

def forks (r : Branch I.n) (D₀ : Gates I) :=
  ((verts H.K).flatMap fun z =>
    (verts (D₀.left false)).flatMap fun x =>
    (verts (D₀.left true)).flatMap fun y =>
    (verts (D₀.right false)).flatMap fun u =>
    (verts (D₀.right true)).map fun v => Fork.mk z x y u v).filter
    fun g => decide (g.bill d ≤ r.p+rent r)

def shipments (r : Branch I.n) (D₀ : Gates I) :=
  issue Fork.ports (H.portQuota d M r) (H.forks d r D₀)
def forkLaw (r : Branch I.n) (D₀ : Gates I) :=
  draw Fork.ports (H.portQuota d M r) (H.forks d r D₀)
def forkRule (r : Branch I.n) (D₀ : Gates I) := (H.forkLaw d M r D₀).push (Fork.propose r)
variable {D₀ : Gates I}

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
theorem fork_mem {g : Fork I} {D₀ : Gates I} : g ∈ H.forks d r D₀ ↔
    H.K g.hub=true ∧ D₀.left false g.lp=true ∧ D₀.left true g.ls=true ∧
    D₀.right false g.rp=true ∧ D₀.right true g.rs'=true ∧ g.bill d ≤ r.p+rent r := by
  cases g
  simp [forks,List.mem_flatMap]
  constructor
  · rintro ⟨⟨_,ha,_,hb,_,hc,_,hd,_,he,rfl,rfl,rfl,rfl,rfl⟩,hf⟩
    exact ⟨ha,hb,hc,hd,he,hf⟩
  rintro ⟨ha,hb,hc,hd,he,hf⟩
  exact ⟨⟨_,ha,_,hb,_,hc,_,hd,_,he,rfl,rfl,rfl,rfl,rfl⟩,hf⟩

omit t in
theorem fork_four (g : Fork I) : (g.ports).length ≤ 4 := Nat.le_refl 4

omit t in
theorem fork_live (g : Fork I) : ∃ x, x ∈ g.ports := ⟨g.lp,List.mem_cons_self⟩

omit t in
theorem fork_draw (g : Fork I) (hg : (H.forkLaw d M r D₀).Occurs g)
    (hn : ∀ x, 0 ≤ H.portQuota d M r x) : g ∈ H.forks d r D₀ :=
  GreedyPort.supported hn (fun z _ => fork_live z) hg

end Sampled
end ConstrainedForest.Instance.TrailSystem
