import TradeConflicts
/-! Local hypotheses on proposed primary edges, supplementary equalities and bridge sides. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open BSet Planar Strata Kruskal Off FG Law
variable {I : Instance} {α : Type}

namespace Trades
variable {H : I.TrailSystem} {d : Table I.n} {M : Engine I} {L : Book I.n} {a : I.Cut → Bool}
    {j : Nat} {q r v w : Branch I.n} {S : Choice I} {s : I.Site} {W C F T : Rat}
    {A : Trades I α} {i k l : α} {m : Move I} {g : α → Option (Move I)}
    {e f : Edge I.Vertex} {X U V Y Z : I.Cut} {ρ : Rat}

variable (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (L : Book I.n)
    (a : I.Cut → Bool) (S : Choice I) (A : Trades I α) (i : α) (m : Move I)

structure Change : Prop where
  valid : ∀ r ∈ A.used i, r.owns (some (m.main r).1) (some (m.main r).2)=true
  actual : Supported (verts H.K) m.roads
  realizes : ∀ X, Stable m.roads X → Stable (A.exposed i m) X
  nonneg : 0 ≤ m.debit
  budget : rs m.roads (actualFee d) ≤ rs (A.used i) Branch.p + m.debit

def Paired (q : Branch I.n) : Prop :=
  (Stable m.extra (A.sideAt i q) ∧ H.need (A.sideAt i q)=false) ∨
  ∃ e ∈ m.extra, H.P e.1=true ∧ H.P e.2=true ∧ straddles (A.sideAt i q) e=true ∧
    ∀ r ∈ A.wanted i, straddles (A.sideAt i r) e=true →
      Stable m.extra (mixCut (A.sideAt i q) (A.sideAt i r)) ∧
      H.need (mixCut (A.sideAt i q) (A.sideAt i r))=false

structure Protected (q : Branch I.n) : Prop where
  old : ∀ e ∈ H.sampleTree d M L a S, straddles (A.sideAt i q) e=true →
    e=repEdge M S q ∨ ∃ r ∈ A.used i, e=repEdge M S r
  new : Stable ((A.used i).map m.main) (A.sideAt i q)
  cross : straddles (A.sideAt i q) (repEdge M S q)=true
  pair : Paired H A i m q

structure Organization : Prop where
  distinct : A.slots.Nodup
  groups : ∀ i ∈ A.slots, Subfamily (H.ordList L a) (A.used i)
  demands : ∀ i ∈ A.slots, Subfamily (H.ordList L a) (A.wanted i)
  separate : ∀ i ∈ A.slots, ∀ q ∈ A.wanted i, q ∉ A.used i
  together : ∀ i ∈ A.slots, ∀ k ∈ A.slots, ∀ q ∈ A.wanted i, q ∈ A.wanted k →
    A.clash i k=true

structure Correct : Prop extends Organization H L a A where
  valid : ∀ i ∈ A.slots, (A.law i).Valid
  changes : ∀ i ∈ A.slots, ∀ m, (A.law i).Occurs m → Change H d A i m
  protects : ∀ i ∈ A.slots, ∀ m, (A.law i).Occurs m →
    ∀ q ∈ A.wanted i, Protected H d M L a S A i m q

variable {H d M L a S A i m}
theorem need_zero (hs : sub U H.P) (hf : I.f U=false) : H.need U=false := by
  have he : cap H.P U=U := by
    funext v; cases hu : U v with
    | false => simp [cap,hu]
    | true => simp [cap,hu,hs v hu]
  simp [need,he,hf]

theorem change_primary (hm : Change H d A i m) (hc : Stable m.roads X) (hq : q ∈ A.used i) :
    X (m.main q).1=X (m.main q).2 :=
  hm.realizes X hc _ (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨q,hq,rfl⟩)))
theorem change_extras (hm : Change H d A i m) (hc : Stable m.roads X) : Stable m.extra X :=
  (hm.realizes X hc).subset fun _ h' => List.mem_append.mpr (.inr h')

end Trades
end ConstrainedForest.Instance.TrailSystem
