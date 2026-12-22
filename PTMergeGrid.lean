import PTEventGrid
import PTLocal
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! A new price can involve the cost of an arbitrary winning edge set. We only need its incidence vector. This keeps the price increase additive in binary height even for nested calls. -/
open Instance BSet
set_option maxHeartbeats 1000000
namespace Contraction
variable {I : Instance} {d k : Nat}

def PricesAt (J : Instance) (b : Nat) :=
  ∃ d, Scale d b ∧ ∀ e, OnGrid d b (J.price e)

def increment (I : Instance) := 4*(I.m+1)+I.n+6
pt_derive increment

theorem event {q : I.Event} (h : OnGrid d k q.dt) : OnGrid d (k+I.n) q.gainTime := by
  unfold Event.gainTime count mass
  rw [← rs_smul]
  exact OnGrid.range (fun _ => h.toggle _)

theorem merge (w : I.Site) (xs : List I.Edges) (h : PricesAt I k) :
    PricesAt (w.plan xs).child (k+increment I) := by
  obtain ⟨d,hd,he⟩ := h
  obtain ⟨hl,a,ha,hf,ht⟩ := Growth.durations (I:=w.G) w.M w.G.initial (I.m+1)
    (d:=d) (k:=k) he
  let u := k+3*(I.m+1)
  let z := u+I.n+(I.m+1)
  change w.qs.length ≤ I.m+1 at hl
  change ∀ e, OnGrid (d*a) u (w.finish.d e) at hf
  change ∀ q ∈ w.qs, OnGrid (d*a) u q.dt at ht
  have hp : ∀ e, OnGrid (d*a) u (I.price e) := fun e => (he e).enlarge ha
  have hy : OnGrid (d*a) z w.Y := by
    have hv : ∀ q ∈ w.qs, OnGrid (d*a) (u+I.n) q.gainTime := fun q hq => event (ht q hq)
    exact (OnGrid.sum hv).mono (Nat.add_le_add_left hl _)
  have hD : OnGrid (d*a) z w.D := (OnGrid.sum ht).mono (by unfold z; omega)
  have hb : OnGrid (d*a) (z+2) w.baseCost := by
    rw [Site.baseCost,Rat.mul_comm 2,Rat.mul_comm 2]
    exact hy.double.sub hD.double
  have hc : OnGrid (d*a) (z+2) (w.C xs) := by
    unfold Site.C
    rw [← I.price_actual]
    exact (OnGrid.subset (I:=I) hp _).mono (by unfold z; omega)
  have hm : OnGrid (d*a*2) (z+4) (w.premium xs) := (hb.sub hc).half
  have hj (v : I.Vertex) : OnGrid (d*a) z (w.G.idle w.qs v) := by
    apply (OnGrid.sum (xs:=w.qs) (k:=u) (f:=fun q => q.idle v)
      (fun q hq => (ht q hq).toggle _)).mono
    unfold z
    omega
  have hr (v : I.Vertex) : OnGrid (d*a) z (w.res w.ref v) := by
    unfold Site.res dist
    exact (OnGrid.subset (I:=w.G) hf _).mono
      (by change u+I.m ≤ z; unfold z; omega)
  have h₀ (e : Fin I.m) : OnGrid (d*a*2) (z+4) (w.b₀ e) :=
    (((hr _).add (hj _)).enlarge Scale.two).mono (by omega)
  have hs (e : Fin I.m) : OnGrid (d*a*2) (z+5) (w.safe xs e) := by
    unfold Site.safe
    split
    · exact (h₀ e).add hm
    exact .zero ..
  refine ⟨d*a*2,((hd.mul ha).mul Scale.two).mono (by unfold increment; omega),?_⟩
  intro e
  change OnGrid _ _ (I.nextPrice w.U (w.safe xs) e)
  rw [show k+increment I=z+6 by unfold increment z u; omega]
  apply OnGrid.add
  · split
    · exact .zero ..
    exact ((hp e).enlarge Scale.two).mono (by unfold z; omega)
  unfold chargeOn
  split
  · exact hs e
  exact .zero ..

theorem decision_merge (R : Subroutines) (y : I.Point) {p : I.Plan}
    (eq : decision R I y = .merge p) (h : PricesAt I k) :
    PricesAt p.child (k+increment I) := by
  unfold decision guarded regional tryRegion at eq
  split at eq
  · contradiction
  split at eq
  · contradiction
  split at eq
  · dsimp only at eq
    unfold Batch.action at eq
    split at eq
    · contradiction
    cases eq
    exact merge _ _ h
  contradiction
end Contraction
end ConstrainedForest.PT
