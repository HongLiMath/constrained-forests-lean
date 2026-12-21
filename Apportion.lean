import LocalRewind
/-! Sum identities for the growth and the ledger entries of strips. -/
set_option autoImplicit false
namespace ConstrainedForest
open BSet
variable {n : Nat}
def portion (S : BSet (Fin n)) (f : Fin n → Rat) :=
  rs (List.finRange n) (fun u => ind (S u)*f u)
theorem portion_le {S : BSet (Fin n)} {f : Fin n → Rat} (hf : ∀ u, 0 ≤ f u) :
    portion S f ≤ rs (List.finRange n) f := by
  apply rs_mono_fin
  intro v
  have he := Rat.mul_le_mul_of_nonneg_right (ind_le (S v)) (hf v)
  rwa [Rat.one_mul] at he
theorem portion_ge {S : BSet (Fin n)} {f : Fin n → Rat} (hf : ∀ u, 0 ≤ f u)
    {u : Fin n} (hu : S u = true) : f u ≤ portion S f := by
  have h := rs_ge (xs:=List.finRange n) (f:=fun v => ind (S v)*f v)
    (fun v _ => Rat.mul_nonneg (ind_nonneg _) (hf v)) (mem_all u)
  dsimp only at h
  rwa [hu,ind_true,Rat.one_mul] at h
theorem portion_nonneg {S : BSet (Fin n)} {f : Fin n → Rat} (hf : ∀ u, 0 ≤ f u) :
    0 ≤ portion S f := rs_nonneg (fun v _ => Rat.mul_nonneg (ind_nonneg _) (hf v))

theorem ind_and (x y : Bool) : ind (x && y) = ind x * ind y := by cases x <;> cases y <;> simp

namespace Instance.Site
variable {I : Instance} (w : I.Site)
def Ypart (v : I.Vertex) := w.G.localGrowth (w.strip v) w.qs
def Epart (v : I.Vertex) :=
  rs w.qs (fun q => q.dt*portion (w.strip v) (w.surplus q.partition))
def Tpart (v : I.Vertex) := portion (w.strip v) (w.G.last w.finish.B w.qs)
def plain (v : I.Vertex) := I.withinF w.defaultF (w.strip v)

theorem portion_total (f : I.Coord) :
    rs (List.finRange I.n) (fun v => portion (w.strip v) f) = portion w.kept f := by
  unfold portion
  rw [rs_swap]
  apply rs_congr
  intro u _
  rw [rs_one (a:=w.zones.rep u)]
  · have he : w.strip (w.zones.rep u) u = w.kept u := by
      apply Bool.eq_iff_iff.mpr
      rw [w.strip_iff]
      simp
    rw [he]
  · intro v hv
    have hn : w.strip v u = false := Bool.eq_false_iff.mpr (fun h => hv (w.strip_iff.mp h).2.symm)
    rw [hn,ind_false,Rat.zero_mul]

theorem active_count (B : I.Partition) (v : I.Vertex) :
    w.G.localCount (w.strip v) B = portion (w.strip v) (fun u => ind (w.G.act B u)) := by
  apply rs_congr
  intro u _
  exact ind_and _ _

namespace Good
variable {w : I.Site} (h : w.Good)
include h

theorem growth_part_nonneg (v : I.Vertex) : 0 ≤ w.Ypart v :=
  rs_nonneg (fun _ hq => Rat.mul_nonneg (h.growing.event_props hq).1 (mass_nonneg _))
theorem excess_part_nonneg (v : I.Vertex) : 0 ≤ w.Epart v :=
  rs_nonneg (fun _ hq => Rat.mul_nonneg (h.growing.event_props hq).1
    (portion_nonneg (h.surplus_nonneg _)))
theorem time_part_nonneg (v : I.Vertex) : 0 ≤ w.Tpart v := portion_nonneg h.growing.last_nonneg

theorem time_sum : rs (List.finRange I.n) w.Tpart ≤ w.totalTime := by
  unfold Tpart
  rw [w.portion_total]
  exact portion_le h.growing.last_nonneg

theorem excess_sum : rs (List.finRange I.n) w.Epart ≤ w.excess := by
  unfold Epart excess
  rw [rs_swap]
  apply rs_mono
  intro q hq
  rw [rs_smul,w.portion_total]
  exact Rat.mul_le_mul_of_nonneg_left (portion_le (h.surplus_nonneg _)) (h.growing.event_props hq).1

theorem time_bound {v u : I.Vertex} (hu : w.strip v u = true) :
    w.G.last w.finish.B w.qs (w.finish.B.rep u) ≤ w.Tpart v := by
  apply portion_ge h.growing.last_nonneg
  exact ((w.finish.B.stable_rep _).mp (h.stable_strip v) u).trans hu

theorem plain_spec (v : I.Vertex) :
    sub (w.plain v) (I.internalEdges (w.strip v) w.y) ∧
    (∀ X, I.misses (w.plain v) X → I.f (cap (w.strip v) X) = false) ∧
    I.cost (w.plain v) ≤ 2*w.Ypart v := by
  obtain ⟨hf,hs,_⟩ := h.default_spec
  have hmis : w.G.misses w.defaultF (w.strip v) := by
    intro e he
    exact (w.G.components_spec _ _).mp (h.stable_strip v) e (h.growing.ordinary_spec.2.1 e he)
  refine ⟨?_,?_,w.G.ordinary_part h.growing (h.stable_strip v)⟩
  · intro e he
    obtain ⟨hd,hi⟩ := (Bool.and_eq_true _ _).mp he
    exact (Bool.and_eq_true _ _).mpr ⟨hi,((Bool.and_eq_true _ _).mp (hs e hd)).2⟩
  · intro X hx
    have hh : I.f (cap w.U (cap (w.strip v) X)) = false :=
      (w.G.feasible_cuts _).mp hf _ (w.G.miss_inside hmis hx)
    rwa [cap_eq_of_sub (sub_trans (cap_left _ _) (w.strip_sub v))] at hh

theorem R_nonneg (v : I.Vertex) : 0 ≤ w.Rcost v := by
  unfold Rcost
  rw [I.within_eq]
  apply rs_nonneg
  intro e _
  have he := I.within_nonneg h.nonneg (w.strip v) e
  by_cases hp : 0 < I.within (w.strip v) w.y e
  · have hi := (I.within_pos _ _ _).mp hp
    simp only [internalEdges,cap,inner,Bool.and_eq_true] at hi
    have hm : w.M e = true := by
      simp only [M,internalEdges,cap,inner,Bool.and_eq_true]
      exact ⟨⟨w.strip_sub v _ hi.1.1,w.strip_sub v _ hi.1.2⟩,hi.2⟩
    exact Rat.mul_nonneg he (h.nonneg_d _ hm)
  · rw [Rat.le_antisymm (Rat.not_lt.mp hp) he,Rat.zero_mul]
    exact Rat.le_refl
end Good

namespace Narrow
variable {w : I.Site} (h : w.Narrow)
include h

theorem active_kept {q : w.G.Event} (hq : q ∈ w.qs) {v : I.Vertex}
    (ha : w.G.act q.partition v = true) : w.kept v = true := by
  obtain ⟨u,hu,rfl⟩ := w.active_in ha
  have hs := q.partition.mono (h.toGood.growing.event_props hq).2.2.2 h.toGood.stable_kept
  exact ((q.partition.stable_rep _).mp hs _).trans (h.retained _ hu)

theorem growth_sum : rs (List.finRange I.n) w.Ypart = w.Y := by
  unfold Ypart localGrowth Y growth
  rw [rs_swap]
  apply rs_congr
  intro q hq
  simp only [w.active_count,rs_smul,w.portion_total,Event.gainTime]
  apply congrArg (fun z => q.dt*z)
  apply rs_congr
  intro v _
  change ind (w.kept v) * ind (w.G.act q.partition v) = ind (w.G.act q.partition v)
  cases ha : w.G.act q.partition v with
  | false => simp
  | true => rw [h.active_kept hq ha,ind_true,Rat.one_mul]

theorem used_of_growth {v : I.Vertex} (hv : 0 < w.Ypart v) : w.used v = true := by
  apply Classical.byContradiction
  intro hn
  have he : w.Ypart v = 0 := by
    apply rs_eq_zero
    intro q hq
    have h0 : cap (w.strip v) (w.G.act q.partition) = nil := by
      apply BSet.ext
      intro u
      simp only [cap,Bool.and_eq_true,nil,Bool.false_eq_true,iff_false]
      rintro ⟨hu,ha⟩
      obtain ⟨b,hb,rfl⟩ := w.active_in ha
      have hs := h.toGood.earlier_stable v hq
      have hsb : w.strip v b = true := ((q.partition.stable_rep _).mp hs b).symm.trans hu
      exact hn (w.zones.onto_iff.mpr ⟨_,hb,(w.strip_iff.mp hsb).2⟩)
    rw [localCount,h0,mass_nil,Rat.mul_zero]
  rw [he] at hv
  exact Rat.not_lt.mpr Rat.le_refl hv

end Narrow
end Instance.Site
end ConstrainedForest
