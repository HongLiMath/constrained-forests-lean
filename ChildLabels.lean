import ChildGraph
/-! Labels of children lift to labels of terminals. The lifted partition
can be passed to the spanning-tree cut test. -/
set_option autoImplicit false
namespace ConstrainedForest
open Off Strata Planar BSet Kruskal
variable {n : Nat} {V : List (Mask n)} {P A : Mask n} {x : Fin n}
def liftLabels (V : List (Mask n)) (X : BSet (Mask n)) : Mask n :=
  fun i => V.any fun A => A i && X A

theorem Strata.Division.read_label (h : Division P V) (ha : A ∈ V) (hx : A x = true)
    (X : BSet (Mask n)) : liftLabels V X x = X A := by
  apply Bool.eq_iff_iff.mpr
  simp only [liftLabels,List.any_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨B,hb,hy,he⟩
    rw [h.separate _ ha _ hb x hx hy,he]
  · exact fun he => ⟨A,ha,hx,he⟩

theorem lift_refines (V : List (Mask n)) (X : BSet (Mask n)) :
    (atoms V).refines (Blocks.byLabel (liftLabels V X)) := by
  intro x y he
  apply decide_eq_true
  apply Bool.eq_iff_iff.mpr
  simp only [liftLabels,List.any_eq_true,Bool.and_eq_true]
  have hh := (signature_iff _ _ _).mp he
  exact ⟨fun ⟨A,ha,hx,hv⟩ => ⟨A,ha,(hh A ha).symm.trans hx,hv⟩,
    fun ⟨A,ha,hy,hv⟩ => ⟨A,ha,(hh A ha).trans hy,hv⟩⟩

namespace Instance.TrailSystem
variable {I : Instance} {M : Engine I} {q : Branch I.n} {es : List (Link I)}
theorem graph_joins (hl : q.Legal) (hs : ∀ e ∈ es, e.localAt q = true)
    (hj : (ends M).connects q.top q.classes es) : FG.Joins q.kids (kidGraph q.kids es) := by
  intro X hx
  let D := Blocks.byLabel (liftLabels q.kids X)
  have hd : q.classes.refines D := by rw [q.classes_eq]; exact lift_refines _ _
  have ht : One q.top D := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨e,he,hc⟩ := hj D hd hn
    obtain ⟨x,y,A,C,hu,hv,ha,hb,hne,hp,hr⟩ := hl.endpoints (hs e he)
    have h1 : up A e.src = true := by rw [hu]; exact hp
    have h2 : up C e.dst = true := by rw [hv]; exact hr
    have heq := hx A ha C hb (kid_adj.mpr
      ⟨ha,hb,hne,e,he,across_of_ends hl ha hb hne h1 h2⟩)
    have hm : liftLabels q.kids X x = liftLabels q.kids X y := by
      rw [hl.read_label ha hp,hl.read_label hb hr,heq]
    simp [Ends.openEdge,D,Blocks.byLabel,ends,hu,hv,hm] at hc
  intro A ha C hb
  obtain ⟨x,hp⟩ := hl.live _ ha
  obtain ⟨y,hr⟩ := hl.live _ hb
  have h1 : liftLabels q.kids X x = liftLabels q.kids X y :=
    of_decide_eq_true (ht x y (hl.below _ ha _ hp) (hl.below _ hb _ hr))
  rwa [hl.read_label ha hp,hl.read_label hb hr] at h1

theorem Priced.allowed_joins {H : I.TrailSystem} {d : Table I.n} (h : H.Priced d)
    (hq : q ∈ H.book d) (M : Engine I) :
    FG.Joins q.kids (kidGraph q.kids (H.allowed d M q)) :=
  graph_joins (h.coarse.member _ hq).2.1 (fun _ he =>
    (h.aug_local hq (h.allowed_sub hq _ he)).1)
    ((h.aux_tree hq M).2.2.2.1.add (fun _ he => List.mem_append.mpr (.inl he)))
end Instance.TrailSystem
end ConstrainedForest
