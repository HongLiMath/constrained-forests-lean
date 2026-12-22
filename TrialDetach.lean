import TrialSilence
/-! All chosen releases can be performed at the same time in the compressed hierarchy. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Planar Strata Kruskal Off BSet FG Law
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (L : Book I.n) (q : Branch I.n)

variable {H d M L q} {r : Branch I.n} {A B : I.Cut} {e : Link I}
    {x : Draw I} {xs es : List (Link I)} {P : Position I} {v : Assignment I}
    {m : Branch I.n → Law (Draw I)} {y : I.Point}

theorem no_detach (hl : q.Legal) (hj : Joins q.kids (kidGraph q.kids xs)) :
    Detach xs q [] := by
  have he : leftover q.kids [] = q.kids := by simp [leftover]
  refine ⟨(Pieces.empty q.kids).finish hl.unique (he.symm ▸ hl.first_mem),by simp,?_,?_⟩
  · intro A ha _
    rw [he]
    exact ha
  · simpa only [he,List.forall_mem_singleton] using hj

theorem SoundDraws.detach (h : H.SoundDraws d M L v) (hq : q ∈ L) (hl : q.Legal) :
    ∃ Z, Detach (H.acceptedLinks d L v) q Z := by
  have hi := accept_in (H:=H) (d:=d) (v:=v) hq
  rw [accepted] at hi
  cases he : H.succeeds d L q v with
  | false =>
    rw [if_neg (by simp [he])] at hi
    exact ⟨[],no_detach hl (more_joins (h q hq).2.1 hi)⟩
  | true =>
    rw [if_pos he] at hi
    obtain ⟨hp,hz,_,hj,_⟩ := (h _ hq).2.2 (Bool.and_eq_true _ _ |>.mp he).1
    refine ⟨[(v q).free],hp,?_,?_,fun _ hu => more_joins (hj _ hu) hi⟩
    · intro U hu
      rw [List.mem_singleton.mp hu]
      exact hz
    · intro A ha hu
      refine mem_leftover.mpr ⟨ha,?_⟩
      intro hx
      have hh : A ∈ (v q).free := by simpa using hx
      exact Bool.noConfusion (hu.symm.trans (quiet_iff.mp (h.silent he) _ hh))

variable {u : Table I.n} {rule : Branch I.n → Prop} {X : I.Cut}
theorem layout_slice (ht : Layout (ZeroOn u) rule B L)
    (hd : ∀ q ∈ L, ∃ Z, Detach xs q Z) (hu : Uncut xs X)
    (hf : FlatTips (I:=I) u B X) : ∃ b, Slice xs X B b := by
  induction ht with
  | leaf ha hz =>
    obtain ⟨a,ha⟩ := ha
    exact ⟨X a,Slice.uniform hu (fun i hi => hf i a hi ha (hz i a hi ha))⟩
  | @node q f hl _ _ ih =>
    obtain ⟨Z,hZ⟩ := hd q List.mem_cons_self
    apply hZ.parent hl
    intro A ha
    exact ih A ha
      (fun r hr => hd r (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨A,ha,hr⟩)))
      (fun x y hx hy => hf x y (hl.below A ha _ hx) (hl.below A ha _ hy))

theorem layout_feasible (ht : Layout (ZeroOn u) rule B L)
    (hd : ∀ q ∈ L, ∃ Z, Detach xs q Z) (hu : Uncut xs X)
    (hf : FlatTips (I:=I) u B X) (hz : I.f B = false) : I.f (cap B X) = false := by
  obtain ⟨b,hb⟩ := layout_slice ht hd hu hf
  simpa only [against_false] using I.proper.flip_slice (b:=false) hz hb.zero
end ConstrainedForest.Instance.TrailSystem
