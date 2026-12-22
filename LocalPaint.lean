import CleanPair
/-! A fixed menu of extensions on each core. The algorithm chooses the least local charge. -/
set_option autoImplicit false
namespace ConstrainedForest.Instance.TrailSystem
open Paint BSet Kruskal Strata Off
variable {I : Instance} (H : I.TrailSystem) (d : Table I.n) (M : Engine I)
    (X : Fin 2 → I.Cut) (j : Key I) (f : Pin I → Color 2)

def needsForce := (H.starts d).any fun k =>
  decide (H.identified d k j ∧ hue X k.1=hue X k.2 ∧ f (.site k.1)≠hue X k.1)
def missesHue (k : Key I) :=
  decide (ink (hue X k.1) (hue X k.2) <
    ink (hue X k.1) (f (.site k.1))+ink (hue X k.2) (f (.site k.2)))
def pathMiss (p : Trail I) :=
  match label (I:=I) p with
  | none => 0
  | some k => ind (H.green d j p && missesHue X f k)
def localPaint :=
  I.copySize*changes (H.coreNetwork d j) f +
    ind (H.needsForce d X j f && H.retain d j)*H.bGreen d j +
    I.copySize*rs H.G (H.pathMiss d X j f)
def oneHue (i : Fin 2) : Fin 2 → I.Cut := fun k => if k=i then X k else nil
def dye := M.paint (H.sites d j) (H.coreNetwork d j) X
def paintMenu : List (Pin I → Color 2) :=
  (colors 2).map (fun c _ => c) ++
    (H.dye d M X j :: (List.finRange 2).map (fun i => H.dye d M (oneHue X i) j))
def brushChoice := (argmin (H.localPaint d X j) (H.paintMenu d M X j)).getD (fun _ => none)
def paintPrice := H.localPaint d X j (H.brushChoice d M X j)

variable {H d M X j f} {k g : Key I} {p : Trail I} {s : I.Site} {y : I.Point}
    {c : Color 2} {z : ConstrainedForest.Links I.n} {Y : Fin 2 → I.Cut}
    {U V A B : I.Cut} {x r : I.Vertex} {u v b : Rat}

theorem solid_available (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (X : Fin 2 → I.Cut)
    (j : Key I) (c : Color 2) : (fun _ => c) ∈ H.paintMenu d M X j := by
  exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨c,in_colors c,rfl⟩))

theorem full_available (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (X : Fin 2 → I.Cut)
    (j : Key I) : H.dye d M X j ∈ H.paintMenu d M X j :=
  List.mem_append.mpr (.inr List.mem_cons_self)

theorem partial_available (H : I.TrailSystem) (d : Table I.n) (M : Engine I) (X : Fin 2 → I.Cut)
    (j : Key I) (i : Fin 2) : H.dye d M (oneHue X i) j ∈ H.paintMenu d M X j :=
  List.mem_append.mpr (.inr (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,mem_all i,rfl⟩)))

theorem paint_min (hf : f ∈ H.paintMenu d M X j) :
    H.paintPrice d M X j ≤ H.localPaint d X j f := by
  obtain ⟨a,ha⟩ := argmin_exists (w:=H.localPaint d X j) ⟨f,hf⟩
  unfold paintPrice brushChoice
  rw [ha]
  exact (argmin_spec ha).2 f hf
end ConstrainedForest.Instance.TrailSystem
