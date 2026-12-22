import PTMergeGrid
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! A contraction stack does not store arbitrary requirement functions or copy an oracle. Its forward state consists of a vertex map and a price vector. The reverse pass will apply a list of polynomial-time edge maps. -/
open Instance BSet
namespace Contraction
set_option maxHeartbeats 1200000
structure Frame (I : Instance) where
  vertex : I.Vertex → I.Vertex
  cost : I.Point
  valid : ∀ e, 0 ≤ cost e
pt_record Frame

variable {I : Instance}
def start (I : Instance) : Frame I := ⟨fun v => v,I.price,I.nonneg⟩
def Frame.graph (q : Frame I) := I.quotient q.vertex q.cost q.valid

def Frame.push (q : Frame I) (p : q.graph.Plan) : Frame I :=
  ⟨fun v => q.graph.squash p.region p.hub (q.vertex v),
   p.child.price,p.child.nonneg⟩

theorem compose (q : Frame I) (p : q.graph.Plan) : (q.push p).graph = p.child := rfl
theorem initial (I : Instance) : (start I).graph = I := rfl

abbrev Token (I : Instance) := Sum I.Row (I.Edges → I.Edges)
def Frame.unwind (q : Frame I) (p : q.graph.Plan) (F : I.Edges) : I.Edges :=
  cup (q.graph.outer p.region F) (p.recover F)

def dispatch (q : Frame I) (a : q.graph.Action) : Frame I × List (Token I) :=
  if q.graph.test nil then (q,[]) else
  match a with
  | .separate r => (q,[.inl (I.liftRow q.vertex q.cost q.valid r)])
  | .merge p => (q.push p,[.inr (q.unwind p)])

pt_derive start
pt_derive Frame.graph
pt_derive Frame.push
pt_derive Frame.unwind
pt_derive dispatch

def rows (z : Token I) : List I.Row :=
  match z with
  | .inl r => [r]
  | .inr _ => []

def unwind (z : Token I) (F : I.Edges) : I.Edges :=
  match z with
  | .inl _ => F
  | .inr f => f F

def finish (s : List (Token I)) : I.Outcome :=
  match (s.flatMap rows).head? with
  | some r => .inr r
  | none => .inl (s.foldr unwind nil)

pt_derive rows
pt_derive unwind
theorem finish_form (s : List (Token I)) : (match (s.flatMap rows).head? with
    | some r => Sum.inr r
    | none => Sum.inl (s.foldr unwind nil)) = finish s := rfl
pt_via finish using finish_form
end Contraction
end ConstrainedForest.PT
