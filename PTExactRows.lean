import ExactRounding
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
/-! The partition search examines pairs of vertices. Its input consists
of ordinary row coefficients and the point. No witness that the row
comes from a packing is needed by the program. -/
open Instance
set_option maxHeartbeats 2400000
set_option Elab.async false
pt_derive Instance.partitionRow
pt_derive Instance.Row.zeros
pt_derive Instance.Row.block
pt_derive Instance.Row.face
pt_derive Instance.Row.accepts
pt_derive Instance.Row.pair
pt_derive Instance.Row.normalize
pt_derive Instance.doublePoint
pt_derive Instance.separatePoint
#print axioms Rules.ConstrainedForest.Instance.separatePoint
end ConstrainedForest.PT
