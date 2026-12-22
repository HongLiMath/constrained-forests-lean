import PTFirst
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
set_option maxHeartbeats 0
set_option Elab.async false

pt_derive _root_.ConstrainedForest.Instance.checked
pt_derive _root_.ConstrainedForest.Instance.candidate
pt_derive _root_.ConstrainedForest.Instance.ordinary
pt_derive _root_.ConstrainedForest.Instance.EventState.B
pt_derive _root_.ConstrainedForest.Instance.EventState.r
pt_derive _root_.ConstrainedForest.Instance.EventState.waitFor
pt_derive _root_.ConstrainedForest.Instance.EventState.enabled
pt_derive _root_.ConstrainedForest.Instance.EventState.eligible
pt_derive _root_.ConstrainedForest.Instance.EventState.choose
pt_derive _root_.ConstrainedForest.Instance.EventState.after
pt_derive _root_.ConstrainedForest.Instance.initialRegion
pt_derive _root_.ConstrainedForest.Instance.keepAt
pt_derive _root_.ConstrainedForest.Instance.chooseRegion
pt_derive _root_.ConstrainedForest.Instance.dist
pt_derive _root_.ConstrainedForest.Instance.Event.dt
pt_derive _root_.ConstrainedForest.Instance.Event.partition
pt_derive _root_.ConstrainedForest.Instance.Event.idle
pt_derive _root_.ConstrainedForest.Instance.idle
pt_derive _root_.ConstrainedForest.Instance.Event.gainTime
pt_derive _root_.ConstrainedForest.Instance.growth
pt_derive _root_.ConstrainedForest.Instance.time
pt_derive _root_.ConstrainedForest.Instance.Site.valid
pt_derive _root_.ConstrainedForest.Instance.restore
pt_derive _root_.ConstrainedForest.Instance.accommodate
pt_derive _root_.ConstrainedForest.Instance.extension
pt_derive _root_.ConstrainedForest.Instance.Space.original
pt_derive _root_.ConstrainedForest.Instance.Space.beginShop
end ConstrainedForest.PT
