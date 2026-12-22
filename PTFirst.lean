import PTCoreChecks
import PTBasicLoops
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
set_option maxHeartbeats 0
set_option Elab.async false
pt_via Instance.build using buildScan
pt_derive Instance.components
pt_derive Instance.test
pt_via Instance.best using bestScan
pt_via Instance.prune using pruneScan
pt_derive Instance.thin
pt_derive Instance.forestOf
pt_derive Instance.backGraph
pt_derive Instance.undo
pt_via Instance.rewind using rewindScan
pt_via Instance.shrinkLoop using shrinkScan
pt_via Instance.paths using pathsScan
pt_derive Instance.route
pt_via Instance.pathsTo using pathsToScan
pt_via Instance.sweep using sweepScan
#print axioms Rules.ConstrainedForest.Instance.pathsTo
end ConstrainedForest.PT
