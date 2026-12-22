import PTAfterIntervals
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ConstrainedForest.PT
open Instance.TrailSystem
pt_via Instance.TrailSystem.groups using groupsTest
pt_derive Instance.TrailSystem.cluster
pt_derive Instance.TrailSystem.InClass
end ConstrainedForest.PT
