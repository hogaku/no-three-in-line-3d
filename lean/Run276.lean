import Pool12
import NearMasks
import CrossTest

namespace FullPlanes.Cross
set_option maxRecDepth 4096

theorem scan276 : run pool12 (nearMasks ()) = true := by
  native_decide
#print axioms scan276

end FullPlanes.Cross
