import Pool12
import Catalog

namespace FullPlanes

-- The supplied list is only an intermediate value. Recompute it from the
-- geometry and compare ALL masks, not just the size or a fingerprint.
theorem verifiedPool12 : (masks 12).mergeSort = pool12 := by
  apply beq_iff_eq.mp
  native_decide

end FullPlanes
