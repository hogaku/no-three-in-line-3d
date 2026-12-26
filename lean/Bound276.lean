import Assemble276
import CheckPool12
import Run276

open NoThreeInCube
namespace FullPlanes

/-- At most 276 distinct lattice points of the ordinary 12 × 12 × 12 cube
    can be chosen with no three collinear. -/
theorem a12_le_276 (S : List Point) (nd : S.Nodup)
    (grid : ∀ p ∈ S, InGrid 12 p) (nt : NoThreeCollinear S) : S.length ≤ 276 :=
  assemble276 verifiedPool12 Cross.scan276 S nd grid nt

end FullPlanes

#check FullPlanes.a12_le_276
#print axioms FullPlanes.a12_le_276
