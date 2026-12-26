import CatalogProof
import NearProof
import CrossProof
import Pool12

open NoThreeInCube

namespace FullPlanes

/-- Transfer completeness from the computed full catalog to a supplied
    sorted copy. No reliance on its size, ordering convention or hash. -/
theorem catalog24_correct {ms : List Nat} (eq : (masks 12).mergeSort = ms) :
    Cross.CoversSize 24 ms := by
  intro T x h len
  obtain ⟨m,hm,real⟩ := masks_complete h len
  exact ⟨m,eq ▸ List.mem_mergeSort.mpr hm,real⟩

/-- The entire deduction from the two finite computations, checked without
    invoking the native compiler for any of the logical implications. -/
theorem assemble276 {ms : List Nat}
    (pool : (masks 12).mergeSort = ms)
    (check : Cross.run ms (nearMasks ()) = true)
    (S : List Point) (nd : S.Nodup)
    (grid : ∀ p ∈ S, InGrid 12 p) (nt : NoThreeCollinear S) : S.length ≤ 276 :=
  Cross.run_sound (catalog24_correct pool) (fun h f => near_complete h f)
    check ⟨nd,grid,nt⟩

end FullPlanes
