import Near

namespace FullPlanes

/-- 23-point candidates for side 12, including all reflections. -/
def nearMasks (_u : Unit) : List Nat := (Near.start 36).flatten

end FullPlanes
