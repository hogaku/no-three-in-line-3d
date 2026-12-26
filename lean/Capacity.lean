import Planes

namespace FullPlanes

/-- Track columns still available in at least one and at least two rows. -/
@[specialize] def capAux (row : Nat → Nat) (once twice : Nat) : Nat → Nat
  | 0 => twice
  | k+1 =>
    let r := row k
    capAux row (once ||| r) (twice ||| (once &&& r)) k

@[inline] def capacity (n low : Nat) (row : Nat → Nat) : Bool :=
  (capAux row 0 0 n &&& low) == low

end FullPlanes
