import Geo
import Five

namespace FullPlanes

def rowCode (n m : Nat) (flip : Bool) (i : Nat) : Nat :=
  encode ((List.range n).filter fun j => m.testBit (if flip then j*n+i else i*n+j))

def pairMasks (n : Nat) : List Nat :=
  (List.range n).flatMap fun i =>
    ((List.range n).filter (i < ·)).map fun j => 2^i + 2^j

def rowIdx (n bits : Nat) : Nat := (pairMasks n).idxOf bits

def codes (n m : Nat) (flip : Bool) : Array Nat :=
  ((List.range n).map (fun i => rowIdx n (rowCode n m flip i))).toArray

@[inline] def key3 (a b c : Nat) : Nat := (a*67+b)*67+c
@[inline] def atCode (p : Array Nat) (i : Nat) : Nat := (p[i]?).getD 0
@[inline] def tripleKey (p : Array Nat) (t : HT) :=
  key3 (atCode p t.1) (atCode p t.2.1) (atCode p t.2.2)

@[inline] def supports (n : Nat) (ok : Nat → Bool) (p q r : Array Nat) : Bool :=
  decide (5 ≤ ((List.range n).filter fun i => ok (key3 (atCode p i) (atCode q i) (atCode r i))).length)

end FullPlanes
