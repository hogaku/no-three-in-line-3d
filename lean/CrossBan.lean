import Space
import Catalog

namespace FullPlanes.Cross

/-- A cube is stored in 36 small naturals, three consecutive words per slice. -/
def blank : Array Nat := Array.replicate 36 0

@[inline] def part (v : Array Nat) (h : Nat) : Packs :=
  ⟨v.getD (3*h) 0, v.getD (3*h+1) 0, v.getD (3*h+2) 0⟩

@[inline] def clear (a b : Packs) : Bool :=
  (a.a &&& b.a == 0) && (a.b &&& b.b == 0) && (a.c &&& b.c == 0)

/-- Cache the 48 one-bit masks for the inner loop. -/
def pow48 : Array Nat := Array.ofFn fun i : Fin 48 => 1 <<< i.val

def blockLine : List Nat → Array Nat → Array Nat
  | [], v => v
  | p :: ps, v =>
    blockLine ps (v.modify (p / 48) (fun w => w ||| pow48.getD (p % 48) 0))

def blockRow (r : Array (List Nat)) : List Nat → Array Nat → Array Nat
  | [], v => v
  | j :: js, v =>
    if h : j < r.size then blockRow r js (blockLine r[j] v)
    else blockRow r js v

/-- Mark every point forbidden by a pair drawn from the two lists. -/
def block : List Nat → List Nat → Array Nat → Array Nat
  | [], _, v => v
  | i :: is, b, v => block is b (blockRow (badLines.getD i #[]) b v)

end FullPlanes.Cross
