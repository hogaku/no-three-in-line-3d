import Planes
namespace FullPlanes
namespace Near

structure Mask where
  a : UInt64
  b : UInt64
  c : UInt64

def pack (m : Nat) : Mask :=
  ⟨(m &&& (2^48-1)).toUInt64, ((m >>> 48) &&& (2^48-1)).toUInt64, (m >>> 96).toUInt64⟩

@[inline] def row (m : Mask) (y : Nat) : Nat :=
  let w := if y < 4 then m.a else if y < 8 then m.b else m.c
  ((w >>> (12*(y%4)).toUInt64) &&& 4095).toNat

def table (_u : Unit) := (lines 12).map fun r => r.map pack

def sweep64 (t : Array Mask) (a b c : UInt64) : List Nat → Mask
  | [] => ⟨a,b,c⟩
  | i::is =>
    let p := t[i]?.getD ⟨0,0,0⟩
    sweep64 t (a &&& p.a) (b &&& p.b) (c &&& p.c) is

@[inline] def mark64 (t : Array (Array Mask)) (i : Nat) (l : List Nat) (m : Mask) :=
  sweep64 (t[i]?.getD #[]) m.a m.b m.c l

/-- At least one possible point in every column and at least two in all but
    at most one. The rows are folded four groups at a time. -/
@[inline] def capacity23 (m : Mask) : Bool :=
  let a := m.a ||| m.b ||| m.c
  let b := (m.a &&& m.b) ||| ((m.a ||| m.b) &&& m.c)
  let c := a ||| (a >>> 24)
  let d := b ||| (b >>> 24) ||| (a &&& (a >>> 24))
  let e := c ||| (c >>> 12)
  let f := d ||| (d >>> 12) ||| (c &&& (c >>> 12))
  let missing := 4095 - (f &&& 4095).toNat
  e &&& 4095 == 4095 && missing &&& (missing-1) == 0

def cardTable (_u : Unit) := ((List.range 4096).map fun m =>
  ((List.range 12).filter m.testBit).length).toArray

def pairList (m : Nat) : List (Nat × Nat) :=
  let a := (List.range 12).filter m.testBit
  a.flatMap fun i => (a.filter (fun j => i < j)).map (fun j => (i,j))

def pairs (_u : Unit) := ((List.range 4096).map pairList).toArray

def pick (cards : Array Nat) (m : Mask) (best score : Nat) : List Nat → Nat
  | [] => best
  | i::rest =>
    let k := cards[row m i]?.getD 0
    if k < 2 then i
    else if k < score then pick cards m i k rest
    else pick cards m best score rest

def validRows : List Nat := [5,6,4,7,3,8,2,9,1,10,0,11]

def run (cards : Array Nat) (allPairs : Array (List (Nat × Nat))) (t : Array (Array Mask))
    (chosen : List Nat) (free : Mask) : Nat → List Nat → List (List Nat)
  | 0, _ => [chosen]
  | _+1, [] => [chosen]
  | d+1, y::ys =>
    let rs := y::ys
    let guess := pick cards free y 12 rs
    let r := if guess ∈ rs then guess else y
    let m := row free r
    if m &&& (m-1) != 0 && capacity23 free then
      let next := rs.erase r
      let allow := allPairs[m]?.getD []
      allow.flatMap fun e =>
        let i := r*12 + e.1
        let j := r*12 + e.2
        let f := mark64 t i chosen free
        run cards allPairs t (i::j::chosen) (mark64 t j (i::chosen) f) d next
    else []

def first (y z : Nat) :=
  pack (encode ((List.range 144).filter (fun i => i / 12 != y || i % 12 == z)))

def job (y z : Nat) :=
  run (cardTable ()) (pairs ()) (table ()) [y*12+z] (first y z) 11 (validRows.erase y)

def flip (b : Bool) (v : Nat) := if b then 11-v else v

def image (ry rz : Bool) (l : List Nat) : Nat :=
  encode (l.map fun i => flip ry (i/12)*12 + flip rz (i%12))

def images (l : List Nat) : List Nat :=
  [image false false l, image false true l, image true false l, image true true l]

def entry (q : Nat) := (job (q/6) (q%6)).flatMap images

-- Run the large central singleton rows first to reduce the parallel tail.
def start (k : Nat) := ((List.range k).reverse.map (fun i => Task.spawn fun _ => entry i)).map Task.get

end Near
end FullPlanes
