import Capacity
namespace FullPlanes

/-- Keep each group of four rows in a separate small Nat. -/
structure Packs where
  a : Nat
  b : Nat
  c : Nat

def packs (n m : Nat) : Packs :=
  ⟨m % 2^(4*n),(m >>> (4*n)) % 2^(4*n),m >>> (8*n)⟩

@[inline] def rowAt (n low : Nat) (m : Packs) (y : Nat) : Nat :=
  if y < 4 then (m.a >>> (y*n)) &&& low
  else if y < 8 then (m.b >>> (y*n - 4*n)) &&& low
  else (m.c >>> (y*n - 8*n)) &&& low

def packedLines (n : Nat) := (lines n).map fun r => r.map (packs n)

def sweep (t : Array Packs) (a b c : Nat) : List Nat → Packs
  | [] => ⟨a,b,c⟩
  | i::is =>
    let p := t[i]?.getD ⟨0,0,0⟩
    sweep t (a &&& p.a) (b &&& p.b) (c &&& p.c) is

@[inline] def mark (t : Array (Array Packs)) (i : Nat) (l : List Nat) (m : Packs) :=
  sweep (t[i]?.getD #[]) m.a m.b m.c l

def oneRow (n y : Nat) : List Nat := (List.range n).map (fun z => y*n+z)

/-- Only a heuristic; its output must be a member of the remaining row list. -/
def cardTable (n : Nat) := ((List.range (2^n)).map fun m =>
  ((List.range n).filter m.testBit).length).toArray

def tight (n low : Nat) (cards : Array Nat) (m : Packs) (best score : Nat) : List Nat → Nat
  | [] => best
  | i::rest =>
    let r := rowAt n low m i
    let k := cards[r]?.getD 0
    if k < 2 then i
    else if k < score then tight n low cards m i k rest
    else tight n low cards m best score rest

@[inline] def pBranches (parallel : Bool) (l : List Nat) (f : Nat → List (List Nat)) :=
  if parallel then branches true l f else l.flatMap f

def recFast (n low : Nat) (cards : Array Nat) (t : Array (Array Packs))
    (chosen : List Nat) (free : Packs) : Nat → List Nat → List (List Nat)
  | 0, _ => [chosen]
  | _+1, [] => [chosen]
  | d+1, y::ys =>
    let rs := y::ys
    let guess := tight n low cards free y n rs
    let r := if guess ∈ rs then guess else y
    let m := rowAt n low free r
    if m &&& (m-1) != 0 && capacity n low (rowAt n low free) then
      let next := rs.erase r
      let allow := ((List.range n).filter m.testBit).map (fun z => r*n+z)
      pBranches chosen.isEmpty allow fun i =>
        let f := mark t i chosen free
        pBranches chosen.isEmpty (allow.filter (fun j => i < j)) fun j =>
          recFast n low cards t (i::j::chosen) (mark t j (i::chosen) f) d next
    else []

def masks (n : Nat) : List Nat :=
  (recFast n (2^n-1) (cardTable n) (packedLines n) [] (packs n (2^(n*n)-1)) n (List.range n)).map encode

end FullPlanes
