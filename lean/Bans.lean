import Profile
namespace FullPlanes

def cellsOf (n m : Nat) := (List.range (n*n)).filter m.testBit

def incidence (n : Nat) (ms : Array Nat) : Array Nat :=
  ((List.range (n*n)).map fun p =>
    encode ((List.range ms.size).filter fun j => (atCode ms j).testBit p)).toArray

def blockBit (inc : Array Nat) (w : Nat) : Nat :=
  if w.testBit w.log2 then atCode inc w.log2 else 0

def forbidTab (n d : Nat) (ms : Array Nat) :=
  let inc := incidence n ms
  tab n fun i k => blockBit inc (middleCell n 1 d i k)

def outerBans (n : Nat) (tb : Array (Array Nat)) (A : List Nat) :=
  ((List.range (n*n)).map fun k =>
    unionOf A (fun i => at2 tb i k)).toArray

def leftOver (count : Nat) (forb : Array Nat) (C : List Nat) :=
  (2^count - 1) ^^^ unionOf C (atCode forb)

end FullPlanes
