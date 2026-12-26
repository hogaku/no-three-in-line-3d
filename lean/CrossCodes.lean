import Bans
import Catalog
import Space

namespace FullPlanes.Cross

-- Equal rows have equal keys. The catch-all code for non-pairs is
-- deliberate: collisions can only enlarge our upper bounds.
def ranks : Array Nat := ((List.range 4096).map (rowIdx 12)).toArray
@[inline] def rank (r : Nat) := (ranks.getD r 66) % 67
def sig (m : Nat) (flip : Bool) (i : Nat) : Nat := rank (rowCode 12 m flip i)

def sigs (m : Nat) (flip : Bool) := ((List.range 12).map (sig m flip)).toArray
structure Face where
  bits : Packs
  rs : Array Nat
  cs : Array Nat
  ids : List Nat

def face (m : Nat) : Face := ⟨packs 12 m, sigs m false, sigs m true, cellsOf 12 m⟩

-- Flatten the three possible orientations. The rotation of the cube is
-- chosen before marking points so in each pass the first coordinate is
-- the section coordinate.
def fix0 (h : Nat) (g : Face) := g.ids.map (fun i => h*144+i)
def fix1 (h : Nat) (g : Face) := g.ids.map (fun i => (i/12)*144+h*12+i%12)
def fix2 (h : Nat) (g : Face) := g.ids.map (fun i => i*12+h)
def fix1T (h : Nat) (g : Face) := g.ids.map (fun i => (i%12)*144+h*12+i/12)
def fix2T (h : Nat) (g : Face) := g.ids.map (fun i => (i%12)*144+i/12*12+h)

end FullPlanes.Cross
