import CrossIndex
import CrossBan

namespace FullPlanes.Cross

-- A score affects only the order in which sections are tested.
@[inline] def weight (n : Nat) : Nat :=
  let x := n.toUInt64
  let y := x - ((x >>> 1) &&& (0x5555555555555555 : UInt64))
  let z := (y &&& (0x3333333333333333 : UInt64)) + ((y >>> 2) &&& (0x3333333333333333 : UInt64))
  let w := (z + (z >>> 4)) &&& (0x0f0f0f0f0f0f0f0f : UInt64)
  ((w * (0x0101010101010101 : UInt64)) >>> 56).toNat

structure Probe where
  full : Bool
  cost : Nat
  ban : Packs
  candidates : Array Packs

def ask (idx : Index) (v : Array Nat) (anchor : Nat) (rs cs : Array Nat) (j : Nat) : Probe :=
  let bad := part v j
  let k := key (rs.getD j 0) (cs.getD j 0)
  if j == anchor || (min j (11-j) ≤ anchor &&
      (bucket idx.full k).any (fun e => clear bad e.bits)) then
    ⟨true,0,bad,#[]⟩
  else
    let pool := bucket idx.near k
    ⟨false,128 + weight bad.a + weight bad.b + weight bad.c - 4*pool.size.log2, bad, pool⟩

def fits (p : Probe) : Bool := p.candidates.any (fun m => clear p.ban m)
def amount (p : Probe) := if p.full then 24 else 23
def drain : List Probe → Nat → Bool
  | [], total => total ≤ 276
  | p::ps, total =>
    if total ≤ 276 then true
    else if p.full || fits p then drain ps total
    else drain ps (total-1)

def ruled (idx : Index) (v : Array Nat) (anchor : Nat) (rs cs : Array Nat) : Bool :=
  let qs := ((List.range 12).map (ask idx v anchor rs cs)).mergeSort
    (fun p q => p.cost ≥ q.cost)
  drain qs (qs.map amount).sum

def extra (a b c : List Nat) : Array Nat :=
  block c b (block c a (block a b blank))

def eliminate (db : Lookup) (x y z : Nat) (a b c : Face) (ab : Array Nat)
    (ax bys : List Nat) : Bool :=
  if !clear (part ab z) c.bits then true
  else
    let cz := fix0 z c
    let v := block cz bys (block cz ax ab)
    ruled (lookup db x y) v z a.cs b.cs ||
    ruled (lookup db y z) (extra (fix0 x a) (fix1 y b) (fix2 z c)) x b.rs c.rs ||
    ruled (lookup db x z) (extra (fix1 x a) (fix0 y b) (fix2T z c)) y a.rs c.cs

def pair (db : Lookup) (x y : Nat) (a b : Face) : Bool :=
  let ax := fix1T x a
  let bys := fix2T y b
  let ab := block ax bys blank
  ((List.range 6).filter (y ≤ ·)).all fun z =>
    let k := key (a.cs.getD z 0) (b.cs.getD z 0)
    (bucket (lookup db x y).full k).all fun c => eliminate db x y z a b c ab ax bys

def fixedA (db : Lookup) (byX : FullTable) (x y : Nat) (a : Face) : Bool :=
  (bucket byX (a.rs.getD y 0 % 4489)).all (pair db x y a)

def testPos (db : Lookup) (fs : List Face) (p : Addr) : Bool :=
  dbgTrace s!"testing (x,y) = ({p.1},{p.2})" fun _ =>
  let row := byRow fs p.1
  (parallelMap fs (fixedA db row p.1 p.2)).all id

def run (full near : List Nat) : Bool :=
  dbgTrace s!"catalogs ready: {full.length} full, {near.length} near" fun _ =>
  let fs := full.map face
  let ts := near.map tiny
  dbgTrace s!"indexing {ts.length} masks" fun _ =>
  let db := tables fs ts
  positions.all (testPos db fs)

end FullPlanes.Cross
