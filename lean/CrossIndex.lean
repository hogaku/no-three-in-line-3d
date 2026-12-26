import CrossCodes

namespace FullPlanes.Cross

@[inline] def key (i j : Nat) := (i*67+j) % 4489

abbrev Buckets (α : Type) := Array (Array α)
abbrev FullTable := Buckets Face
abbrev SmallTable := Buckets Packs

@[inline] def bucket {α : Type} (d : Buckets α) (k : Nat) := d.getD k #[]

@[specialize] def buckets {α β : Type} (xs : List α) (f : α → Nat) (g : α → β) : Buckets β :=
  xs.foldl (fun d x => d.modify (f x) (fun v => v.push (g x))) (Array.replicate 4489 #[])

def duplex (ps : List Face) (r c : Nat) : FullTable :=
  buckets ps (fun q => key (q.rs.getD r 0) (q.cs.getD c 0)) id

def byRow (ps : List Face) (r : Nat) : FullTable :=
  buckets ps (fun q => q.rs.getD r 0 % 4489) id

structure Tiny where
  b : Packs
  rs : Nat
  cs : Nat

-- Six 7-bit row identifiers in a machine word.
def digits (m : Nat) (t : Bool) : Nat :=
  sig m t 0 ||| (sig m t 1 <<< 7) ||| (sig m t 2 <<< 14) |||
  (sig m t 3 <<< 21) ||| (sig m t 4 <<< 28) ||| (sig m t 5 <<< 35)

@[inline] def digit (w i : Nat) := (w >>> (i*7)) &&& 127

def tiny (m : Nat) : Tiny :=
  ⟨packs 12 m, digits m false, digits m true⟩

def smallIndex (ts : List Tiny) (r c : Nat) : SmallTable :=
  buckets ts (fun t => key (digit t.rs r) (digit t.cs c)) Tiny.b

abbrev Addr := Nat × Nat
def positions := (List.range 6).flatMap fun i =>
  ((List.range 6).filter (i ≤ ·)).map (fun j => (i,j))

def offset (i j : Nat) := i*6+j

@[specialize] def parallelMap {α β : Type} (xs : List α) (f : α → β) :=
  (xs.map fun i => Task.spawn fun _ => f i).map Task.get

structure Index where
  full : FullTable
  near : SmallTable

def mkIndex (fs : List Face) (ts : List Tiny) (p : Addr) : Index :=
  ⟨duplex fs p.1 p.2, smallIndex ts p.1 p.2⟩

abbrev Lookup := Array Index
def lookup (d : Lookup) (i j : Nat) := d.getD (offset i j) ⟨#[],#[]⟩

def tables (fs : List Face) (ts : List Tiny) : Lookup :=
  (parallelMap (List.range 36) fun k =>
    if k/6 ≤ k%6 then mkIndex fs ts (k/6,k%6) else ⟨#[],#[]⟩).toArray

end FullPlanes.Cross
