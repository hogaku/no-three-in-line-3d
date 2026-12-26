import Geo

open NoThreeInCube

namespace FullPlanes

/-- Row-major coordinates in the 12³ cube. -/
def unId (p : Nat) : Point := (↑(p / 144), ↑(p / 12 % 12), ↑(p % 12))

/- Search a ray in primitive lattice steps. Stop at the boundary. The
   maximum possible coordinate displacement inside the cube is eleven. -/
private def ray12 (dx dy dz : Int) (b : Nat) :
    Nat → Int → Int → Int → List Nat → List Nat
  | 0, _, _, _, acc => acc
  | n + 1, x, y, z, acc =>
    let u := x + dx
    let v := y + dy
    let w := z + dz
    if 0 ≤ u ∧ u < 12 ∧ 0 ≤ v ∧ v < 12 ∧ 0 ≤ w ∧ w < 12 then
      let p := u.toNat * 144 + v.toNat * 12 + w.toNat
      ray12 dx dy dz b n u v w (if p == b then acc else p :: acc)
    else acc

private def lineCandidates12 (a b : Nat) : List Nat :=
  if a == b then [] else
  let q := unId a
  let r := unId b
  let x := r.1 - q.1
  let y := r.2.1 - q.2.1
  let z := r.2.2 - q.2.2
  let d : Int := Nat.gcd x.natAbs (Nat.gcd y.natAbs z.natAbs)
  let dx := x.tdiv d
  let dy := y.tdiv d
  let dz := z.tdiv d
  let l := ray12 dx dy dz b 11 q.1 q.2.1 q.2.2 []
  ray12 (-dx) (-dy) (-dz) b 11 q.1 q.2.1 q.2.2 l

/- The search is only a source of candidates. Every entry is independently
   checked against the actual collinearity predicate used by Legal. -/
private def checkedLine12 (a b : Nat) : List Nat :=
  (lineCandidates12 a b).filter fun p =>
    decide (p < 1728 ∧ unId a ≠ unId b ∧ unId b ≠ unId p ∧ unId a ≠ unId p ∧
      Collinear (unId a) (unId b) (unId p))

def badLines : Array (Array (List Nat)) :=
  Array.ofFn fun a : Fin 1728 =>
    Array.ofFn fun b : Fin 1728 => checkedLine12 a.val b.val

theorem badLines_safe {S : List Point} (h : Legal 12 S) {a b p : Nat}
    (ha : unId a ∈ S) (hb : unId b ∈ S)
    (hp : p ∈ ((badLines[a]?).getD #[])[b]?.getD []) :
    p < 1728 ∧ unId p ∉ S := by
  rw [badLines, Array.getElem?_ofFn] at hp
  split at hp
  · simp only [Option.getD_some, Array.getElem?_ofFn] at hp
    split at hp
    · simp only [Option.getD_some, checkedLine12, List.mem_filter, decide_eq_true_eq] at hp
      obtain ⟨_, bound, ab, bp, ap, col⟩ := hp
      exact ⟨bound, fun hc => h.nt _ ha _ hb _ hc ab bp ap col⟩
    · simp at hp
  · simp at hp

end FullPlanes
