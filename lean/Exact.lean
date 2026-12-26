import Geo

open NoThreeInCube

namespace FullPlanes

private theorem unpackCell {n : Nat} (x y : Nat) {z : Nat} (hz : z < n) :
    cell n x (y*n+z) = ((x : Int), (y : Int), (z : Int)) := by
  have hn : 0 < n := by omega
  simp only [cell, Nat.mul_comm y n, Nat.mul_add_div hn, Nat.div_eq_of_lt hz,
    Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hz]

private theorem oneOfTwo {l : List Point} {p q t : Point}
    (len : l.length = 2) (hp : p ∈ l) (hq : q ∈ l) (hne : p ≠ q) (ht : t ∈ l) :
    t = p ∨ t = q := by
  match l with
  | [] | [_] | _::_::_::_ => simp at len
  | [a,b] => simp at hp hq ht; grind

/-- Two distinct occupied cells per row exhaust each row of a full layer.
    Consequently a catalog entry contained in that layer describes it exactly. -/
theorem exact_of_two {n : Nat} {S : List Point} (h : Legal n S) {x : Nat}
    (full : (slice X S x).length = 2*n) {b : List Nat}
    (inside : Inside (occ n S x) b)
    (two : ∀ r ∈ rows n, Rich (fun i => i ∈ b) r) :
    Realizes n S x (encode b) := by
  intro y z hy hz
  rw [encode_bit]
  constructor
  · intro hb
    exact unpackCell x y hz ▸ (inside _ hb).2
  intro ht
  let r := (List.range n).map (fun t => y*n+t)
  have hr : r ∈ rows n := List.mem_map.mpr ⟨y,List.mem_range.mpr hy,rfl⟩
  obtain ⟨i,hi,j,hj,lt,ib,jb⟩ := two r hr
  have mem : ∀ k ∈ r, k ∈ b → cell n x k ∈ slice Y (slice X S x) y := by
    intro k hk kb
    obtain ⟨t,ht',rfl⟩ := List.mem_map.mp hk
    have pk := (inside _ kb).2
    rw [unpackCell x y (List.mem_range.mp ht')] at pk ⊢
    simp [slice,X,Y,pk]
  have pt : cell n x (y*n+z) ∈ slice Y (slice X S x) y := by
    rw [unpackCell x y hz]
    simp [slice,X,Y,ht]
  have ne : cell n x i ≠ cell n x j := fun e => Nat.ne_of_lt lt (cell_eq e)
  rcases oneOfTwo ((layer h x).2 full y hy) (mem i hi ib) (mem j hj jb) ne pt with e | e
  · rw [cell_eq e]; exact ib
  · rw [cell_eq e]; exact jb

end FullPlanes
