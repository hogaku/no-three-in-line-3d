import Exact

open NoThreeInCube
namespace FullPlanes

private theorem count_one_short (f : Nat → Nat) (n : Nat) (b : ∀ r, f r ≤ 2)
    (c : ((List.range n).map f).sum + 1 = 2*n) :
    ∃ y < n, f y = 1 ∧ ∀ r < n, r ≠ y → f r = 2 := by
  induction n with
  | zero => simp at c
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append_nat] at c
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at c
    by_cases e : f n = 2
    · obtain ⟨y,hy,fy,rest⟩ := ih (by omega)
      refine ⟨y, by omega, fy, ?_⟩
      intro r hr ne
      by_cases eq : r = n
      · exact eq ▸ e
      · exact rest r (by omega) ne
    · have bounds := bound_sum (List.range n) f 2 (fun r _ => b r)
      rw [List.length_range] at bounds
      have := b n
      refine ⟨n, by omega, by omega, ?_⟩
      intro r hr ne
      exact bounds.2 (by omega) r (List.mem_range.mpr (by omega))

private theorem point12 (x y : Nat) {z : Nat} (hz : z < 12) :
    cell 12 x (y*12+z) = ((x : Int), (y : Int), (z : Int)) := by
  simp only [cell, Prod.mk.injEq, true_and, Int.ofNat_inj]
  omega

private theorem member12 {S : List Point} (h : Legal 12 S) {x y : Nat}
    (hy : y < 12) {p : Point} (hp : p ∈ slice Y (slice X S x) y) :
    ∃ z < 12, occ 12 S x (y*12+z) ∧ p = cell 12 x (y*12+z) := by
  simp only [slice,List.mem_filter,beq_iff_eq,X,Y] at hp
  have hz := (h.grid p hp.1.1).2.2
  have z : p.2.2.toNat < 12 := by omega
  have eq : p = cell 12 x (y*12+p.2.2.toNat) := by
    rw [point12 x y z,Int.toNat_of_nonneg hz.1]
    exact Prod.ext hp.1.2 (Prod.ext hp.2 rfl)
  exact ⟨_,z,⟨by omega,eq ▸ hp.1.1⟩,eq⟩

private theorem row12 {S : List Point} {x y z : Nat} (hz : z < 12)
    (hp : occ 12 S x (y*12+z)) : cell 12 x (y*12+z) ∈ slice Y (slice X S x) y := by
  have p := hp.2
  rw [point12 x y hz] at p ⊢
  simp [slice, X, Y, p]

/-- A 23-point layer consists of one singleton row and eleven two-point rows. -/
theorem near_shape {S : List Point} (h : Legal 12 S) {x : Nat}
    (cnt : (slice X S x).length = 23) :
    ∃ y z : Nat, y < 12 ∧ z < 12 ∧ occ 12 S x (y*12+z) ∧
      (∀ w < 12, occ 12 S x (y*12+w) → w = z) ∧
      (∀ r < 12, r ≠ y → Rich (occ 12 S x) ((List.range 12).map (fun t => r*12+t))) := by
  have e := split Y (slice X S x) 12 (fun p hp => (h.grid p (List.mem_filter.mp hp).1).2.1)
  obtain ⟨y,hy,single,other⟩ := count_one_short
    (fun r => (slice Y (slice X S x) r).length) 12 (row_bound h x) (by rw [e, cnt])
  obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp single
  obtain ⟨z,hz,oz,eq⟩ := member12 h (x:=x) hy (p:=p) (by rw [hp]; simp)
  refine ⟨y,z,hy,hz,oz,?_,?_⟩
  · intro w hw ow
    have mem := row12 hw ow
    rw [hp, List.mem_singleton, eq] at mem
    have := cell_eq mem
    omega
  intro r hr ne
  have len := other r hr ne
  have nd := h.nd.sublist (List.filter_sublist (p:=fun p => X p == (x:Int)))
  have nd' := nd.sublist (List.filter_sublist (p:=fun p => Y p == (r:Int)))
  change (slice Y (slice X S x) r).Nodup at nd'
  have mem := fun p (hp : p ∈ slice Y (slice X S x) r) => member12 h hr hp
  generalize slice Y (slice X S x) r = l at len nd' mem
  match l with
  | [] | [_] | _::_::_::_ => simp at len
  | [a,b] =>
    obtain ⟨i,hi,pi,ei⟩ := mem a (by simp)
    obtain ⟨j,hj,pj,ej⟩ := mem b (by simp)
    have mi : r*12+i ∈ (List.range 12).map (fun t => r*12+t) :=
      List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
    have mj : r*12+j ∈ (List.range 12).map (fun t => r*12+t) :=
      List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩
    simp at nd'
    have neq : i ≠ j := by intro ee; subst j; exact nd' (ei.trans ej.symm)
    by_cases lt : i < j
    · exact ⟨_,mi,_,mj,by omega,pi,pj⟩
    · exact ⟨_,mj,_,mi,by omega,pj,pi⟩

private theorem atMostTwo12 {l : List Point} {p q t : Point}
    (len : l.length ≤ 2) (hp : p ∈ l) (hq : q ∈ l) (hne : p ≠ q) (ht : t ∈ l) :
    t = p ∨ t = q := by
  match l with
  | [] | [_] | [_,_] => simp at hp hq ht <;> grind
  | _::_::_::_ => simp at len

/-- A mask contained in the layer, with the singleton and a pair in
    every other row, already contains every occupied point of the layer. -/
theorem near_exact {S : List Point} (h : Legal 12 S) {x : Nat}
    (_cnt : (slice X S x).length = 23) {y z m : Nat} (_hy : y < 12) (_hz : z < 12)
    (single : ∀ w < 12, occ 12 S x (y*12+w) → w = z)
    (sz : m.testBit (y*12+z) = true)
    (inside : ∀ i, m.testBit i = true → occ 12 S x i)
    (two : ∀ r < 12, r ≠ y → Rich (fun i => m.testBit i = true)
      ((List.range 12).map (fun t => r*12+t))) : Realizes 12 S x m := by
  intro r w hr hw
  constructor
  · intro got
    exact point12 x r hw ▸ (inside _ got).2
  intro ht
  have ow : occ 12 S x (r*12+w) := ⟨by omega,by rw [point12 x r hw]; exact ht⟩
  by_cases eq : r = y
  · subst r
    rw [single w hw ow]
    exact sz
  obtain ⟨i,hi,j,hj,lt,ib,jb⟩ := two r hr eq
  have mem : ∀ k ∈ (List.range 12).map (fun t => r*12+t),
      m.testBit k = true → cell 12 x k ∈ slice Y (slice X S x) r := by
    intro k hk kb
    obtain ⟨t,ht',rfl⟩ := List.mem_map.mp hk
    exact row12 (List.mem_range.mp ht') (inside _ kb)
  have ne : cell 12 x i ≠ cell 12 x j := fun e => Nat.ne_of_lt lt (cell_eq e)
  rcases atMostTwo12 (row_bound h x r) (mem i hi ib) (mem j hj jb) ne (row12 hw ow) with e | e
  · rw [cell_eq e]; exact ib
  · rw [cell_eq e]; exact jb

end FullPlanes
