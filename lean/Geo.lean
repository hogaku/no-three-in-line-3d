import Layers

open NoThreeInCube

namespace FullPlanes

/-- Exact occupancy within the grid. Bits outside the grid do not matter. -/
def Realizes (n : Nat) (S : List Point) (x m : Nat) : Prop :=
  ∀ y z : Nat, y < n → z < n →
    (m.testBit (y*n+z) = true ↔ ((x : Int), (y : Int), (z : Int)) ∈ S)

/-- With gaps in ratio u:v, return the one forbidden middle bit, or zero
    when the line does not meet the middle layer at a lattice point. -/
def middleCell (n u v i k : Nat) : Nat :=
  let y := v * (i / n) + u * (k / n)
  let z := v * (i % n) + u * (k % n)
  if y % (u+v) == 0 && z % (u+v) == 0 then
    2 ^ ((y / (u+v)) * n + z / (u+v))
  else 0

private theorem weightedLt {n u v p q : Nat} (hu : 0 < u) (hv : 0 < v)
    (hp : p < n) (hq : q < n) : (v*p + u*q) / (u+v) < n := by
  apply Nat.div_lt_of_lt_mul
  rw [Nat.add_mul, Nat.add_comm (u*n)]
  exact Nat.add_lt_add (Nat.mul_lt_mul_of_pos_left hp hv) (Nat.mul_lt_mul_of_pos_left hq hu)

private theorem weightedDiff {u v x y z : Nat} (eq : v*x + u*z = (u+v)*y) :
    ((u : Int)+v) * ((y : Int)-x) = (u : Int) * ((z : Int)-x) := by
  have he := congrArg (fun k : Nat => (k : Int)) eq
  simp only [Int.natCast_mul, Int.natCast_add] at he
  rw [Int.mul_sub, Int.mul_sub, ←he, Int.add_mul]
  omega

/-- Two coordinates satisfying the same weighted interpolation give a
    vanishing component of the cross product. -/
private theorem weightedCross {u v a b c i j k : Nat} (hu : 0 < u)
    (hx : v*a + u*c = (u+v)*b) (hy : v*i + u*k = (u+v)*j) :
    ((b : Int)-a) * ((k : Int)-i) = ((j : Int)-i) * ((c : Int)-a) := by
  apply Int.eq_of_mul_eq_mul_left (show (u : Int) + v ≠ 0 by omega)
  rw [←Int.mul_assoc, ←Int.mul_assoc _ ((j : Int)-i), weightedDiff hx, weightedDiff hy,
    Int.mul_assoc, Int.mul_assoc, Int.mul_comm ((c : Int)-a)]

theorem missesWeighted {n : Nat} {S : List Point} (h : Legal n S)
    {a b c u v A B C : Nat} (ord : (a < b ∧ b < c) ∨ (c < b ∧ b < a))
    (hu : 0 < u) (hv : 0 < v)
    (eq : v*a + u*c = (u+v)*b)
    (pa : Realizes n S a A) (pb : Realizes n S b B) (pc : Realizes n S c C)
    {i k : Nat} (hi : i < n*n) (hk : k < n*n)
    (ai : A.testBit i = true) (ck : C.testBit k = true) :
    middleCell n u v i k &&& B = 0 := by
  have hn : 0 < n := by cases n <;> simp_all
  have iyi : i/n < n := Nat.div_lt_of_lt_mul hi
  have iky : k/n < n := Nat.div_lt_of_lt_mul hk
  have izi : i%n < n := Nat.mod_lt i hn
  have ikz : k%n < n := Nat.mod_lt k hn
  have p := pa (i/n) (i%n) iyi izi
  have q := pc (k/n) (k%n) iky ikz
  rw [Nat.mul_comm (i/n), Nat.div_add_mod] at p
  rw [Nat.mul_comm (k/n), Nat.div_add_mod] at q
  apply Classical.byContradiction
  intro ne
  obtain ⟨j,hj,bit⟩ := common_bit ne
  let y := v * (i/n) + u * (k/n)
  let z := v * (i%n) + u * (k%n)
  change (if y % (u+v) == 0 && z % (u+v) == 0 then
      2 ^ ((y / (u+v)) * n + z / (u+v)) else (0 : Nat)).testBit j = true at hj
  split at hj
  next ok =>
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hj
    rw [←hj] at bit
    have pm := (pb _ _ (weightedLt hu hv iyi iky) (weightedLt hu hv izi ikz)).mp bit
    have ey : v * (i/n) + u * (k/n) = (u+v)*(y/(u+v)) := by
      simpa only [ok.1, Nat.add_zero] using (Nat.div_add_mod y (u+v)).symm
    have ez : v * (i%n) + u * (k%n) = (u+v)*(z/(u+v)) := by
      simpa only [ok.2, Nat.add_zero] using (Nat.div_add_mod z (u+v)).symm
    apply h.nt _ (p.mp ai) _ pm _ (q.mp ck)
    · simp; omega
    · simp; omega
    · simp; omega
    exact ⟨weightedCross hu eq ey, weightedCross hu ey ez, weightedCross hu ez eq⟩
  next => simp at hj

def swapXY (p : Point) : Point := (p.2.1,p.1,p.2.2)
def zxy (p : Point) : Point := (p.2.2,p.1,p.2.1)

theorem mem_swapXY (S : List Point) (x y z : Int) :
    (y,x,z) ∈ S.map swapXY ↔ (x,y,z) ∈ S := by
  constructor
  · intro hm
    obtain ⟨⟨i,j,k⟩,hi,e⟩ := List.mem_map.mp hm
    simp [swapXY] at e
    exact e.1 ▸ e.2.1 ▸ e.2.2 ▸ hi
  · exact fun hm => List.mem_map.mpr ⟨(x,y,z),hm,rfl⟩

theorem mem_zxy (S : List Point) (x y z : Int) :
    (z,x,y) ∈ S.map zxy ↔ (x,y,z) ∈ S := by
  constructor
  · intro hm
    obtain ⟨⟨i,j,k⟩,hi,e⟩ := List.mem_map.mp hm
    simp [zxy] at e
    exact e.1 ▸ e.2.1 ▸ e.2.2 ▸ hi
  · exact fun hm => List.mem_map.mpr ⟨(x,y,z),hm,rfl⟩

theorem legal_swapXY {n : Nat} {S : List Point} (h : Legal n S) :
    Legal n (S.map swapXY) := by
  constructor
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ h.nd
    intro a b ne eq
    exact ne (congrArg swapXY eq)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have g := h.grid q hq
    exact ⟨g.2.1,g.1,g.2.2⟩
  · intro a ha b hb c hc
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    intro pq qr pr col
    exact h.nt p hp q hq r hr (fun e => pq (congrArg swapXY e))
      (fun e => qr (congrArg swapXY e)) (fun e => pr (congrArg swapXY e))
      ⟨col.1.symm,col.2.2.symm,col.2.1.symm⟩

theorem legal_zxy {n : Nat} {S : List Point} (h : Legal n S) :
    Legal n (S.map zxy) := by
  constructor
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ h.nd
    intro a b ne eq
    exact ne (congrArg (fun p : Point => (p.2.1,p.2.2,p.1)) eq)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have g := h.grid q hq
    exact ⟨g.2.2,g.1,g.2.1⟩
  · intro a ha b hb c hc
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    intro pq qr pr col
    exact h.nt p hp q hq r hr (fun e => pq (congrArg zxy e))
      (fun e => qr (congrArg zxy e)) (fun e => pr (congrArg zxy e))
      ⟨col.2.1,col.2.2,col.1⟩

end FullPlanes
