import Capacity
import Exact

open NoThreeInCube
namespace FullPlanes

private def swapYZ (p : Point) : Point := (p.1,p.2.2,p.2.1)

private theorem legal_swapYZ {n : Nat} {S : List Point} (h : Legal n S) :
    Legal n (S.map swapYZ) := by
  constructor
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ h.nd
    intro a b ne e
    exact ne (congrArg swapYZ e)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have g := h.grid q hq
    exact ⟨g.1,g.2.2,g.2.1⟩
  · intro a ha b hb c hc
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    intro pq qr pr col
    exact h.nt p hp q hq r hr (fun e => pq (congrArg swapYZ e))
      (fun e => qr (congrArg swapYZ e)) (fun e => pr (congrArg swapYZ e))
      ⟨col.2.2.symm,col.2.1.symm,col.1.symm⟩

private theorem transpose_occ {n : Nat} {S : List Point} {x a z : Nat}
    (ha : a < n) (hz : z < n) (hp : occ n (S.map swapYZ) x (z*n+a)) :
    occ n S x (a*n+z) := by
  have hn : 0 < n := by omega
  constructor
  · have l := Nat.mul_le_mul_right n ha
    rw [Nat.succ_mul] at l
    omega
  · have h := hp.2
    obtain ⟨p,hp,e⟩ := List.mem_map.mp h
    have eq : p = cell n x (a*n+z) := by
      have f := congrArg swapYZ e
      change p = swapYZ (cell n x (z*n+a)) at f
      rw [f]
      simp only [swapYZ, cell, Nat.mul_comm a n, Nat.mul_comm z n, Nat.mul_add_div hn,
        Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hz, Nat.add_zero, Nat.mul_add_mod,
        Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hz]
    exact eq ▸ hp

/-- In a full layer, every column contains two distinct points. -/
theorem colRich {n : Nat} {S : List Point} (h : Legal n S) {x : Nat}
    (full : (slice X S x).length = 2*n) (z : Nat) (hz : z < n) :
    ∃ a b : Nat, a < b ∧ b < n ∧ occ n S x (a*n+z) ∧ occ n S x (b*n+z) := by
  have ft : (slice X (S.map swapYZ) x).length = 2*n := by
    rw [slice, List.filter_map, List.length_map]
    exact full
  let r := (List.range n).map (fun a => z*n+a)
  have hr : r ∈ rows n := List.mem_map.mpr ⟨z,List.mem_range.mpr hz,rfl⟩
  obtain ⟨i,hi,j,hj,lt,pi,pj⟩ := rich (legal_swapYZ h) ft _ hr
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
  exact ⟨a,b,by omega,List.mem_range.mp hb,transpose_occ (List.mem_range.mp ha) hz pi,
    transpose_occ (List.mem_range.mp hb) hz pj⟩

private theorem capAux_ok (row : Nat → Nat) (z k once twice : Nat)
    (h : twice.testBit z = true ∨
      (once.testBit z = true ∧ ∃ a < k, (row a).testBit z = true) ∨
      (∃ a b : Nat, a < b ∧ b < k ∧ (row a).testBit z = true ∧ (row b).testBit z = true)) :
    (capAux row once twice k).testBit z = true := by
  induction k generalizing once twice with
  | zero => simpa [capAux] using h
  | succ k ih =>
    rw [capAux]
    apply ih
    simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true]
    rcases h with old | ⟨o,a,ha,hit⟩ | ⟨a,b,lt,hb,ra,rb⟩
    · exact Or.inl (Or.inl old)
    · by_cases e : a = k
      · subst a
        exact Or.inl (Or.inr ⟨o,hit⟩)
      · exact Or.inr (Or.inl ⟨Or.inl o,a,by omega,hit⟩)
    · by_cases e : b = k
      · subst b
        exact Or.inr (Or.inl ⟨Or.inr rb,a,lt,ra⟩)
      · exact Or.inr (Or.inr ⟨a,b,lt,by omega,ra,rb⟩)

/-- The capacity filter cannot reject a mask with at least two possible
    entries in every column. -/
theorem capacity_ok {n : Nat} {row : Nat → Nat}
    (h : ∀ z < n, ∃ a b : Nat, a < b ∧ b < n ∧
      (row a).testBit z = true ∧ (row b).testBit z = true) :
    capacity n (2^n-1) row = true := by
  unfold capacity
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro z
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases hz : z < n
  · have hit := capAux_ok row z n 0 0 (Or.inr (Or.inr (h z hz)))
    simp [hit]
  · simp [hz]

private theorem aboveSetBit {m i j : Nat} (h : i < j) (hi : m.testBit i = true) :
    (m-1).testBit j = m.testBit j := by
  induction j generalizing m i with
  | zero => omega
  | succ j ih =>
    rw [Nat.testBit_succ, Nat.testBit_succ]
    by_cases odd : m % 2 = 1
    · rw [show (m-1)/2 = m/2 by omega]
    rw [show (m-1)/2 = m/2-1 by omega]
    cases i with
    | zero => exact False.elim (odd (Nat.mod_two_eq_one_iff_testBit_zero.mpr hi))
    | succ i =>
      rw [Nat.testBit_succ] at hi
      exact ih (Nat.lt_of_succ_lt_succ h) hi

/-- Removing the lowest set bit leaves the higher one present. -/
theorem twoBits {m i j : Nat} (h : i < j) (hi : m.testBit i = true)
    (hj : m.testBit j = true) : (m &&& (m-1) != 0) = true := by
  apply bne_iff_ne.mpr
  intro hz
  have f := congrArg (fun k : Nat => k.testBit j) hz
  simp [Nat.testBit_and, aboveSetBit h hi, hj] at f

end FullPlanes
