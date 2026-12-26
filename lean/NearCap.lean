import Near
import NearRows
import Columns

open NoThreeInCube

namespace FullPlanes.Near

private def turn (p : Point) : Point := (p.1,p.2.2,p.2.1)

private theorem turnLegal {S : List Point} (h : Legal 12 S) :
    Legal 12 (S.map turn) := by
  constructor
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ h.nd
    intro a b ne e
    exact ne (congrArg turn e)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have g := h.grid q hq
    exact ⟨g.1,g.2.2,g.2.1⟩
  · intro a ha b hb c hc
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    intro pq qr pr col
    exact h.nt p hp q hq r hr (fun e => pq (congrArg turn e))
      (fun e => qr (congrArg turn e)) (fun e => pr (congrArg turn e))
      ⟨col.2.2.symm,col.2.1.symm,col.1.symm⟩

private theorem turnOcc {S : List Point} {x y z : Nat}
    (hy : y < 12) (hz : z < 12) (hp : occ 12 (S.map turn) x (z*12+y)) :
    occ 12 S x (y*12+z) := by
  obtain ⟨p,hp,e⟩ := List.mem_map.mp hp.2
  have eq : p = cell 12 x (y*12+z) := by
    have f := congrArg turn e
    change p = turn (cell 12 x (z*12+y)) at f
    rw [f]
    simp only [turn,cell,Nat.mul_comm y 12,Nat.mul_comm z 12,
      Nat.mul_add_div (by decide : 0 < 12), Nat.div_eq_of_lt hy,Nat.div_eq_of_lt hz,
      Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt hz]
  exact ⟨by omega,eq ▸ hp⟩

private def any4 (m : Mask) := m.a ||| m.b ||| m.c
private def two4 (m : Mask) := (m.a &&& m.b) ||| ((m.a ||| m.b) &&& m.c)
private def any2 (m : Mask) := any4 m ||| (any4 m >>> 24)
private def two2 (m : Mask) := two4 m ||| (two4 m >>> 24) ||| (any4 m &&& (any4 m >>> 24))
private def any1 (m : Mask) := any2 m ||| (any2 m >>> 12)
private def two1 (m : Mask) := two2 m ||| (two2 m >>> 12) ||| (any2 m &&& (any2 m >>> 12))

private theorem rowHit {m : Mask} {i z : Nat} (hi : i < 12)
    (hit : (row m i).testBit z = true) :
    (i = 0 ∧ m.a.toNat.testBit z = true) ∨
    (i = 1 ∧ m.a.toNat.testBit (12+z) = true) ∨
    (i = 2 ∧ m.a.toNat.testBit (24+z) = true) ∨
    (i = 3 ∧ m.a.toNat.testBit (36+z) = true) ∨
    (i = 4 ∧ m.b.toNat.testBit z = true) ∨
    (i = 5 ∧ m.b.toNat.testBit (12+z) = true) ∨
    (i = 6 ∧ m.b.toNat.testBit (24+z) = true) ∨
    (i = 7 ∧ m.b.toNat.testBit (36+z) = true) ∨
    (i = 8 ∧ m.c.toNat.testBit z = true) ∨
    (i = 9 ∧ m.c.toNat.testBit (12+z) = true) ∨
    (i = 10 ∧ m.c.toNat.testBit (24+z) = true) ∨
    (i = 11 ∧ m.c.toNat.testBit (36+z) = true) := by
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [row,UInt64.toNat_shiftRight,UInt64.toNat_and,Nat.testBit_shiftRight,Nat.testBit_and] at hit <;>
    simp [hit.1]

private theorem any1_ok {m : Mask} {i z : Nat} (hi : i < 12)
    (hit : (row m i).testBit z = true) : (any1 m).toNat.testBit z = true := by
  have h := rowHit hi hit
  simp [any1,any2,any4,UInt64.toNat_or,UInt64.toNat_shiftRight,
    Nat.testBit_shiftRight,Nat.testBit_or,← Nat.add_assoc]
  grind

set_option maxHeartbeats 1600000 in
private theorem two1_ok {m : Mask} {i j z : Nat} (hi : i < 12) (hj : j < 12) (ne : i ≠ j)
    (h1 : (row m i).testBit z = true) (h2 : (row m j).testBit z = true) :
    (two1 m).toNat.testBit z = true := by
  have h := rowHit hi h1
  have g := rowHit hj h2
  simp [two1,two2,two4,any2,any4,UInt64.toNat_or,UInt64.toNat_and,UInt64.toNat_shiftRight,
    Nat.testBit_shiftRight,Nat.testBit_or,Nat.testBit_and,← Nat.add_assoc]
  grind

private theorem allLow {u : UInt64} (ha : ∀ z < 12, u.toNat.testBit z = true) :
    u &&& 4095 = 4095 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and]
  change u.toNat &&& (2^12-1) = 2^12-1
  apply Nat.eq_of_testBit_eq
  intro z
  rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one]
  by_cases hz : z < 12
  · simp [ha z hz]
  · simp [hz]

private theorem almostLow {u : UInt64} {i : Nat} (hi : i < 12)
    (ha : ∀ z < 12, z ≠ i → u.toNat.testBit z = true) :
    let missing := 4095 - (u &&& 4095).toNat
    missing &&& (missing - 1) = 0 := by
  by_cases e : u.toNat.testBit i = true
  · have h := allLow (u:=u) (by
      intro z hz
      by_cases he : z = i
      · exact he ▸ e
      · exact ha z hz he)
    rw [h]
    decide
  have eq : (u &&& 4095).toNat = ((2^12-1) ^^^ (2^i)) := by
    rw [UInt64.toNat_and]
    change u.toNat &&& (2^12-1) = _
    apply Nat.eq_of_testBit_eq
    intro z
    rw [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow]
    by_cases h : z = i
    · subst z
      simp [e,hi]
    by_cases hz : z < 12
    · simp [ha z hz h,hz,Ne.symm h]
    · simp [hz,Ne.symm h]
  rw [eq]
  have h : ∀ k : Fin 12,
      let missing : Nat := 4095 - ((2^12 - 1) ^^^ (2^k.val))
      missing &&& (missing-1) = 0 := by decide +kernel
  exact h ⟨i,hi⟩

theorem capacity23_ok {m : Mask} {S : List Point} (h : Legal 12 S) {x : Nat}
    (cnt : (slice X S x).length = 23)
    (hm : ∀ y z : Nat, y < 12 → z < 12 → occ 12 S x (y*12+z) → (row m y).testBit z = true) :
    capacity23 m = true := by
  have ht : (slice X (S.map turn) x).length = 23 := by
    rw [slice,List.filter_map,List.length_map]
    exact cnt
  obtain ⟨j,i,hj,hi,one,_,many⟩ := near_shape (turnLegal h) ht
  have pair : ∀ z < 12, z ≠ j → ∃ a b : Nat, a < 12 ∧ b < 12 ∧ a ≠ b ∧
      (row m a).testBit z = true ∧ (row m b).testBit z = true := by
    intro z hz ne
    obtain ⟨p,hp,q,hq,lt,pa,pb⟩ := many z hz ne
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
    have aa := List.mem_range.mp ha
    have bb := List.mem_range.mp hb
    exact ⟨a,b,aa,bb,by omega,hm a z aa hz (turnOcc aa hz pa),hm b z bb hz (turnOcc bb hz pb)⟩
  have first : any1 m &&& 4095 = 4095 := by
    apply allLow
    intro z hz
    by_cases e : z = j
    · subst z
      exact any1_ok hi (hm i j hi hj (turnOcc hi hj one))
    obtain ⟨a,_,ha,_,_,hh,_⟩ := pair z hz e
    exact any1_ok ha hh
  have second := almostLow (u:=two1 m) hj (by
    intro z hz ne
    obtain ⟨a,b,ha,hb,ab,fa,fb⟩ := pair z hz ne
    exact two1_ok ha hb ab fa fb)
  unfold capacity23
  dsimp only
  rw [Bool.and_eq_true]
  exact ⟨beq_iff_eq.mpr first,beq_iff_eq.mpr second⟩

end FullPlanes.Near
