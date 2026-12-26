import CrossBan

open NoThreeInCube

namespace FullPlanes.Cross

private theorem getD_eq {α : Type} (v : Array α) (i : Nat) (d : α) :
    v.getD i d = v[i]?.getD d := by
  rcases Nat.lt_or_ge i v.size with hi | hi
  · rw [Array.getD, dif_pos hi, Array.getElem?_eq_getElem hi]
    rfl
  · rw [Array.getD, dif_neg (Nat.not_lt.mpr hi), Array.getElem?_eq_none hi]
    rfl

/-- Every set bit fits within one 48-bit word and excludes a point outside S. -/
def Safe (S : List Point) (v : Array Nat) : Prop :=
  ∀ i k : Nat, i < 36 → (v[i]?.getD 0).testBit k = true →
    k < 48 ∧ unId (48*i+k) ∉ S

theorem blank_ok (S : List Point) : Safe S blank := by
  intro i k _ hk
  simp only [blank, Array.getElem?_replicate] at hk
  split at hk <;> simp at hk

variable {S : List Point} {v : Array Nat}

private theorem insert_ok (hv : Safe S v) {p : Nat} (hp : unId p ∉ S) :
    Safe S (v.modify (p / 48) (fun w => w ||| pow48.getD (p % 48) 0)) := by
  intro i k hi hk
  rw [Array.getElem?_modify] at hk
  split at hk
  next e =>
    cases eq : v[i]? with
    | none => simp [eq] at hk
    | some w =>
      have lt : p % 48 < 48 := Nat.mod_lt _ (by decide)
      simp only [eq, Option.map_some, Option.getD_some, getD_eq, pow48,
        Array.getElem?_ofFn, dif_pos lt, Nat.one_shiftLeft, Nat.testBit_or,
        Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hk
      rcases hk with old | rfl
      · exact hv i k hi (by rw [eq]; exact old)
      · rw [← e, Nat.div_add_mod]
        exact ⟨lt,hp⟩
  next => exact hv i k hi hk

private theorem line_ok {l : List Nat} (hl : ∀ p ∈ l, unId p ∉ S) (hv : Safe S v) :
    Safe S (blockLine l v) := by
  induction l generalizing v with
  | nil => exact hv
  | cons p ps ih =>
    exact ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))
      (insert_ok hv (hl p List.mem_cons_self))

private theorem row_ok {r : Array (List Nat)}
    (safe : ∀ j p, unId j ∈ S → p ∈ r[j]?.getD [] → unId p ∉ S)
    {b : List Nat} (hb : ∀ j ∈ b, unId j ∈ S) (hv : Safe S v) :
    Safe S (blockRow r b v) := by
  induction b generalizing v with
  | nil => exact hv
  | cons j js ih =>
    have tail : ∀ k ∈ js, unId k ∈ S := fun k hk => hb k (List.mem_cons_of_mem _ hk)
    rw [blockRow]
    split
    next lt =>
      apply ih tail
      refine line_ok ?_ hv
      intro p hp
      apply safe j p (hb j List.mem_cons_self)
      rw [Array.getElem?_eq_getElem lt]
      exact hp
    next => exact ih tail hv

theorem block_ok (h : Legal 12 S) {a b : List Nat}
    (ha : ∀ i ∈ a, unId i ∈ S) (hb : ∀ i ∈ b, unId i ∈ S) (hv : Safe S v) :
    Safe S (block a b v) := by
  induction a generalizing v with
  | nil => exact hv
  | cons i is ih =>
    rw [block]
    apply ih (fun k hk => ha k (List.mem_cons_of_mem _ hk))
    refine row_ok ?_ hb hv
    intro j p hj hp
    rw [getD_eq] at hp
    exact (badLines_safe h (ha i List.mem_cons_self) hj hp).2

private theorem word_ok {h m r q : Nat} (hv : Safe S v) (hh : h < 12) (hr : Realizes 12 S h m)
    (lt : r < 3) (bits : ∀ k, q.testBit k = true → m.testBit (48*r+k) = true) :
    v.getD (3*h+r) 0 &&& q = 0 := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨k,hk,hq⟩ := common_bit ne
  rw [getD_eq] at hk
  obtain ⟨kl,excluded⟩ := hv (3*h+r) k (by omega) hk
  let p := 48*r+k
  have pl : p < 144 := by unfold p; omega
  have hit : m.testBit p = true := bits k hq
  have member := hr (p/12) (p%12) (by omega) (by omega)
  rw [Nat.mul_comm, Nat.div_add_mod] at member
  apply excluded
  have eq : unId (48*(3*h+r)+k) = ((h : Int), ↑(p/12), ↑(p%12)) := by
    unfold unId p
    simp only [Prod.mk.injEq, Int.ofNat_inj]
    omega
  exact eq.symm ▸ (member.mp hit)

theorem clear_ok {h m : Nat} (hv : Safe S v) (hh : h < 12)
    (hr : Realizes 12 S h m) : clear (part v h) (packs 12 m) = true := by
  simp only [clear, part, packs, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨word_ok (r:=0) hv hh hr (by decide) ?_, word_ok (r:=1) hv hh hr (by decide) ?_⟩,
    word_ok (r:=2) hv hh hr (by decide) ?_⟩
  · intro i hi
    rw [Nat.testBit_mod_two_pow, Bool.and_eq_true] at hi
    simpa using hi.2
  · intro i hi
    rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, Nat.testBit_shiftRight] at hi
    exact hi.2
  · intro i hi
    rw [Nat.testBit_shiftRight] at hi
    exact hi

end FullPlanes.Cross
