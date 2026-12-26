import CrossTest
import CrossIndexProof
import Normalize

open NoThreeInCube
namespace FullPlanes.Cross

def value (p : Probe) : Nat := if p.full then 24 else if fits p then 23 else 22

private theorem sum_mono {α : Type} {f g : α → Nat} (l : List α)
    (hle : ∀ p ∈ l, f p ≤ g p) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (hle a (by simp)) (ih (by intro p hp; exact hle p (by simp [hp])))

private theorem perm_sum {l r : List Nat} (p : l.Perm r) : l.sum = r.sum := by
  induction p with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b l => simp [Nat.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

-- At any point the running allowance still overestimates the sum of
-- capacities. Early exit only uses the initial (optimistic) allowances.
private theorem drain_bound {qs : List Probe} {n : Nat} (ok : drain qs n = true) :
    n + (qs.map value).sum ≤ 276 + (qs.map amount).sum := by
  induction qs generalizing n with
  | nil => simpa [drain] using ok
  | cons p ps ih =>
    rw [drain] at ok
    split at ok
    next h =>
      apply Nat.add_le_add h
      apply sum_mono
      intro q _
      unfold value amount
      split
      · exact Nat.le_refl _
      · split <;> decide
    next h =>
      simp only [List.map_cons,List.sum_cons]
      split at ok
      next keep =>
        have eq : value p = amount p := by
          unfold value amount
          rcases Bool.or_eq_true_iff.mp keep with u|u <;> simp [u]
        have := ih ok
        omega
      next drop =>
        have eq : value p + 1 = amount p := by
          have hu : p.full = false := by cases H : p.full <;> simp_all
          have hv : fits p = false := by cases H : fits p <;> simp_all
          simp [value,amount,hu,hv]
        have := ih ok
        omega

theorem ruled_bound {idx : Index} {v rs cs : Array Nat} {anchor : Nat}
    {S : List Point} (h : Legal 12 S)
    (each : ∀ j < 12, (slice X S j).length ≤ value (ask idx v anchor rs cs j))
    (ok : ruled idx v anchor rs cs = true) : S.length ≤ 276 := by
  let ps := (List.range 12).map (ask idx v anchor rs cs)
  let cmp := fun p q : Probe => decide (p.cost ≥ q.cost)
  have cap : (ps.map value).sum ≤ 276 := by
    have bound := drain_bound (qs:=ps.mergeSort cmp) (n:=((ps.mergeSort cmp).map amount).sum) ok
    rw [perm_sum ((List.mergeSort_perm ps cmp).map value)] at bound
    omega
  have le := sum_mono (f:=fun j => (slice X S j).length)
    (g:=value ∘ ask idx v anchor rs cs) (List.range 12)
    (fun j hj => each j (List.mem_range.mp hj))
  rw [FullPlanes.split X S 12 (fun p hp => (h.grid p hp).1)] at le
  exact Nat.le_trans le (by simpa only [ps,List.map_map] using cap)

end FullPlanes.Cross
