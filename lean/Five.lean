import Layers

open NoThreeInCube
namespace FullPlanes

/-- Heights of the planes that meet the planar cap of 2n points. -/
def fulls (n : Nat) (S : List Point) :=
  (List.range n).filter (fun a => (slice X S a).length == 2*n)

/-- Charge k-1 points to every layer and at most one more to each full layer. -/
private theorem charge (l : List Nat) (f : Nat → Nat) (k : Nat)
    (h : ∀ i, f i ≤ k) :
    (l.map f).sum ≤ l.length * (k-1) + (l.filter (fun i => f i == k)).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have u := h a
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, List.filter_cons]
    by_cases e : f a = k
    · rw [if_pos (beq_iff_eq.mpr e), List.length_cons]
      omega
    · rw [if_neg (fun t => e (beq_iff_eq.mp t))]
      omega

theorem many {n : Nat} {S : List Point} (hn : 0 < n) (h : Legal n S)
    (big : n*(2*n-1)+4 < S.length) : 5 ≤ (fulls n S).length := by
  by_cases hzero : n = 0
  · exact False.elim (Nat.ne_of_gt hn hzero)
  have b := charge (List.range n) (fun a => (slice X S a).length)
    (2*n) (fun a => (layer h a).1)
  rw [split X S n (fun p hp => (h.grid p hp).1), List.length_range] at b
  change S.length ≤ n * (2*n-1) + (fulls n S).length at b
  omega

private theorem filter_mono (l : List Nat) (p q : Nat → Bool)
    (h : ∀ i ∈ l.filter p, q i = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have t := ih (by
      intro i hi
      apply h
      obtain ⟨m,e⟩ := List.mem_filter.mp hi
      exact List.mem_filter.mpr ⟨List.mem_cons_of_mem _ m,e⟩)
    cases ha : p a with
    | false =>
      cases hq : q a <;> simp only [List.filter_cons, ha, hq, Bool.false_eq_true,
        if_false, if_true, List.length_cons] <;> omega
    | true =>
      have hq := h a (List.mem_filter.mpr ⟨by simp,ha⟩)
      simp only [List.filter_cons, ha, hq, if_true, List.length_cons]
      omega

theorem five_of_full {n : Nat} {S : List Point} (m : 5 ≤ (fulls n S).length)
    (p : Nat → Bool) (hp : ∀ x ∈ fulls n S, p x = true) :
    5 ≤ ((List.range n).filter p).length :=
  Nat.le_trans m (filter_mono (List.range n) (fun a => (slice X S a).length == 2*n) p hp)

abbrev HT := Nat × Nat × Nat

private def choices : List Nat → List (List Nat)
  | [] => [[]]
  | a :: l => let b := choices l; b ++ b.map (a :: ·)

private theorem mem_choices (l : List Nat) (p : Nat → Bool) :
    l.filter p ∈ choices l := by
  induction l with
  | nil => simp [choices]
  | cons a l ih =>
    rw [choices, List.filter_cons, List.mem_append]
    split
    · exact Or.inr (List.mem_map_of_mem (f := (a :: ·)) ih)
    · exact Or.inl ih

/-- Every set of at least five heights contains a triple from the given list. -/
def covers (n : Nat) (ts : List HT) : Bool :=
  (choices (List.range n)).all fun z =>
    if z.length < 5 then true
    else ts.any fun t => decide (t.1 ∈ z ∧ t.2.1 ∈ z ∧ t.2.2 ∈ z)

theorem covered {n : Nat} {S : List Point} {ts : List HT}
    (cov : covers n ts = true) (m : 5 ≤ (fulls n S).length) :
    ∃ t ∈ ts, t.1 ∈ fulls n S ∧ t.2.1 ∈ fulls n S ∧ t.2.2 ∈ fulls n S := by
  have hz : fulls n S ∈ choices (List.range n) := mem_choices _ _
  unfold covers at cov
  have ht := List.all_eq_true.mp cov _ hz
  rw [if_neg (Nat.not_lt.mpr m)] at ht
  obtain ⟨t,mem,ok⟩ := List.any_eq_true.mp ht
  exact ⟨t,mem,of_decide_eq_true ok⟩

end FullPlanes
