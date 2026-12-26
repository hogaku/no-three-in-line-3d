import Columns
import Catalog

open NoThreeInCube

namespace FullPlanes

variable {n : Nat} {P : Nat → Prop}

/-- An upper approximation to the cells of a fixed full layer. -/
private def Visible (n : Nat) (P : Nat → Prop) (m : Packs) : Prop :=
  ∀ y z : Nat, y < n → z < n → P (y*n+z) →
    (rowAt n (2^n-1) m y).testBit z = true

private theorem packs_ok {m : Nat} (h : Retains P m) : Visible n P (packs n m) := by
  intro y z _ hz hp
  have b := h (y*n+z) hp
  unfold rowAt
  split
  next e =>
    have yy : y*n+n ≤ 4*n := by
      simpa only [Nat.succ_mul] using Nat.mul_le_mul_right n e
    simp only [packs, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow,
      Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by omega,b⟩,hz⟩
  next e =>
    have ya := Nat.mul_le_mul_right n (Nat.le_of_not_gt e)
    split
    next e' =>
      have yy : y*n+n ≤ 8*n := by
        simpa only [Nat.succ_mul] using Nat.mul_le_mul_right n e'
      simp only [packs, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow,
        Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
      rw [show 4*n + (y*n - 4*n + z) = y*n+z by omega]
      exact ⟨⟨by omega,b⟩,hz⟩
    next e' =>
      have yb := Nat.mul_le_mul_right n (Nat.le_of_not_gt e')
      simp only [packs, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
        Bool.and_eq_true, decide_eq_true_eq]
      rw [show 8*n + (y*n - 8*n + z) = y*n+z by omega]
      exact ⟨b,hz⟩

private theorem sweep_ok {t : Array Packs} (ht : ∀ j, P j →
    Visible n P (t[j]?.getD ⟨0,0,0⟩)) {l : List Nat} (hl : Inside P l)
    {m : Packs} (hm : Visible n P m) : Visible n P (sweep t m.a m.b m.c l) := by
  induction l generalizing m with
  | nil => exact hm
  | cons j l ih =>
    let p := t[j]?.getD ⟨0,0,0⟩
    refine ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))
      (m:=⟨m.a &&& p.a,m.b &&& p.b,m.c &&& p.c⟩) ?_
    intro y z hy hz hp
    have a := hm y z hy hz hp
    have b := ht j (hl j (by simp)) y z hy hz hp
    change (rowAt n (2^n-1) p y).testBit z = true at b
    unfold rowAt at *
    split <;> simp_all only [if_true, if_false, Nat.testBit_and, Nat.testBit_shiftRight,
      Bool.and_eq_true] <;> grind

private theorem mark_ok (h : Board n P) {i : Nat} (hi : P i) {l : List Nat}
    (hl : Inside P l) {m : Packs} (hm : Visible n P m) :
    Visible n P (mark (packedLines n) i l m) := by
  apply sweep_ok _ hl hm
  intro j hj
  simp only [packedLines, lines, tab, Array.getElem?_map, List.getElem?_toArray,
    List.getElem?_map, List.getElem?_range (h.bounded i hi), List.getElem?_range (h.bounded j hj),
    Option.map_some, Option.getD_some]
  apply packs_ok
  intro k hk
  simp [encode_bit, h.bounded k hk, h.good i j k hi hj hk]

private theorem pBranches_eq (v : Bool) (l : List Nat) (f : Nat → List (List Nat)) :
    pBranches v l f = l.flatMap f := by
  cases v <;> simp [pBranches,branches_eq]


/-- The board chosen for the query still has two available cells in every
    column, so the column test cannot cut off its branch. -/
private theorem cap_of_board {S : List Point} (h : Legal n S) {x : Nat}
    (full : (slice X S x).length = 2*n)
    {m : Packs} (hm : Visible n (occ n S x) m) :
    capacity n (2^n-1) (rowAt n (2^n-1) m) = true := by
  apply capacity_ok
  intro z hz
  obtain ⟨a,b,lt,hb,pa,pb⟩ := colRich h full z hz
  exact ⟨a,b,lt,hb,hm a z (by omega) hz pa,hm b z hb hz pb⟩

private theorem rec_complete {S : List Point} (h : Legal n S) {x : Nat}
    (full : (slice X S x).length = 2*n) (d : Nat) {rs : List Nat}
    (rs_le : ∀ y ∈ rs, y < n) (hlen : rs.length = d)
    {l : List Nat} (hl : Inside (occ n S x) l)
    {m : Packs} (hm : Visible n (occ n S x) m)
    (done : ∀ y < n, y ∈ rs ∨ Rich (· ∈ l) (oneRow n y)) :
    ∃ b ∈ recFast n (2^n-1) (cardTable n) (packedLines n) l m d rs,
      Inside (occ n S x) b ∧ ∀ r ∈ rows n, Rich (· ∈ b) r := by
  induction d generalizing rs l m with
  | zero =>
    refine ⟨l,by simp [recFast],hl,?_⟩
    intro r hr
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hr
    apply (done y (List.mem_range.mp hy)).resolve_left
    simp [List.length_eq_zero_iff.mp hlen]
  | succ d ih =>
    cases rs with
    | nil => simp at hlen
    | cons y ys =>
      let rs := y::ys
      let g := tight n (2^n-1) (cardTable n) m y n rs
      let r := if g ∈ rs then g else y
      have hr : r ∈ rs := by
        unfold r
        split
        · assumption
        · exact List.mem_cons_self
      have rlt := rs_le r hr
      have brd := board_of_full h full
      have rr : oneRow n r ∈ rows n :=
        List.mem_map.mpr ⟨r,List.mem_range.mpr rlt,rfl⟩
      obtain ⟨i,hi,j,hj,lt,pi,pj⟩ := brd.full _ rr
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
      let i := r*n+a
      let j := r*n+b
      let mask := rowAt n (2^n-1) m r
      let allow := ((List.range n).filter mask.testBit).map (fun z => r*n+z)
      have aa := hm r a rlt (List.mem_range.mp ha) pi
      have bb := hm r b rlt (List.mem_range.mp hb) pj
      have ai : i ∈ allow := List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ha,aa⟩,rfl⟩
      have aj : j ∈ allow := List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨hb,bb⟩,rfl⟩
      have ok : (mask &&& (mask-1) != 0 && capacity n (2^n-1) (rowAt n (2^n-1) m)) = true := by
        rw [Bool.and_eq_true]
        exact ⟨twoBits (by omega : a < b) aa bb,cap_of_board h full hm⟩
      have pm := mark_ok brd pi hl hm
      have pn := mark_ok brd pj (l:=i::l) (by unfold Inside at *; grind) pm
      have done' : ∀ u < n, u ∈ rs.erase r ∨ Rich (· ∈ i::j::l) (oneRow n u) := by
        intro u hu
        by_cases e : u = r
        · subst u
          refine Or.inr ⟨i,?_,j,?_,lt,by simp,by simp⟩
          · exact List.mem_map.mpr ⟨a,ha,rfl⟩
          · exact List.mem_map.mpr ⟨b,hb,rfl⟩
        · rcases done u hu with rem | ⟨k,hk,v,hv,klt,pk,pv⟩
          · exact Or.inl ((List.mem_erase_of_ne e).mpr rem)
          · exact Or.inr ⟨k,hk,v,hv,klt,by simp [pk],by simp [pv]⟩
      have er : (rs.erase r).length = d := by
        rw [List.length_erase_of_mem hr,show rs.length = d+1 from hlen]
        omega
      obtain ⟨w,hw,pw,rw⟩ := ih (rs:=rs.erase r)
        (fun k hk => rs_le k (List.mem_of_mem_erase hk)) er
        (l:=i::j::l) (by unfold Inside at *; grind) pn done'
      refine ⟨w,?_,pw,rw⟩
      rw [recFast]
      change w ∈ (if (mask &&& (mask-1) != 0 && capacity n (2^n-1) (rowAt n (2^n-1) m)) then
          pBranches l.isEmpty allow (fun k =>
            pBranches l.isEmpty (allow.filter (fun v => k < v)) fun v =>
              recFast n (2^n-1) (cardTable n) (packedLines n) (k::v::l)
                (mark (packedLines n) v (k::l) (mark (packedLines n) k l m)) d (rs.erase r))
        else [])
      rw [if_pos ok, pBranches_eq]
      refine List.mem_flatMap.mpr ⟨i,ai,?_⟩
      rw [pBranches_eq]
      exact List.mem_flatMap.mpr ⟨j,List.mem_filter.mpr ⟨aj,decide_eq_true lt⟩,hw⟩

theorem masks_complete {n : Nat} {S : List Point} (h : Legal n S) {x : Nat}
    (full : (slice X S x).length = 2*n) :
    ∃ m ∈ masks n, Realizes n S x m := by
  have init : Retains (occ n S x) (2^(n*n)-1) := by
    intro i hi
    simpa only [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] using hi.1
  obtain ⟨b,hb,pb,rb⟩ := rec_complete h full n (rs:=List.range n)
    (fun _ h => List.mem_range.mp h) (List.length_range) (l:=[]) (by simp [Inside])
    (packs_ok init) (fun _ hy => Or.inl (List.mem_range.mpr hy))
  exact ⟨encode b,List.mem_map.mpr ⟨b,hb,rfl⟩,exact_of_two h full pb rb⟩

end FullPlanes
