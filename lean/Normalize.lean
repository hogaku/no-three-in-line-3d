import Geo

open NoThreeInCube
namespace FullPlanes

/-- A full slice on the near side at a maximum of the distance to the
    nearest boundary, over all full slices perpendicular to this axis. -/
def Central (f : Point → Int) (S : List Point) (x : Nat) : Prop :=
  (slice f S x).length = 24 ∧
    ∀ j < 12, (slice f S j).length = 24 → min j (11 - j) ≤ x

private theorem carry {S : List Point} {x : Nat} {f g : Point → Int}
    {r : Point → Point} (e : g ∘ r = f) (h : Central f S x) :
    Central g (S.map r) x := by
  have same (i : Nat) : (slice g (S.map r) i).length = (slice f S i).length := by
    rw [slice, List.filter_map, List.length_map]
    subst f
    rfl
  exact ⟨(same x).trans h.1, fun j hj full => h.2 j hj ((same j).symm.trans full)⟩

theorem central_swapXY {S : List Point} {y : Nat} (h : Central Y S y) :
    Central X (S.map swapXY) y := carry rfl h

theorem central_zxy {S : List Point} {z : Nat} (h : Central Z S z) :
    Central X (S.map zxy) z := carry rfl h

private def reflectX (p : Point) : Point := (11-p.1,p.2.1,p.2.2)

private theorem legal_reflectX {S : List Point} (h : Legal 12 S) :
    Legal 12 (S.map reflectX) := by
  constructor
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ h.nd
    intro a b ne e
    apply ne
    simp only [reflectX,Prod.mk.injEq] at e
    exact Prod.ext (by omega) (Prod.ext e.2.1 e.2.2)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have g := h.grid q hq
    refine ⟨?_,g.2⟩
    have gx := g.1
    simp only [reflectX]
    omega
  · intro a ha b hb c hc
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    intro pq qr pr col
    apply h.nt p hp q hq r hr (fun e => pq (congrArg reflectX e))
      (fun e => qr (congrArg reflectX e)) (fun e => pr (congrArg reflectX e))
    have flip (u v : Int) : 11-u-(11-v) = -(u-v) := by omega
    simpa only [Collinear, reflectX, flip, Int.neg_mul, Int.mul_neg, Int.neg_inj] using col

private theorem reflect_length (S : List Point) (i : Nat) (hi : i < 12) :
    (slice X (S.map reflectX) i).length = (slice X S (11-i)).length := by
  rw [slice, List.filter_map, List.length_map, slice]
  congr 1
  apply List.filter_congr
  intro p _
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply, X, reflectX, beq_iff_eq]
  omega

private theorem maximize (k : Nat) (P : Nat → Prop) (f : Nat → Nat)
    (someP : ∃ j < k, P j) :
    ∃ i < k, P i ∧ ∀ j < k, P j → f j ≤ f i := by
  induction k with
  | zero => obtain ⟨j,lt,_⟩ := someP; omega
  | succ k ih =>
    by_cases small : ∃ j < k, P j
    · obtain ⟨i,hi,pi,best⟩ := ih small
      by_cases last : P k ∧ f i < f k
      · refine ⟨k, by omega, last.1, ?_⟩
        intro j hj pj
        by_cases e : j = k
        · subst j; exact Nat.le_refl _
        · have := best j (by omega) pj
          omega
      · refine ⟨i, by omega, pi, ?_⟩
        intro j hj pj
        by_cases e : j = k
        · subst j; exact Nat.le_of_not_lt (fun lt => last ⟨pj,lt⟩)
        · exact best j (by omega) pj
    · have atEnd : ∀ j < k+1, P j → j = k := by
        intro j hj pj
        by_cases e : j = k
        · exact e
        exact False.elim (small ⟨j,by omega,pj⟩)
      obtain ⟨i,hi,pi⟩ := someP
      refine ⟨i,hi,pi,?_⟩
      intro j hj pj
      rw [atEnd j hj pj, atEnd i hi pi]
      exact Nat.le_refl _

private theorem full_exists {S : List Point} (h : Legal 12 S) (big : S.length > 276) :
    ∃ j < 12, (slice X S j).length = 24 := by
  apply Classical.byContradiction
  intro none
  have cap : ∀ i ∈ List.range 12, (slice X S i).length ≤ 23 := by
    intro i hi
    have := (layer h i).1
    have ne : (slice X S i).length ≠ 24 := fun e => none ⟨i,List.mem_range.mp hi,e⟩
    omega
  have b := (bound_sum _ _ _ cap).1
  rw [split X S 12 (fun p hp => (h.grid p hp).1), List.length_range] at b
  omega

/-- Choose the most central full X layer, reflecting X only if necessary.
    This operation leaves all Y and Z slice cardinalities unchanged. -/
private theorem orient {S : List Point} (h : Legal 12 S) (big : S.length > 276) :
    ∃ (T : List Point) (x : Nat), Legal 12 T ∧ T.length > 276 ∧ x < 6 ∧
      Central X T x ∧
      (∀ y, Central Y S y → Central Y T y) ∧
      (∀ z, Central Z S z → Central Z T z) := by
  obtain ⟨i,hi,full,best⟩ := maximize 12 (fun i => (slice X S i).length = 24)
    (fun i => min i (11-i)) (full_exists h big)
  by_cases near : i < 6
  · refine ⟨S,i,h,big,near,⟨full,?_⟩,fun _ c => c,fun _ c => c⟩
    intro j hj fj
    exact Nat.le_trans (best j hj fj) (Nat.min_le_left _ _)
  · refine ⟨S.map reflectX,11-i,legal_reflectX h,by simpa using big,by omega,
      ⟨?_,?_⟩,fun _ c => carry rfl c,fun _ c => carry rfl c⟩
    · rw [reflect_length S _ (by omega), show 11-(11-i) = i by omega]
      exact full
    · intro j hj fj
      rw [reflect_length S j hj] at fj
      have := best (11-j) (by omega) fj
      omega

private def Arrangement (x y z : Nat) : Prop :=
  ∃ T : List Point, Legal 12 T ∧ T.length > 276 ∧
    Central X T x ∧ Central Y T y ∧ Central Z T z

private theorem Arrangement.swap {x y z : Nat} (a : Arrangement x y z) :
    Arrangement y x z := by
  obtain ⟨T,l,b,cx,cy,cz⟩ := a
  exact ⟨T.map swapXY,legal_swapXY l,by simpa using b,central_swapXY cy,carry rfl cx,carry rfl cz⟩

private theorem Arrangement.rot {x y z : Nat} (a : Arrangement x y z) :
    Arrangement z x y := by
  obtain ⟨T,l,b,cx,cy,cz⟩ := a
  exact ⟨T.map zxy,legal_zxy l,by simpa using b,central_zxy cz,carry rfl cx,carry rfl cy⟩

private theorem sorted_arrangement {x y z : Nat} (a : Arrangement x y z)
    (hx : x < 6) (hy : y < 6) (hz : z < 6) :
    ∃ i j k, i ≤ j ∧ j ≤ k ∧ k < 6 ∧ Arrangement i j k := by
  rcases Nat.le_total x y with xy | yx
  · rcases Nat.le_total y z with yz | zy
    · exact ⟨x,y,z,xy,yz,hz,a⟩
    rcases Nat.le_total x z with xz | zx
    · exact ⟨x,z,y,xz,zy,hy,a.rot.swap⟩
    · exact ⟨z,x,y,zx,xy,hy,a.rot⟩
  · rcases Nat.le_total x z with xz | zx
    · exact ⟨y,x,z,yx,xz,hz,a.swap⟩
    rcases Nat.le_total y z with yz | zy
    · exact ⟨y,z,x,yz,zx,hx,a.rot.rot⟩
    · exact ⟨z,y,x,zy,yx,hx,a.swap.rot⟩

/-- Any putative counterexample above 276 can be normalized by a signed
    permutation of the axes so the central full layers are ordered. -/
theorem normalized {S : List Point} (h : Legal 12 S) (big : S.length > 276) :
    ∃ (T : List Point) (x y z : Nat), Legal 12 T ∧ T.length > 276 ∧
      x ≤ y ∧ y ≤ z ∧ z < 6 ∧ Central X T x ∧ Central Y T y ∧ Central Z T z := by
  obtain ⟨U,x,lu,bu,hx,cx,_,_⟩ := orient h big
  obtain ⟨V,z,lv,bv,hz,cz,vy,_⟩ := orient (legal_zxy lu) (by simpa using bu)
  have vx : Central Y V x := vy x (carry rfl cx)
  obtain ⟨W,y,lw,bw,hy,cy,wy,wz⟩ := orient (legal_zxy lv) (by simpa using bv)
  have arr : Arrangement y z x := ⟨W,lw,bw,cy,wy z (carry rfl cz),wz x (carry rfl vx)⟩
  obtain ⟨i,j,k,ij,jk,lt,T,ltT,bt,ci,cj,ck⟩ := sorted_arrangement arr hy hz hx
  exact ⟨T,i,j,k,ltT,bt,ij,jk,lt,ci,cj,ck⟩

end FullPlanes
