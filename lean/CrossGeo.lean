import CrossCodes
import Normalize

open NoThreeInCube
namespace FullPlanes.Cross

/-- Three actual sections of a single configuration. The Y and Z sections
    use the same axis order as the corresponding plane catalogs. -/
structure Anchors (S : List Point) (x y z a b c : Nat) : Prop where
  hx : x < 12
  hy : y < 12
  hz : z < 12
  A : Realizes 12 S x a
  B : Realizes 12 (S.map swapXY) y b
  C : Realizes 12 (S.map zxy) z c

namespace Anchors
variable {S : List Point} {x y z a b c : Nat}

private theorem rs_at {m i : Nat} (hi : i < 12) :
    (face m).rs.getD i 0 = sig m false i := by
  simp [face,sigs,Array.getD,hi]

private theorem cs_at {m i : Nat} (hi : i < 12) :
    (face m).cs.getD i 0 = sig m true i := by
  simp [face,sigs,Array.getD,hi]

private theorem xy (hx : x < 12) (hy : y < 12)
    (ha : Realizes 12 S x a) (hb : Realizes 12 (S.map swapXY) y b) :
    sig a false y = sig b false x := by
  unfold sig rowCode
  apply congrArg rank
  apply congrArg encode
  apply List.filter_congr
  intro i hi
  have il := List.mem_range.mp hi
  apply Bool.eq_iff_iff.mpr
  change a.testBit (y*12+i) = true ↔ b.testBit (x*12+i) = true
  rw [ha _ _ hy il, hb _ _ hx il, mem_swapXY]

private theorem xz (hx : x < 12) (hz : z < 12)
    (ha : Realizes 12 S x a) (hc : Realizes 12 (S.map zxy) z c) :
    sig a true z = sig c false x := by
  unfold sig rowCode
  apply congrArg rank
  apply congrArg encode
  apply List.filter_congr
  intro i hi
  have il := List.mem_range.mp hi
  apply Bool.eq_iff_iff.mpr
  change a.testBit (i*12+z) = true ↔ c.testBit (x*12+i) = true
  rw [ha _ _ il hz, hc _ _ hx il, mem_zxy]

private theorem yz (hy : y < 12) (hz : z < 12)
    (hb : Realizes 12 (S.map swapXY) y b) (hc : Realizes 12 (S.map zxy) z c) :
    sig b true z = sig c true y := by
  unfold sig rowCode
  apply congrArg rank
  apply congrArg encode
  apply List.filter_congr
  intro i hi
  have il := List.mem_range.mp hi
  apply Bool.eq_iff_iff.mpr
  change b.testBit (i*12+z) = true ↔ c.testBit (i*12+y) = true
  rw [hb _ _ il hz, hc _ _ il hy, mem_swapXY, mem_zxy]

theorem ab (g : Anchors S x y z a b c) :
    (face a).rs.getD y 0 = (face b).rs.getD x 0 := by
  rw [rs_at g.hy,rs_at g.hx,xy g.hx g.hy g.A g.B]

theorem ac (g : Anchors S x y z a b c) :
    (face a).cs.getD z 0 = (face c).rs.getD x 0 := by
  rw [cs_at g.hz,rs_at g.hx,xz g.hx g.hz g.A g.C]

theorem bc (g : Anchors S x y z a b c) :
    (face b).cs.getD z 0 = (face c).cs.getD y 0 := by
  rw [cs_at g.hz,cs_at g.hy,yz g.hy g.hz g.B g.C]

theorem xlines (g : Anchors S x y z a b c) {i m : Nat} (hi : i < 12)
    (hm : Realizes 12 S i m) :
    (face b).rs.getD i 0 = sig m false y ∧ (face c).rs.getD i 0 = sig m true z := by
  rw [rs_at hi,rs_at hi]
  exact ⟨(xy hi g.hy hm g.B).symm,(xz hi g.hz hm g.C).symm⟩

theorem ylines (g : Anchors S x y z a b c) {i m : Nat} (hi : i < 12)
    (hm : Realizes 12 (S.map swapXY) i m) :
    (face a).rs.getD i 0 = sig m false x ∧ (face c).cs.getD i 0 = sig m true z := by
  rw [rs_at hi,cs_at hi]
  exact ⟨xy g.hx hi g.A hm,(yz hi g.hz hm g.C).symm⟩

theorem zlines (g : Anchors S x y z a b c) {i m : Nat} (hi : i < 12)
    (hm : Realizes 12 (S.map zxy) i m) :
    (face a).cs.getD i 0 = sig m false x ∧ (face b).cs.getD i 0 = sig m true y := by
  rw [cs_at hi,cs_at hi]
  exact ⟨xz g.hx hi g.A hm,yz g.hy hi g.B hm⟩

private theorem occupied {m h i : Nat} (r : Realizes 12 S h m) (hi : i ∈ (face m).ids) :
    i < 144 ∧ ((h : Int), ((i/12 : Nat) : Int), ((i%12 : Nat) : Int)) ∈ S := by
  obtain ⟨ri,bit⟩ := List.mem_filter.mp hi
  have lt := List.mem_range.mp ri
  refine ⟨lt,(r (i/12) (i%12) (by omega) (by omega)).mp ?_⟩
  rwa [show i/12*12+i%12 = i by omega]

private theorem flat0 {h i : Nat} (hi : i < 144) :
    unId (h*144+i) = ((h : Int), ((i/12 : Nat) : Int), ((i%12 : Nat) : Int)) := by
  simp only [unId, Prod.mk.injEq, Int.ofNat_inj]
  omega

private theorem flat1 {h i : Nat} (hh : h < 12) :
    unId (i/12*144+h*12+i%12) = (((i/12 : Nat) : Int), (h : Int), ((i%12 : Nat) : Int)) := by
  simp only [unId, Prod.mk.injEq, Int.ofNat_inj]
  omega

private theorem flat2 {h i : Nat} (hh : h < 12) :
    unId (i*12+h) = (((i/12 : Nat) : Int), ((i%12 : Nat) : Int), (h : Int)) := by
  simp only [unId, Prod.mk.injEq, Int.ofNat_inj]
  omega

private theorem unpackId {a b c : Nat} (hb : b < 12) (hc : c < 12) :
    unId (a*144+b*12+c) = ((a : Int), (b : Int), (c : Int)) := by
  simp only [unId, Prod.mk.injEq, Int.ofNat_inj]
  omega

private theorem flat1T {h i : Nat} (hh : h < 12) (hi : i < 144) :
    unId (i%12*144+h*12+i/12) = (((i%12 : Nat) : Int), (h : Int), ((i/12 : Nat) : Int)) :=
  unpackId hh (by omega)

private theorem flat2T {h i : Nat} (hh : h < 12) (hi : i < 144) :
    unId (i%12*144+i/12*12+h) = (((i%12 : Nat) : Int), ((i/12 : Nat) : Int), (h : Int)) :=
  unpackId (by omega) hh

theorem xa (g : Anchors S x y z a b c) : ∀ i ∈ fix0 x (face a), unId i ∈ S := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  obtain ⟨lt,mem⟩ := occupied g.A hi
  rw [flat0 lt]
  exact mem

theorem xb (g : Anchors S x y z a b c) : ∀ i ∈ fix1 y (face b), unId i ∈ S := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  rw [flat1 g.hy]
  exact (mem_swapXY _ _ _ _).mp (occupied g.B hi).2

theorem xc (g : Anchors S x y z a b c) : ∀ i ∈ fix2 z (face c), unId i ∈ S := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  rw [flat2 g.hz]
  exact (mem_zxy _ _ _ _).mp (occupied g.C hi).2

theorem ya (g : Anchors S x y z a b c) :
    ∀ i ∈ fix1 x (face a), unId i ∈ S.map swapXY := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  rw [flat1 g.hx, mem_swapXY]
  exact (occupied g.A hi).2

theorem yb (g : Anchors S x y z a b c) :
    ∀ i ∈ fix0 y (face b), unId i ∈ S.map swapXY := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  obtain ⟨lt,mem⟩ := occupied g.B hi
  rw [flat0 lt]
  exact mem

theorem yc (g : Anchors S x y z a b c) :
    ∀ i ∈ fix2T z (face c), unId i ∈ S.map swapXY := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  obtain ⟨lt,mem⟩ := occupied g.C hi
  rw [flat2T g.hz lt, mem_swapXY]
  exact (mem_zxy _ _ _ _).mp mem

theorem za (g : Anchors S x y z a b c) : ∀ i ∈ fix1T x (face a), unId i ∈ S.map zxy := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  obtain ⟨lt,mem⟩ := occupied g.A hi
  rw [flat1T g.hx lt, mem_zxy]
  exact mem

theorem zb (g : Anchors S x y z a b c) : ∀ i ∈ fix2T y (face b), unId i ∈ S.map zxy := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  obtain ⟨lt,mem⟩ := occupied g.B hi
  rw [flat2T g.hy lt, mem_zxy]
  exact (mem_swapXY _ _ _ _).mp mem

theorem zc (g : Anchors S x y z a b c) : ∀ i ∈ fix0 z (face c), unId i ∈ S.map zxy := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
  obtain ⟨lt,mem⟩ := occupied g.C hi
  rw [flat0 lt]
  exact mem

end Anchors
end FullPlanes.Cross
