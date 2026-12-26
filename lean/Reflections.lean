import Geo

open NoThreeInCube
namespace FullPlanes

def reflectYZ (ry rz : Bool) (p : Point) : Point :=
  (p.1, if ry then 11-p.2.1 else p.2.1, if rz then 11-p.2.2 else p.2.2)

private theorem reflectYZ_inj {ry rz : Bool} {p q : Point}
    (e : reflectYZ ry rz p = reflectYZ ry rz q) : p = q := by
  simp only [reflectYZ,Prod.mk.injEq] at e
  apply Prod.ext e.1
  apply Prod.ext
  · have := e.2.1
    cases ry <;> simp at this <;> omega
  · have := e.2.2
    cases rz <;> simp at this <;> omega

theorem mem_reflectYZ (S : List Point) (ry rz : Bool) (x y z : Int) :
    reflectYZ ry rz (x,y,z) ∈ S.map (reflectYZ ry rz) ↔ (x,y,z) ∈ S := by
  constructor
  · intro hm
    obtain ⟨p,hp,e⟩ := List.mem_map.mp hm
    exact reflectYZ_inj e ▸ hp
  · exact fun hm => List.mem_map.mpr ⟨(x,y,z),hm,rfl⟩

theorem length_reflectYZ (S : List Point) (ry rz : Bool) (x : Nat) :
    (slice X (S.map (reflectYZ ry rz)) x).length = (slice X S x).length := by
  rw [slice, List.filter_map, List.length_map]
  rfl

theorem legal_reflectYZ {S : List Point} (h : Legal 12 S) (ry rz : Bool) :
    Legal 12 (S.map (reflectYZ ry rz)) := by
  constructor
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ h.nd
    intro a b ne e
    exact ne (reflectYZ_inj e)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have g := h.grid q hq
    refine ⟨g.1,?_,?_⟩
    · have gy := g.2.1
      cases ry <;> simp [reflectYZ] <;> omega
    · have gz := g.2.2
      cases rz <;> simp [reflectYZ] <;> omega
  · intro a ha b hb c hc
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    intro pq qr pr col
    apply h.nt p hp q hq r hr (fun e => pq (congrArg (reflectYZ ry rz) e))
      (fun e => qr (congrArg (reflectYZ ry rz) e)) (fun e => pr (congrArg (reflectYZ ry rz) e))
    have flip (u v : Int) : 11-u-(11-v) = -(u-v) := by omega
    cases ry <;> cases rz <;>
      simpa only [Collinear, reflectYZ, if_true, if_false, Bool.false_eq_true,
        flip, Int.neg_mul, Int.mul_neg, Int.neg_inj] using col

end FullPlanes
