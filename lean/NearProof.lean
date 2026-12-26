import NearMasks
import NearCap
import NearRows
import Reflections
import Columns

open NoThreeInCube
namespace FullPlanes
namespace Near

private def Visible (P : Nat → Prop) (m : Mask) := ∀ y z : Nat, y < 12 → z < 12 →
    P (y*12+z) → (row m y).testBit z = true

private theorem row_bit (m : Mask) (y z : Nat) (hz : z < 12) :
    (row m y).testBit z =
      (if y < 4 then m.a else if y < 8 then m.b else m.c).toNat.testBit (12*(y%4)+z) := by
  have low : ((4095:UInt64).toNat).testBit z = true := by
    change (2^12-1:Nat).testBit z = true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hz
  unfold row
  rw [UInt64.toNat_and, Nat.testBit_and, low, Bool.and_true, UInt64.toNat_shiftRight,
    Nat.testBit_shiftRight, Nat.toUInt64_eq, UInt64.toNat_ofNat']
  rw [show (12*(y%4)) % 2^64 % 64 = 12*(y%4) by omega]

private theorem pack_ok {P : Nat → Prop} {b : Nat} (h : Retains P b) :
    Visible P (pack b) := by
  intro y z hy hz hp
  have hb := h _ hp
  rw [row_bit _ _ _ hz]
  split
  · simp only [pack,Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.testBit_mod_two_pow,
        Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
    rw [show 12*(y%4)+z=y*12+z by omega]
    exact ⟨by omega, hb, by omega⟩
  · split
    · simp only [pack,Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.testBit_mod_two_pow,
         Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq,
         Nat.testBit_shiftRight]
      rw [show 48+(12*(y%4)+z)=y*12+z by omega]
      exact ⟨by omega, hb, by omega⟩
    · simp only [pack,Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.testBit_mod_two_pow,
         Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_shiftRight]
      rw [show 96+(12*(y%4)+z)=y*12+z by omega]
      exact ⟨by omega, hb⟩

private theorem sweep_ok {P : Nat → Prop} {t : Array Mask} (ht : ∀ j, P j →
    Visible P (t[j]?.getD ⟨0,0,0⟩)) {l : List Nat} (hl : Inside P l)
    {m : Mask} (hm : Visible P m) : Visible P (sweep64 t m.a m.b m.c l) := by
  induction l generalizing m with
  | nil => exact hm
  | cons j l ih =>
    let p := t[j]?.getD ⟨0,0,0⟩
    refine ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))
      (m:=⟨m.a &&& p.a,m.b &&& p.b,m.c &&& p.c⟩) ?_
    intro y z hy hz hp
    have a := hm y z hy hz hp
    have b := ht j (hl j (by simp)) y z hy hz hp
    change (row p y).testBit z = true at b
    rw [row_bit _ _ _ hz] at a b ⊢
    by_cases s : y < 4 <;> by_cases t : y < 8 <;>
      simp only [s,t,if_true,if_false,UInt64.toNat_and,Nat.testBit_and,Bool.and_eq_true] at a b ⊢ <;>
      exact ⟨a,b⟩

private theorem good {n : Nat} {S : List Point} (h : Legal n S) {x : Nat} :
    ∀ i j k, occ n S x i → occ n S x j → occ n S x k → safe n i j k = true := by
  intro i j k hi hj hk
  apply Classical.byContradiction
  intro hf
  simp [safe] at hf
  apply h.nt _ hi.2 _ hj.2 _ hk.2 (fun e => ?_) (fun e => ?_) (fun e => ?_)
  · simp only [Collinear,cell]
    obtain ⟨_, e⟩ := hf
    have hh := congrArg (fun m : Nat => (m : Int)) e
    simp only [Int.natCast_add,Int.natCast_mul] at hh
    grind
  all_goals have := cell_eq e; grind

private theorem mark_ok {S : List Point} (h : Legal 12 S) {x i : Nat}
    (hi : occ 12 S x i) {l : List Nat} (hl : Inside (occ 12 S x) l)
    {m : Mask} (hm : Visible (occ 12 S x) m) :
    Visible (occ 12 S x) (mark64 (table ()) i l m) := by
  apply sweep_ok _ hl hm
  intro j hj
  simp only [table, lines, tab, Array.getElem?_map, List.getElem?_toArray,
    List.getElem?_map, List.getElem?_range hi.1, List.getElem?_range hj.1,
    Option.map_some, Option.getD_some]
  apply pack_ok
  intro k hk
  simp [encode_bit, hk.1, good h i j k hi hj hk]

private theorem row_lt (m : Mask) (y : Nat) : row m y < 4096 := by
  unfold row
  simp only [UInt64.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

private theorem pair_ok {a b v : Nat} (hv : v < 4096) (ha : a ∈ List.range 12)
    (hb : b ∈ List.range 12) (lt : a < b) (aa : v.testBit a = true) (bb : v.testBit b = true) :
    (a,b) ∈ ((pairs ())[v]?.getD []) := by
  simp only [pairs, List.getElem?_toArray, List.getElem?_map, List.getElem?_range hv,
    Option.map_some, Option.getD_some, pairList]
  refine List.mem_flatMap.mpr ⟨a,List.mem_filter.mpr ⟨ha,aa⟩,?_⟩
  exact List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hb,bb⟩,decide_eq_true lt⟩,rfl⟩

private def lineRow (r : Nat) := (List.range 12).map (fun t => r*12+t)

private theorem rec_complete {S : List Point} (h : Legal 12 S) {x : Nat}
    (cnt : (slice X S x).length = 23) (d : Nat) {rs : List Nat}
    (rs_le : ∀ y ∈ rs, y < 12) (hlen : rs.length = d)
    (richRows : ∀ y ∈ rs, Rich (occ 12 S x) (lineRow y))
    {l : List Nat} (hl : Inside (occ 12 S x) l)
    {m : Mask} (hm : Visible (occ 12 S x) m) :
    ∃ b ∈ run (cardTable ()) (pairs ()) (table ()) l m d rs,
      Inside (occ 12 S x) b ∧ (∀ i ∈ l, i ∈ b) ∧ ∀ r ∈ rs, Rich (· ∈ b) (lineRow r) := by
  induction d generalizing rs l m with
  | zero =>
    refine ⟨l,by simp [run],hl,fun _ hi => hi,?_⟩
    simp [List.length_eq_zero_iff.mp hlen]
  | succ d ih =>
    cases rs with
    | nil => simp at hlen
    | cons y ys =>
      let rs := y::ys
      let g := pick (cardTable ()) m y 12 rs
      let r := if g ∈ rs then g else y
      have hr : r ∈ rs := by
        unfold r
        split
        · assumption
        · exact List.mem_cons_self
      have rlt := rs_le r hr
      obtain ⟨i,hi,j,hj,lt,pi,pj⟩ := richRows r hr
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
      let i := r*12+a
      let j := r*12+b
      let v := row m r
      have aa := hm r a rlt (List.mem_range.mp ha) pi
      have bb := hm r b rlt (List.mem_range.mp hb) pj
      have ab : a < b := by omega
      have ok : (v &&& (v-1) != 0 && capacity23 m) = true := by
        rw [Bool.and_eq_true]
        exact ⟨twoBits ab aa bb,capacity23_ok h cnt hm⟩
      have pm := mark_ok h pi hl hm
      have pil : Inside (occ 12 S x) (i::l) := by
        intro k hk
        rcases List.mem_cons.mp hk with e | hk
        · subst k; exact pi
        · exact hl k hk
      have pn := mark_ok h pj pil pm
      have pijl : Inside (occ 12 S x) (i::j::l) := by
        intro k hk
        rcases List.mem_cons.mp hk with e | hk
        · subst k; exact pi
        rcases List.mem_cons.mp hk with e | hk
        · subst k; exact pj
        · exact hl k hk
      have er : (rs.erase r).length = d := by
        rw [List.length_erase_of_mem hr,show rs.length = d+1 from hlen]
        omega
      obtain ⟨w,hw,pw,sub,rw⟩ := ih (rs:=rs.erase r)
        (fun k hk => rs_le k (List.mem_of_mem_erase hk)) er
        (fun k hk => richRows k (List.mem_of_mem_erase hk)) pijl pn
      refine ⟨w,?_,pw,fun k hk => sub k (by simp [hk]),?_⟩
      · dsimp only [v,r,g,rs] at ok
        simp only [run, if_pos ok]
        exact List.mem_flatMap.mpr ⟨(a,b),pair_ok (row_lt m r) ha hb ab aa bb,hw⟩
      · intro k hk
        by_cases e : k = r
        · subst k
          refine ⟨i,?_,j,?_,lt,sub i (by simp),sub j (by simp)⟩
          · exact List.mem_map.mpr ⟨a,ha,rfl⟩
          · exact List.mem_map.mpr ⟨b,hb,rfl⟩
        · exact rw k ((List.mem_erase_of_ne e).mpr hk)

private theorem valid_mem {y : Nat} : y ∈ validRows ↔ y < 12 := by
  simp [validRows]
  omega

private theorem normal {S : List Point} (h : Legal 12 S) {x : Nat}
    (cnt : (slice X S x).length = 23) {y z : Nat} (hy : y < 12) (hz : z < 12)
    (single : ∀ w < 12, occ 12 S x (y*12+w) → w = z) :
    ∃ l ∈ job y z, Inside (occ 12 S x) l ∧ Realizes 12 S x (encode l) := by
  obtain ⟨u,v,hu,hv,pt,single',richRows⟩ := near_shape h cnt
  have eq : y = u := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨i,hi,j,hj,lt,pi,pj⟩ := richRows y hy ne
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hj
    have := single a (List.mem_range.mp ha) pi
    have := single b (List.mem_range.mp hb) pj
    omega
  subst u
  have e := single v hv pt
  subst v
  have nd : validRows.Nodup := by decide
  have init : Inside (occ 12 S x) [y*12+z] := by
    intro i hi
    rw [List.mem_singleton.mp hi]
    exact pt
  have visible : Visible (occ 12 S x) (first y z) := by
    apply pack_ok
    intro k hk
    apply (encode_bit _ _).mpr
    have hk' : k < 144 := hk.1
    refine List.mem_filter.mpr ⟨List.mem_range.mpr hk',?_⟩
    by_cases eq : k/12 = y
    · have q : y*12+k%12 = k := by omega
      have r := single (k%12) (by omega) (by rw [q]; exact hk)
      simp [r]
    · simp [eq]
  have len : (validRows.erase y).length = 11 := by
    rw [List.length_erase_of_mem (valid_mem.mpr hy)]; rfl
  have all := fun r (hr : r ∈ validRows.erase y) =>
      valid_mem.mp (List.mem_of_mem_erase hr)
  obtain ⟨b,hb,pb,sb,rb⟩ := rec_complete h cnt 11 all len
    (fun r hr => richRows r (all r hr) (by intro fe; subst r; exact nd.not_mem_erase hr))
    init visible
  refine ⟨b,hb,pb,near_exact h cnt hy hz single ?_ ?_ ?_⟩
  · exact (encode_bit _ _).mpr (sb _ (by simp))
  · exact fun i hi => pb i ((encode_bit _ _).mp hi)
  · intro r hr ne
    obtain ⟨i,hi,j,hj,lt,bi,bj⟩ := rb r ((List.mem_erase_of_ne ne).mpr (valid_mem.mpr hr))
    exact ⟨i,hi,j,hj,lt,(encode_bit _ _).mpr bi,(encode_bit _ _).mpr bj⟩

private theorem flip_lt (b : Bool) {y : Nat} (hy : y < 12) : flip b y < 12 := by
  cases b <;> simp [flip] <;> omega

private theorem flip_twice (b : Bool) {y : Nat} (hy : y < 12) : flip b (flip b y) = y := by
  cases b <;> simp [flip] <;> omega

private theorem flip_six {y : Nat} (hy : y < 12) : flip (decide (y ≥ 6)) y < 6 := by
  simp only [flip, decide_eq_true_eq]
  split <;> omega

private theorem at_cell {S : List Point} {x y z : Nat} (hy : y < 12) (hz : z < 12) :
    occ 12 S x (y*12+z) ↔ ((x:Int),(y:Int),(z:Int)) ∈ S := by
  simp only [occ,cell,show (y*12+z)/12=y by omega,show (y*12+z)%12=z by omega,
    show y*12+z<12*12 by omega,true_and]

private theorem reflected {S : List Point} (ry rz : Bool) {x y z : Nat}
    (hy : y < 12) (hz : z < 12) :
    ((x:Int),(flip ry y:Int),(flip rz z:Int)) ∈ S.map (reflectYZ ry rz) ↔
      ((x:Int),(y:Int),(z:Int)) ∈ S := by
  rw [←mem_reflectYZ S ry rz (x:Int) (y:Int) (z:Int)]
  have eq : ((x:Int),(flip ry y:Int),(flip rz z:Int)) =
      reflectYZ ry rz ((x:Int),(y:Int),(z:Int)) := by
    cases ry <;> cases rz <;> simp [flip,reflectYZ] <;> omega
  rw [eq]

private theorem image_bit (ry rz : Bool) {l : List Nat} (hlt : ∀ i ∈ l, i < 144)
    {y z : Nat} (hy : y < 12) (hz : z < 12) :
    (image ry rz l).testBit (y*12+z) = true ↔
      (encode l).testBit (flip ry y*12+flip rz z) = true := by
  rw [image,encode_bit,encode_bit,List.mem_map]
  constructor
  · rintro ⟨i,hi,he⟩
    have ib := hlt i hi
    have eq : flip ry y * 12 + flip rz z = i := by
      have lt : flip rz (i%12) < 12 := flip_lt rz (by omega)
      have fy : flip ry (i/12) = y := by omega
      have fz : flip rz (i%12) = z := by omega
      rw [←fy,←fz,flip_twice ry (by omega),flip_twice rz (by omega)]
      omega
    rw [eq]
    exact hi
  · intro hi
    refine ⟨_,hi,?_⟩
    have lt := flip_lt rz hz
    rw [show (flip ry y * 12 + flip rz z)/12 = flip ry y by omega,
      show (flip ry y * 12 + flip rz z)%12 = flip rz z by omega,
      flip_twice ry hy,flip_twice rz hz]

private theorem contains_image {y z : Nat} (hy : y < 6) (hz : z < 6)
    {l : List Nat} (hl : l ∈ job y z) (ry rz : Bool) :
    image ry rz l ∈ nearMasks () := by
  let q := y*6+z
  have qv : q ∈ List.range 36 := List.mem_range.mpr (by unfold q; omega)
  have a : q/6 = y := by unfold q; omega
  have b : q%6 = z := by unfold q; omega
  refine List.mem_flatten.mpr ⟨entry q,?_,?_⟩
  · simp only [start,List.map_map]
    exact List.mem_map.mpr ⟨q,List.mem_reverse.mpr qv,rfl⟩
  · rw [entry,a,b]
    refine List.mem_flatMap.mpr ⟨l,hl,?_⟩
    cases ry <;> cases rz <;> simp [images]

theorem complete {S : List Point} (h : Legal 12 S) {x : Nat}
    (count : (slice X S x).length = 23) :
    ∃ m ∈ nearMasks (), Realizes 12 S x m := by
  obtain ⟨y,z,hy,hz,_,single,_⟩ := near_shape h count
  let ry := decide (y ≥ 6)
  let rz := decide (z ≥ 6)
  let T := S.map (reflectYZ ry rz)
  have ht := legal_reflectYZ h ry rz
  have ct : (slice X T x).length = 23 := (length_reflectYZ S ry rz x).trans count
  have sy : ∀ w < 12, occ 12 T x (flip ry y*12+w) → w = flip rz z := by
    intro w hw ow
    have ow' := (at_cell (flip_lt ry hy) hw).mp ow
    have fw := flip_lt rz hw
    have pw : occ 12 S x (y*12+flip rz w) := by
      rw [at_cell hy fw,←reflected ry rz hy fw,flip_twice rz hw]
      exact ow'
    rw [←single _ fw pw,flip_twice rz hw]
  obtain ⟨l,hl,inside,real⟩ := normal ht ct (flip_lt ry hy) (flip_lt rz hz) sy
  refine ⟨_,contains_image (flip_six hy) (flip_six hz) hl ry rz,?_⟩
  intro r w hr hw
  rw [image_bit ry rz (fun i hi => (inside i hi).1) hr hw,
    real _ _ (flip_lt ry hr) (flip_lt rz hw),reflected ry rz hr hw]

end Near

/-- Every legal 23-point layer of a side-12 cube occurs in the computed catalog. -/
theorem near_complete {S : List Point} (h : Legal 12 S) {x : Nat}
    (count : (slice X S x).length = 23) :
    ∃ m ∈ nearMasks (), Realizes 12 S x m := Near.complete h count

end FullPlanes
