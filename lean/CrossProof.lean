import CrossGeo
import CrossQuota
import CrossBanProof

open NoThreeInCube
namespace FullPlanes.Cross

def CoversSize (n : Nat) (ms : List Nat) : Prop :=
  ∀ {T : List Point} {x : Nat}, Legal 12 T → (slice X T x).length = n →
    ∃ m ∈ ms, Realizes 12 T x m

def dbOf (ms ns : List Nat) := tables (ms.map face) (ns.map tiny)

private theorem inAny {α : Type} {xs : Array α} {x : α} (p : α → Bool)
    (hx : x ∈ xs) (good : p x = true) : xs.any p = true := by
  obtain ⟨i,hi,eq⟩ := Array.mem_iff_getElem.mp hx
  exact Array.any_eq_true.mpr ⟨i,hi,by rw [eq,good]⟩

private theorem inAll {α : Type} {xs : Array α} {x : α} {p : α → Bool}
    (all : xs.all p = true) (hx : x ∈ xs) : p x = true := by
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hx
  exact Array.all_eq_true.mp all i hi

section
variable {ms ns : List Nat} {S : List Point} {r c anchor : Nat} {v rs cs : Array Nat}

private theorem full_found {k j : Nat}
    (h : Legal 12 S) (cen : Central X S anchor)
    (hr : r ≤ c) (hc : c < 6)
    (comp : CoversSize 24 ms)
    (hv : Safe S v) (hj : j < 12)
    (hk : ∀ m, Realizes 12 S j m → k = key (sig m false r) (sig m true c))
    (eq : (slice X S j).length = 24) (ns : List Nat) :
    (j == anchor || (min j (11-j) ≤ anchor &&
     (bucket (lookup (dbOf ms ns) r c).full k).any (fun e => clear (part v j) e.bits))) = true := by
  obtain ⟨m,mm,real⟩ := comp h eq
  rw [hk m real]
  exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true (cen.2 j hj eq),inAny _ (full_mem hr hc mm ns) (clear_ok hv hj real)⟩))

private theorem near_found {k j : Nat}
    (h : Legal 12 S) (hr : r ≤ c) (hc : c < 6)
    (comp : CoversSize 23 ns) (hv : Safe S v) (hj : j < 12)
    (hk : ∀ m, Realizes 12 S j m → k = key (sig m false r) (sig m true c))
    (eq : (slice X S j).length = 23) (ms : List Nat) :
    (bucket (lookup (dbOf ms ns) r c).near k).any (fun m => clear (part v j) m) = true := by
  obtain ⟨m,mm,real⟩ := comp h eq
  rw [hk m real]
  exact inAny _ (near_mem hr hc mm ms) (clear_ok hv hj real)

theorem ruled_sound (comp : CoversSize 24 ms) (almost : CoversSize 23 ns)
    (h : Legal 12 S) (cen : Central X S anchor)
    (hr : r ≤ c) (hc : c < 6) (hv : Safe S v)
    (same : ∀ {j m : Nat}, j < 12 → Realizes 12 S j m →
      rs.getD j 0 = sig m false r ∧ cs.getD j 0 = sig m true c)
    (ok : ruled (lookup (dbOf ms ns) r c) v anchor rs cs = true) : S.length ≤ 276 := by
  refine ruled_bound h ?_ ok
  intro j hj
  have l : (slice X S j).length ≤ 24 := (layer h j).1
  have hk : ∀ m, Realizes 12 S j m →
      key (rs.getD j 0) (cs.getD j 0) = key (sig m false r) (sig m true c) := by
    intro m real
    rw [(same hj real).1,(same hj real).2]
  simp only [ask]
  split
  · exact l
  next bad =>
    have miss : (slice X S j).length ≠ 24 := fun e =>
      bad (full_found h cen hr hc comp hv hj hk e ns)
    by_cases eq : (slice X S j).length = 23
    · have yes := near_found h hr hc almost hv hj hk eq ms
      simp only [value,fits,Bool.false_eq_true,if_false,yes,if_true]
      exact Nat.le_of_eq eq
    · have lim : (slice X S j).length ≤ 22 := by omega
      simp only [value, Bool.false_eq_true, if_false]
      split <;> omega

end

variable {ms ns : List Nat} {S : List Point} {x y z a b c : Nat}

theorem extra_ok {a b c : List Nat} (h : Legal 12 S)
    (ha : ∀ i ∈ a, unId i ∈ S) (hb : ∀ i ∈ b, unId i ∈ S) (hc : ∀ i ∈ c, unId i ∈ S) :
    Safe S (extra a b c) :=
  block_ok h hc hb (block_ok h hc ha (block_ok h ha hb (blank_ok S)))

theorem eliminate_sound (comp : CoversSize 24 ms) (almost : CoversSize 23 ns)
    (h : Legal 12 S) (xy : x ≤ y) (yz : y ≤ z) (hz : z < 6)
    (cenX : Central X S x) (cenY : Central Y S y) (cenZ : Central Z S z)
    (g : Anchors S x y z a b c)
    (ok : eliminate (dbOf ms ns) x y z (face a) (face b) (face c)
      (block (fix1T x (face a)) (fix2T y (face b)) blank)
      (fix1T x (face a)) (fix2T y (face b)) = true) : S.length ≤ 276 := by
  have hab := block_ok (legal_zxy h) g.za g.zb (blank_ok _)
  have hit : clear (part (block (fix1T x (face a)) (fix2T y (face b)) blank) z)
      (face c).bits = true := clear_ok hab g.hz g.C
  simp only [eliminate,hit,Bool.not_true,Bool.false_eq_true,if_false,Bool.or_eq_true] at ok
  rcases ok with (oz|ox)|oy
  · have v := extra_ok (legal_zxy h) g.za g.zb g.zc
    have le := ruled_sound comp almost (legal_zxy h) (central_zxy cenZ)
      xy (by omega) v g.zlines oz
    simpa only [List.length_map] using le
  · exact ruled_sound comp almost h cenX yz hz (extra_ok h g.xa g.xb g.xc) g.xlines ox
  · have v := extra_ok (legal_swapXY h) g.ya g.yb g.yc
    have le := ruled_sound comp almost (legal_swapXY h) (central_swapXY cenY)
      (Nat.le_trans xy yz) hz v g.ylines oy
    simpa only [List.length_map] using le

private theorem position_mem (xy : x ≤ y) (hy : y < 6) : (x,y) ∈ positions := by
  exact List.mem_flatMap.mpr ⟨x,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨List.mem_range.mpr hy,decide_eq_true xy⟩,rfl⟩⟩

private theorem testPos_at {db : Lookup} (ok : testPos db (ms.map face) (x,y) = true)
    (ma : a ∈ ms) (mb : b ∈ ms) (inter : (face a).rs.getD y 0 = (face b).rs.getD x 0) :
    pair db x y (face a) (face b) = true := by
  change ((parallelMap (ms.map face) (fixedA db (byRow (ms.map face) x) x y)).all id) = true at ok
  rw [parallel_eq] at ok
  have yes : fixedA db (byRow (ms.map face) x) x y (face a) = true :=
    List.all_eq_true.mp ok _ (List.mem_map_of_mem (List.mem_map_of_mem ma))
  unfold fixedA at yes
  rw [inter] at yes
  exact inAll yes (row_mem mb x)

private theorem run_at (ok : run ms ns = true)
    (xy : x ≤ y) (hy : y < 6) :
    testPos (dbOf ms ns) (ms.map face) (x,y) = true := by
  simp only [run] at ok
  unfold dbOf
  exact List.all_eq_true.mp ok (x,y) (position_mem xy hy)

private theorem pair_at {db : Lookup} {A B C : Face} (ok : pair db x y A B = true)
    (yz : y ≤ z) (hz : z < 6)
    (occ : C ∈ bucket (lookup db x y).full (key (A.cs.getD z 0) (B.cs.getD z 0))) :
    eliminate db x y z A B C (block (fix1T x A) (fix2T y B) blank)
      (fix1T x A) (fix2T y B) = true := by
  simp only [pair] at ok
  have test := List.all_eq_true.mp ok z
    (List.mem_filter.mpr ⟨List.mem_range.mpr hz,decide_eq_true yz⟩)
  exact inAll (x:=C) (p:=fun D => eliminate db x y z A B D (block (fix1T x A) (fix2T y B) blank) (fix1T x A) (fix2T y B)) test occ

theorem run_sound (comp : CoversSize 24 ms) (almost : CoversSize 23 ns)
    (ok : run ms ns = true) (h : Legal 12 S) : S.length ≤ 276 := by
  apply Nat.le_of_not_gt
  intro large
  obtain ⟨T,i,j,k,ht,bt,ij,jk,kl,cx,cy,cz⟩ := normalized h large
  obtain ⟨u,mu,pu⟩ := comp ht cx.1
  obtain ⟨w,mw,pw⟩ := comp (legal_swapXY ht) (central_swapXY cy).1
  obtain ⟨q,mq,pq⟩ := comp (legal_zxy ht) (central_zxy cz).1
  have g : Anchors T i j k u w q := ⟨by omega,by omega,by omega,pu,pw,pq⟩
  have pos := run_at ok ij (by omega)
  have both := testPos_at pos mu mw g.ab
  have lines := g.zlines g.hz g.C
  have occ : face q ∈ bucket (lookup (dbOf ms ns) i j).full
      (key ((face u).cs.getD k 0) ((face w).cs.getD k 0)) := by
    rw [lines.1,lines.2]
    unfold dbOf
    exact full_mem ij (by omega) mq ns
  exact Nat.not_le_of_gt bt
    (eliminate_sound comp almost ht ij jk kl cx cy cz g (pair_at both jk kl occ))

end FullPlanes.Cross
