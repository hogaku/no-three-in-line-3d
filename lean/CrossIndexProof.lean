import CrossIndex

namespace FullPlanes.Cross

theorem parallel_eq {α β} (xs : List α) (f : α → β) : parallelMap xs f = xs.map f := by
  simp only [parallelMap,List.map_map]; rfl

private theorem in_bucket {α β : Type} {xs : List α} (f : α → Nat) (g : α → β)
    {x : α} (hx : x ∈ xs) (lt : f x < 4489) :
    g x ∈ bucket (buckets xs f g) (f x) := by
  let step := fun (d : Buckets β) (a : α) => d.modify (f a) (fun v => v.push (g a))
  suffices ∀ d : Buckets β, d.size = 4489 → x ∈ xs ∨ g x ∈ bucket d (f x) →
      g x ∈ bucket (xs.foldl step d) (f x) from this _ (Array.size_replicate) (.inl hx)
  clear hx
  induction xs with
  | nil => intro d _ h; simpa using h
  | cons y ys ih =>
    intro d hd h
    rw [List.foldl_cons]
    apply ih _ (by simp [step,hd])
    have inside : f x < d.size := hd.symm ▸ lt
    by_cases p : x = y
    · subst y
      right
      simp [step,bucket,Array.getD_eq_getD_getElem?, Array.getElem?_modify,
        Array.getElem?_eq_getElem inside]
    rcases h with h|h
    · exact .inl ((List.mem_cons.mp h).resolve_left p)
    right
    simp only [step,bucket, Array.getD_eq_getD_getElem?,Array.getElem?_modify,
      Array.getElem?_eq_getElem inside,Option.getD_some] at h ⊢
    split <;> simp [h]

theorem row_mem {ms : List Nat} {m : Nat} (hm : m ∈ ms) (x : Nat) :
    face m ∈ bucket (byRow (ms.map face) x) ((face m).rs.getD x 0 % 4489) :=
  in_bucket (fun (q : Face) => q.rs.getD x 0 % 4489) id
    (List.mem_map_of_mem (f:=face) hm) (Nat.mod_lt _ (by decide))

private theorem table_eq {r c : Nat} (hr : r ≤ c) (hc : c < 6)
    (ps : List Face) (ts : List Tiny) :
    lookup (tables ps ts) r c = mkIndex ps ts (r,c) := by
  have i : offset r c < 36 := by unfold offset; omega
  have a : offset r c / 6 = r := by unfold offset; omega
  have b : offset r c % 6 = c := by unfold offset; omega
  simp only [lookup,tables,parallel_eq,Array.getD_eq_getD_getElem?,
    List.getElem?_toArray,List.getElem?_map,List.getElem?_range i,Option.map_some,
    Option.getD_some,a,b,if_pos hr]

variable {ms ns : List Nat} {r c m : Nat}

theorem full_mem (hr : r ≤ c) (hc : c < 6) (hm : m ∈ ms) (ns : List Nat) :
    face m ∈ bucket (lookup (tables (ms.map face) (ns.map tiny)) r c).full
      (key (sig m false r) (sig m true c)) := by
  rw [table_eq hr hc]
  have a : (face m).rs.getD r 0 = sig m false r := by
    simp [face,sigs,Array.getD,show r < 12 by omega]
  have b : (face m).cs.getD c 0 = sig m true c := by
    simp [face,sigs,Array.getD,show c < 12 by omega]
  rw [←a,←b]
  exact in_bucket (fun (q : Face) => key (q.rs.getD r 0) (q.cs.getD c 0)) id
    (List.mem_map_of_mem (f:=face) hm) (Nat.mod_lt _ (by decide))

private theorem digit_ok (m : Nat) (t : Bool) {i : Nat} (hi : i < 6) :
    digit (digits m t) i = sig m t i := by
  have size (j z : Nat) (h : 7 ≤ z) : (sig m t j).testBit z = false := by
    have b : sig m t j < 67 := Nat.mod_lt _ (by decide)
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show sig m t j < 2^7 by omega)
      (Nat.pow_le_pow_right (by decide) h))
  apply Nat.eq_of_testBit_eq
  intro k
  rw [digit, Nat.testBit_and,Nat.testBit_shiftRight,show 127 = 2^7-1 from rfl,
    Nat.testBit_two_pow_sub_one]
  by_cases hk : k < 7
  · have cases6 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases cases6 with e|e|e|e|e|e <;> subst i <;>
      simp [digits,Nat.testBit_or,Nat.testBit_shiftLeft,hk,
        show ∀ j z, 7 ≤ z → (sig m t j).testBit z = false from size] <;>
      first | omega | grind
  · simp [hk,size i k (by omega)]

theorem near_mem (hr : r ≤ c) (hc : c < 6) (hm : m ∈ ns) (ms : List Nat) :
    packs 12 m ∈ bucket (lookup (tables (ms.map face) (ns.map tiny)) r c).near
      (key (sig m false r) (sig m true c)) := by
  rw [table_eq hr hc, ←digit_ok m false (show r < 6 by omega), ←digit_ok m true hc]
  let f := fun (t : Tiny) => key (digit t.rs r) (digit t.cs c)
  have lim : f (tiny m) < 4489 := Nat.mod_lt _ (by decide)
  have mem := in_bucket (xs:=ns.map tiny) (x:=tiny m) f Tiny.b
    (List.mem_map_of_mem (f:=tiny) hm) lim
  unfold f at mem
  simp only [tiny] at mem
  exact mem

end FullPlanes.Cross
